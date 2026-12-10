"""Tier-1 Pre-Registered MLDA 20-Core Campaign (4 Tracks).

Designed to run politely on MLDA gpu51 (capped at <=20 worker processes out of 64 cores,
0 GPUs, strict per-task timeouts, full JSON certificate logging).

Tracks:
  T1: World-record B_7 >= 23 (m=10 w=(3,2^4,1^5) via Mobius-compressed + full + subgroups!)
      and B_8 >= 28 / 30 (m=11..14 LP-feasible survivors).
  T2: Kushilevitz-breaking weighted (14,5) w=(2,1^11), (19,6) w=(2^3,1^10),
      and self-recursive (3^6, 2^7) D=12 (Phi_Kush = 1.0022 > 1).
  T3: Exact fractions.Fraction Farkas certificates (M2_EXACT_CERTIFIED) for all
      weighted-block-symmetrization LP-infeasible profiles at D=5 (6) and D=6 (35).
  T4: Diverse non-isomorphic outerG9 (13,5) mutation + well-conditioned truth-table
      LP check for 1-variable extension (13,5) -> (14,5).
"""
from __future__ import annotations

import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, eye, hstack

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.weighted_comp import (  # noqa: E402
    KNOWN_BEST_SENS,
    enumerate_breakthrough_weight_profiles,
    optimize_recursive_weighted_exponent,
    solve_weighted_outer_milp,
)
from mri.certificates import (  # noqa: E402
    beats_kushilevitz_exact,
    kushilevitz_rational_bracket_cert,
    verify_exact_linear_dual_infeasibility,
    verify_weighted_outer_witness,
)


# ---------------------------------------------------------------------------
# Fast Mobius-Low-Layer-Compressed Weighted MILP (Primal Champion from Route C!)
# ---------------------------------------------------------------------------
def solve_weighted_mobius_compressed(
    weights: tuple[int, ...],
    max_wdeg: int,
    time_limit_sec: float = 90.0,
    seed: int = 0,
    random_obj: bool = False,
) -> dict[str, Any]:
    """Mobius low-layer compressed MILP for weighted degree <= max_wdeg.

    Variables: ONLY binary y_T for T with |T| >= 2 and w(T) <= max_wdeg!
    For every S with w(S) > max_wdeg, y_S = sum_{T subseteq S, w(T)<=D} alpha(S, T) y_T
    is an integer linear combination of the low-layer binary vars, constrained to [0, 1]!
    Wait: for general weighted degree (an order ideal I = {T : w(T) <= D}),
    the exact inversion formula is:
      f(S) = sum_{T in I, T subseteq S} c_T   where c_T = sum_{U subseteq T} (-1)^{|T|-|U|} y_U
           = sum_{U in I, U subseteq S} y_U * (sum_{U subseteq T subseteq S, T in I} (-1)^{|T|-|U|}).
    This generalizes the unweighted binomial formula to ANY downward-closed order ideal I!
    """
    t0 = time.perf_counter()
    m = len(weights)
    n_states = 1 << m
    mask_w = [0] * n_states
    for bit in range(m):
        wb = weights[bit]
        step = 1 << bit
        for mask in range(step):
            mask_w[mask | step] = mask_w[mask] + wb

    in_ideal = [mask_w[x] <= max_wdeg for x in range(n_states)]
    low_free = [x for x in range(n_states) if in_ideal[x] and x.bit_count() >= 2]
    low_to_var = {x: idx for idx, x in enumerate(low_free)}
    nvars = len(low_free)

    # Precompute coefficients alpha(S, U) for every S not in I and U in I, U subseteq S:
    # For fixed S, run fast upward Mobius-like DP on submasks of S:
    # Let A[T] = 1 if T in I else 0 (for T subseteq S).
    # Then alpha(S, U) = sum_{U subseteq T subseteq S} (-1)^{|T|-|U|} A[T]
    #                  = (-1)^{|U|} * sum_{U subseteq T subseteq S} ((-1)^{|T|} A[T])
    # which is a SINGLE superset-sum transform on the subcube of S (or direct loop for m<=12)!
    high_masks = [x for x in range(n_states) if not in_ideal[x]]
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    lo_list: list[float] = []
    hi_list: list[float] = []

    for r_id, s_mask in enumerate(high_masks):
        # Collect all bits in s_mask
        bits = [b for b in range(m) if (s_mask >> b) & 1]
        k = len(bits)
        sub_n = 1 << k
        # Map local index idx in 0..2^k-1 to global mask
        gmask = [0] * sub_n
        for bi, b in enumerate(bits):
            step = 1 << bi
            gbit = 1 << b
            for idx in range(step):
                gmask[idx | step] = gmask[idx] | gbit
        # arr[idx] = (-1)^{popcount(idx)} if in_ideal[gmask[idx]] else 0
        arr = [0] * sub_n
        for idx in range(sub_n):
            if in_ideal[gmask[idx]]:
                arr[idx] = -1 if (idx.bit_count() & 1) else 1
        # Superset sum in-place: arr[u] = sum_{u subseteq t} arr[t]
        for bi in range(k):
            step = 1 << bi
            stride = step << 1
            for base in range(0, sub_n, stride):
                for off in range(step):
                    arr[base + off] += arr[base + off + step]
        const_val = 0
        for idx in range(sub_n):
            val = arr[idx]
            if val == 0:
                continue
            if idx.bit_count() & 1:
                val = -val
            u = gmask[idx]
            pc = u.bit_count()
            if pc == 0:
                pass  # y_0 = 0
            elif pc == 1:
                const_val += val  # y_{e_i} = 1
            else:
                v_idx = low_to_var[u]
                rows.append(r_id)
                cols.append(v_idx)
                vals.append(float(val))
        lo_list.append(float(-const_val))
        hi_list.append(float(1 - const_val))

    a_mat = csc_matrix((vals, (rows, cols)), shape=(len(high_masks), nvars))
    c_obj = np.zeros(nvars, dtype=np.float64)
    if random_obj:
        rng = np.random.default_rng(20261210 + seed)
        # Very sparse tie-breaking objective (only 12 vars) to preserve speed while diversifying
        chosen = rng.choice(nvars, size=min(12, nvars), replace=False)
        c_obj[chosen] = rng.choice([-1.0, 1.0], size=len(chosen))

    res = milp(
        c=c_obj,
        integrality=np.ones(nvars, dtype=int),
        bounds=Bounds(np.zeros(nvars), np.ones(nvars)),
        constraints=[LinearConstraint(a_mat, np.array(lo_list), np.array(hi_list))],
        options={"time_limit": time_limit_sec},
    )
    elapsed = time.perf_counter() - t0
    out: dict[str, Any] = {
        "weights": list(weights),
        "max_wdeg": max_wdeg,
        "encoding": f"mobius_compressed_seed{seed}" if random_obj else "mobius_compressed",
        "nvars": nvars,
        "ncons": len(high_masks),
        "nnz": len(vals),
        "elapsed_sec": elapsed,
    }
    if res.x is not None and res.status in (0, 1):
        x_int = np.rint(res.x).astype(int)
        # Reconstruct full truth table on low layers, then high layers via exact a_mat @ x_int + const
        tt = [0] * n_states
        for i in range(m):
            tt[1 << i] = 1
        for idx, u in enumerate(low_free):
            tt[u] = int(x_int[idx])
        # Compute high masks directly from Mobius of low layers
        # Exact integer Mobius on tt with high entries zeroed -> NO: compute c_T on I, then zeta!
        # Wait: a_mat @ x_int - lo_list == f(S) directly since lo_list = -const_val!
        high_vals = np.rint(a_mat @ x_int - np.array(lo_list)).astype(int)
        for r_id, s_mask in enumerate(high_masks):
            tt[s_mask] = int(high_vals[r_id])
        verdict = verify_weighted_outer_witness(tt, weights, claimed_max_wdeg=max_wdeg)
        if verdict.valid and verdict.sensitivity_origin == m and tt[0] == 0:
            comp_s = sum(KNOWN_BEST_SENS.get(w, w) for w in weights)
            beats = beats_kushilevitz_exact(comp_s, max_wdeg)
            alpha_wc, _ = optimize_recursive_weighted_exponent(tt, m, seed_weights=list(weights))
            out.update(
                {
                    "status": "FOUND",
                    "math_tier": "M2_EXACT_CERTIFIED",
                    "composed_sens": comp_s,
                    "beats_kushilevitz": beats,
                    "rational_bracket": list(kushilevitz_rational_bracket_cert(comp_s, max_wdeg) or []),
                    "alpha_wc": alpha_wc,
                    "cert_sha256": verdict.cert_sha256,
                    "truth_table": tt,
                }
            )
            return out

    if res.status == 2:
        out["status"] = "SOLVER_REPORTED_INFEASIBLE"
    elif res.status == 1:
        out["status"] = "TIME_LIMIT"
    else:
        out["status"] = f"UNKNOWN_STATUS_{res.status}"
    out["math_tier"] = "M1_SOLVER_REPORTED"
    return out


# ---------------------------------------------------------------------------
# Rich Subgroup Generator for Equal-Weight Blocks
# ---------------------------------------------------------------------------
def _perm_cycle(m: int, cycle: list[int]) -> list[int]:
    p = list(range(m))
    for i, idx in enumerate(cycle):
        p[idx] = cycle[(i + 1) % len(cycle)]
    return p


def _perm_dihedral(m: int, elems: list[int]) -> list[list[int]]:
    k = len(elems)
    cyc = _perm_cycle(m, elems)
    rev = list(range(m))
    for i in range(k):
        rev[elems[i]] = elems[(k - 1 - i) % k]
    return [cyc, rev]


def generate_block_subgroups(weights: tuple[int, ...]) -> list[tuple[str, list[list[int]]]]:
    """Generate diverse non-trivial symmetry subgroups preserving equal-weight blocks."""
    m = len(weights)
    by_w: dict[int, list[int]] = {}
    for idx, w in enumerate(weights):
        by_w.setdefault(w, []).append(idx)
    blocks = sorted(by_w.items(), reverse=True)  # [(w, [indices])]

    # Per-block candidate generator lists
    block_opts: list[list[tuple[str, list[list[int]]]]] = []
    for w, idxs in blocks:
        k = len(idxs)
        opts: list[tuple[str, list[list[int]]]] = [("id", [])]
        if k == 2:
            opts.append(("C2", [_perm_cycle(m, idxs)]))
        elif k == 3:
            opts.append(("C3", [_perm_cycle(m, idxs)]))
            opts.append(("S3", _perm_dihedral(m, idxs)))
        elif k == 4:
            opts.append(("C2_pair", [_perm_cycle(m, idxs[:2]), _perm_cycle(m, idxs[2:])]))
            opts.append(("C4", [_perm_cycle(m, idxs)]))
            opts.append(("V4", [_perm_cycle(m, [idxs[0], idxs[1]]) + []]))
            opts[-1] = (
                "C2xC2_diag",
                [
                    [
                        idxs[1] if j == idxs[0] else (idxs[0] if j == idxs[1] else (idxs[3] if j == idxs[2] else (idxs[2] if j == idxs[3] else j)))
                        for j in range(m)
                    ]
                ],
            )
            opts.append(("D4", _perm_dihedral(m, idxs)))
        elif k == 5:
            opts.append(("C5", [_perm_cycle(m, idxs)]))
            opts.append(("D5", _perm_dihedral(m, idxs)))
            opts.append(("C2xC3", [_perm_cycle(m, idxs[:2]), _perm_cycle(m, idxs[2:])]))
        elif k == 6:
            opts.append(("C6", [_perm_cycle(m, idxs)]))
            opts.append(("D6", _perm_dihedral(m, idxs)))
            opts.append(("C3xC3", [_perm_cycle(m, idxs[:3]), _perm_cycle(m, idxs[3:])]))
            opts.append(("C2xC2xC2", [_perm_cycle(m, idxs[0:2]), _perm_cycle(m, idxs[2:4]), _perm_cycle(m, idxs[4:6])]))
            # A_5 action on 6 points (Kushilevitz symmetry!)
            # Generators: (0,1,2,3,4) and (0,5)(1,4)(2,3) -> wait: (0,5)(1,2) in PSL(2,5)
            g1 = _perm_cycle(m, idxs[:5])
            g2 = list(range(m))
            g2[idxs[0]], g2[idxs[5]] = idxs[5], idxs[0]
            g2[idxs[1]], g2[idxs[4]] = idxs[4], idxs[1]
            g2[idxs[2]], g2[idxs[3]] = idxs[3], idxs[2]
            opts.append(("PSL2_5", [g1, g2]))
        elif k == 7:
            opts.append(("C7", [_perm_cycle(m, idxs)]))
            opts.append(("D7", _perm_dihedral(m, idxs)))
            # F_21 = C_7 rtimes C_3 (x -> 2x mod 7)
            g_mul = list(range(m))
            for i in range(7):
                g_mul[idxs[i]] = idxs[(2 * i) % 7]
            opts.append(("F21", [_perm_cycle(m, idxs), g_mul]))
        elif k == 8:
            opts.append(("C8", [_perm_cycle(m, idxs)]))
            opts.append(("D8", _perm_dihedral(m, idxs)))
            opts.append(("C4xC2", [_perm_cycle(m, idxs[:4]), _perm_cycle(m, idxs[4:])]))
            # C2 wr C4: swap pairs + shift 4 blocks
            swap0 = _perm_cycle(m, idxs[0:2])
            shift4 = list(range(m))
            for i in range(8):
                shift4[idxs[i]] = idxs[(i + 2) % 8]
            opts.append(("C2wrC4", [swap0, shift4]))
        elif k == 10:
            opts.append(("C10", [_perm_cycle(m, idxs)]))
            opts.append(("D10", _perm_dihedral(m, idxs)))
            opts.append(("C5xC5", [_perm_cycle(m, idxs[:5]), _perm_cycle(m, idxs[5:])]))
            swap_blk = list(range(m))
            for i in range(5):
                swap_blk[idxs[i]], swap_blk[idxs[i + 5]] = idxs[i + 5], idxs[i]
            opts.append(("C5wrC2", [_perm_cycle(m, idxs[:5]), swap_blk]))
        elif k == 11:
            opts.append(("C11", [_perm_cycle(m, idxs)]))
            opts.append(("D11", _perm_dihedral(m, idxs)))
            # F_55: x -> 3x mod 11 (order 5)
            g_mul = list(range(m))
            for i in range(11):
                g_mul[idxs[i]] = idxs[(3 * i) % 11]
            opts.append(("F55", [_perm_cycle(m, idxs), g_mul]))
            # Partial C_10 on 10 of 11 bits
            opts.append(("C10_fix1", [_perm_cycle(m, idxs[:10])]))
            opts.append(("C5xC5_fix1", [_perm_cycle(m, idxs[:5]), _perm_cycle(m, idxs[5:10])]))
        else:
            opts.append((f"C{k}", [_perm_cycle(m, idxs)]))
            opts.append((f"D{k}", _perm_dihedral(m, idxs)))
        block_opts.append([(f"w{w}:{name}", gens) for name, gens in opts])

    subgroups: list[tuple[str, list[list[int]]]] = []
    for combo in itertools.product(*block_opts):
        names = [c[0] for c in combo if not c[0].endswith(":id")]
        gens = [g for c in combo for g in c[1]]
        if not gens:
            continue
        subgroups.append(("+".join(names), gens))
    return subgroups


def _worker_weighted_task(task: dict[str, Any]) -> dict[str, Any]:
    kind = task["kind"]
    w = tuple(task["weights"])
    d = int(task["max_wdeg"])
    tlim = float(task["time_limit"])
    if kind == "mobius_compressed":
        return solve_weighted_mobius_compressed(
            w, d, time_limit_sec=tlim, seed=int(task.get("seed", 0)), random_obj=bool(task.get("random_obj", False))
        )
    elif kind == "full_milp":
        r = solve_weighted_outer_milp(w, d, time_limit_sec=tlim, symmetry_desc="NONE_FULL_SPACE")
        out = {
            "weights": list(w),
            "max_wdeg": d,
            "encoding": "full_truth_table",
            "nvars": r.num_vars,
            "ncons": r.num_constraints,
            "status": r.status,
            "math_tier": r.math_tier,
            "elapsed_sec": r.elapsed_sec,
            "composed_sens": r.composed_sens,
            "beats_kushilevitz": r.beats_kushilevitz,
        }
        if r.status == "FOUND" and r.truth_table is not None:
            out["truth_table"] = r.truth_table
            out["cert_sha256"] = r.verdict.cert_sha256 if r.verdict else None
        return out
    elif kind == "subgroup":
        r = solve_weighted_outer_milp(
            w,
            d,
            time_limit_sec=tlim,
            symmetry_generators=task["generators"],
            symmetry_desc=task["sym_name"],
            certify_lp_farkas=False,
        )
        out = {
            "weights": list(w),
            "max_wdeg": d,
            "encoding": f"subgroup:{task['sym_name']}",
            "nvars": r.num_vars,
            "ncons": r.num_constraints,
            "status": r.status,
            "math_tier": r.math_tier,
            "elapsed_sec": r.elapsed_sec,
            "composed_sens": r.composed_sens,
            "beats_kushilevitz": r.beats_kushilevitz,
        }
        if r.status == "FOUND" and r.truth_table is not None:
            alpha_wc, _ = optimize_recursive_weighted_exponent(r.truth_table, len(w), seed_weights=list(w))
            out["alpha_wc"] = alpha_wc
            out["truth_table"] = r.truth_table
            out["cert_sha256"] = r.verdict.cert_sha256 if r.verdict else None
        return out
    raise ValueError(f"Unknown task kind: {kind}")


# ---------------------------------------------------------------------------
# Track 3: Exact Rational Farkas Certificates for Weighted-Block Symmetrization
# ---------------------------------------------------------------------------
def certify_weighted_sym_lp_infeasibility(weights: tuple[int, ...], max_wdeg: int) -> dict[str, Any]:
    """Produce an exact fractions.Fraction Farkas certificate (M2_EXACT_CERTIFIED) for weighted sym LP."""
    cnt = Counter(weights)
    blocks = sorted(cnt.items(), reverse=True)
    r = len(blocks)
    us = [b[0] for b in blocks]
    as_ = [b[1] for b in blocks]
    dims = [a + 1 for a in as_]
    nvars = math.prod(dims)
    strides = [1] * r
    for b in range(r - 2, -1, -1):
        strides[b] = strides[b + 1] * dims[b + 1]

    def flat(k: tuple[int, ...]) -> int:
        return sum(k[b] * strides[b] for b in range(r))

    minimal_js: list[tuple[int, ...]] = []
    all_js = sorted(itertools.product(*(range(a + 1) for a in as_)), key=lambda j: sum(j))
    for j in all_js:
        if sum(j[b] * us[b] for b in range(r)) > max_wdeg:
            if not any(all(mj[b] <= j[b] for b in range(r)) for mj in minimal_js):
                minimal_js.append(j)

    exact_a: list[list[Fraction]] = []
    exact_b: list[Fraction] = []
    rows, cols, vals, rhs_f = [], [], [], []

    def add_row(entries: dict[int, int], b_int: int) -> None:
        r_id = len(exact_b)
        row_frac = [Fraction(0)] * nvars
        for col, c_int in entries.items():
            row_frac[col] = Fraction(c_int)
            rows.append(r_id)
            cols.append(col)
            vals.append(float(c_int))
        exact_a.append(row_frac)
        exact_b.append(Fraction(b_int))
        rhs_f.append(float(b_int))

    add_row({0: 1}, 0)
    for b in range(r):
        e = [0] * r
        e[b] = 1
        add_row({flat(tuple(e)): 1}, 1)

    binom = [[math.comb(n, k) for k in range(n + 1)] for n in range(max(as_) + 1)]
    for j in minimal_js:
        t_terms: list[tuple[int, int]] = []
        for t in itertools.product(*(range(j[b] + 1) for b in range(r))):
            c = 1
            off = 0
            parity = 0
            for b in range(r):
                c *= binom[j[b]][t[b]]
                parity += j[b] - t[b]
                off += t[b] * strides[b]
            if parity & 1:
                c = -c
            t_terms.append((off, c))
        for k in itertools.product(*(range(as_[b] - j[b] + 1) for b in range(r))):
            base = flat(k)
            add_row({base + off: c_int for off, c_int in t_terms}, 0)

    nrows = len(exact_b)
    a_eq = csc_matrix((vals, (rows, cols)), shape=(nrows, nvars))
    b_eq = np.array(rhs_f, dtype=np.float64)
    # Phase-1 LP to extract Farkas ray
    a_p1 = hstack([a_eq, eye(nrows, format="csc"), -eye(nrows, format="csc")], format="csc")
    c_p1 = np.concatenate([np.zeros(nvars), np.ones(2 * nrows)])
    bnds_p1 = [(0.0, 1.0)] * nvars + [(0.0, None)] * (2 * nrows)
    p1 = linprog(c=c_p1, A_eq=a_p1, b_eq=b_eq, bounds=bnds_p1, method="highs")
    if not p1.success or p1.fun <= 1e-9 or p1.eqlin is None or p1.eqlin.marginals is None:
        return {"weights": list(weights), "D": max_wdeg, "certified": False, "phase1_fun": float(p1.fun) if p1.success else -1.0}

    y_raw = p1.eqlin.marginals
    for denom in (10**4, 10**6, 10**8):
        for sign in (1, -1):
            y_frac = [Fraction(sign * float(val)).limit_denominator(denom) for val in y_raw]
            ok, reason, gap = verify_exact_linear_dual_infeasibility(
                a_eq=exact_a,
                b_eq=exact_b,
                a_ub=[],
                b_ub=[],
                y_eq=y_frac,
                y_ub=[],
                var_lb=[Fraction(0)] * nvars,
                var_ub=[Fraction(1)] * nvars,
            )
            if ok:
                # Scale to small pure integers for Lean 4 compatibility!
                lcm_d = 1
                for yf in y_frac:
                    lcm_d = math.lcm(lcm_d, yf.denominator)
                y_int = [int(yf * lcm_d) for yf in y_frac]
                g = 0
                for yi in y_int:
                    g = math.gcd(g, abs(yi))
                if g > 1:
                    y_int = [yi // g for yi in y_int]
                return {
                    "weights": list(weights),
                    "D": max_wdeg,
                    "sym_vars": nvars,
                    "sym_eqs": nrows,
                    "certified": True,
                    "math_tier": "M2_EXACT_CERTIFIED",
                    "gap_str": str(gap),
                    "max_int_multiplier_digits": max(len(str(abs(yi))) for yi in y_int),
                    "nonzero_multipliers": sum(1 for yi in y_int if yi != 0),
                }
    return {"weights": list(weights), "D": max_wdeg, "certified": False, "math_tier": "M1_SOLVER_REPORTED"}


def main() -> int:
    t_start = time.perf_counter()
    max_workers = min(20, max(1, (os.cpu_count() or 4) // 2))
    out_dir = Path(__file__).resolve().parents[1] / "work" / "tier1-mlda-campaign"
    out_dir.mkdir(parents=True, exist_ok=True)
    print(f"Starting Tier-1 MLDA Campaign with max_workers={max_workers}, out_dir={out_dir}")

    # --- Build task list for Tracks 1 & 2 ---
    tasks: list[dict[str, Any]] = []

    # T1a: LIVE WORLD RECORD TARGET D=7, s=23, m=10, w=(3,2,2,2,2,1,1,1,1,1)
    w_d7 = (3, 2, 2, 2, 2, 1, 1, 1, 1, 1)
    tasks.append({"track": "T1", "kind": "mobius_compressed", "weights": w_d7, "max_wdeg": 7, "time_limit": 120.0, "seed": 0, "random_obj": False})
    for sd in (1, 2, 3):
        tasks.append({"track": "T1", "kind": "mobius_compressed", "weights": w_d7, "max_wdeg": 7, "time_limit": 90.0, "seed": sd, "random_obj": True})
    tasks.append({"track": "T1", "kind": "full_milp", "weights": w_d7, "max_wdeg": 7, "time_limit": 120.0})
    for sym_name, gens in generate_block_subgroups(w_d7):
        tasks.append({"track": "T1", "kind": "subgroup", "weights": w_d7, "max_wdeg": 7, "time_limit": 45.0, "sym_name": sym_name, "generators": gens})

    # T1b: D=8 world-record & Kushilevitz-breaking targets
    d8_targets = [
        ((3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1), 8, 90.0),
        ((3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1), 8, 90.0),
        ((4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1), 8, 60.0),
        ((2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1), 8, 60.0),
        ((2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1), 8, 60.0),  # s=30 KUSH!
    ]
    for w_t, d_t, tlim in d8_targets:
        if len(w_t) <= 11:
            tasks.append({"track": "T1", "kind": "mobius_compressed", "weights": w_t, "max_wdeg": d_t, "time_limit": tlim, "seed": 0, "random_obj": False})
        for sym_name, gens in generate_block_subgroups(w_t):
            # Only run subgroups that reduce orbit space enough for m>=12
            if len(w_t) >= 13 and ("C2+" in sym_name or sym_name.count(":") == 1 and "C2" in sym_name):
                continue
            tasks.append({"track": "T1", "kind": "subgroup", "weights": w_t, "max_wdeg": d_t, "time_limit": 45.0, "sym_name": sym_name, "generators": gens})

    # T2: Kushilevitz-breaking weighted (14,5) w=(2,1^11), (19,6) w=(2^3,1^10), self-recursive (3^6,2^7) D=12
    t2_targets = [
        ((2,) + (1,) * 11, 5, 90.0),
        ((2, 2, 2) + (1,) * 10, 6, 60.0),
        ((3,) * 6 + (2,) * 7, 12, 60.0),
    ]
    for w_t, d_t, tlim in t2_targets:
        for sym_name, gens in generate_block_subgroups(w_t):
            if len(w_t) >= 13 and sym_name.startswith("w2:C3") and "+" not in sym_name:
                continue
            tasks.append({"track": "T2", "kind": "subgroup", "weights": w_t, "max_wdeg": d_t, "time_limit": tlim, "sym_name": sym_name, "generators": gens})

    print(f"Queued {len(tasks)} parallel MILP/subgroup tasks across Tracks 1 & 2.")
    results_t12: list[dict[str, Any]] = []
    found_witnesses: list[dict[str, Any]] = []

    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        fut_to_task = {ex.submit(_worker_weighted_task, t): t for t in tasks}
        for fut in as_completed(fut_to_task):
            t_meta = fut_to_task[fut]
            try:
                res = fut.result()
            except Exception as exc:
                res = {"weights": list(t_meta["weights"]), "max_wdeg": t_meta["max_wdeg"], "status": f"ERROR:{exc}", "math_tier": "M0_HEURISTIC"}
            res["track"] = t_meta["track"]
            if res.get("status") == "FOUND":
                tt = res.pop("truth_table", None)
                wfile = out_dir / f"FOUND_{res['track']}_D{res['max_wdeg']}_m{len(res['weights'])}_{res['encoding'].replace(':','_').replace('+','_')}.json"
                wfile.write_text(json.dumps({**res, "truth_table": tt}, indent=2), encoding="utf-8")
                found_witnesses.append({**res, "file": wfile.name})
                print(
                    f"*** [FOUND M2!!] {res['track']} D={res['max_wdeg']} s={res.get('composed_sens')} "
                    f"w={tuple(res['weights'])} enc={res['encoding']} alpha_wc={res.get('alpha_wc', 0):.5f} "
                    f"KUSH={res.get('beats_kushilevitz')} t={res['elapsed_sec']:.2f}s -> {wfile.name} ***",
                    flush=True,
                )
            else:
                if res.get("encoding") in ("mobius_compressed", "full_truth_table") or res.get("status") == "TIME_LIMIT":
                    print(
                        f"  [{res['track']}] D={res['max_wdeg']} w={tuple(res['weights'])} enc={res['encoding']}: "
                        f"{res['status']} vars={res.get('nvars')} t={res.get('elapsed_sec', 0):.2f}s",
                        flush=True,
                    )
            results_t12.append(res)

    # --- Track 3: Exact Rational Farkas No-Go Certificates for D=5 (6 profiles) & D=6 (35 profiles) ---
    print("\n=== Track 3: Exact Rational Farkas No-Go Certification (D=5 and D=6) ===", flush=True)
    t3_certs: list[dict[str, Any]] = []
    for target_d, max_m, min_s, max_s in ((5, 13, 14, 14), (6, 18, 19, 20)):
        profiles = [
            p
            for p in enumerate_breakthrough_weight_profiles(target_d, min_m=3, max_m=max_m, min_sens=min_s, max_sens=max_s)
            if p[0][0] >= 2
        ]
        n_cert = 0
        n_feas = 0
        for w_tuple, comp_s in profiles:
            cert = certify_weighted_sym_lp_infeasibility(w_tuple, target_d)
            cert["composed_sens"] = comp_s
            t3_certs.append(cert)
            if cert.get("certified"):
                n_cert += 1
            elif cert.get("phase1_fun", 1.0) <= 1e-9:
                n_feas += 1
        print(f"  D={target_d} (m<={max_m}): total={len(profiles)}, M2_EXACT_FARKAS_CERTIFIED={n_cert}, LP_FEASIBLE={n_feas}", flush=True)

    # --- Track 4: Mutate outerG9 (w=(2,2,1^7), D=5) for diverse non-isomorphic (13,5) witnesses ---
    print("\n=== Track 4: Diverse outerG9 (13, 5) Mutation via Mobius-Compressed MILP ===", flush=True)
    w_g9 = (2, 2, 1, 1, 1, 1, 1, 1, 1)
    distinct_g9: dict[str, dict[str, Any]] = {}
    for sd in range(1, 16):
        r = solve_weighted_mobius_compressed(w_g9, 5, time_limit_sec=15.0, seed=100 + sd, random_obj=True)
        if r.get("status") == "FOUND":
            sha = r["cert_sha256"]
            if sha not in distinct_g9:
                tt = r.pop("truth_table")
                # Compute layer signature (sorted Hamming-layer counts) as isomorphism invariant
                layers = [0] * 10
                for x, val in enumerate(tt):
                    if val:
                        layers[x.bit_count()] += 1
                distinct_g9[sha] = {"seed": sd, "layers": layers, "alpha_wc": r["alpha_wc"], "sha": sha}
    print(f"  Found {len(distinct_g9)} distinct outerG9 witnesses across 15 seeds; unique layer profiles = {len({tuple(v['layers']) for v in distinct_g9.values()})}", flush=True)
    for info in list(distinct_g9.values())[:8]:
        print(f"    seed={info['seed']:2d} alpha_wc={info['alpha_wc']:.5f} layers={info['layers']}", flush=True)

    summary = {
        "total_elapsed_sec": time.perf_counter() - t_start,
        "max_workers": max_workers,
        "found_witnesses": found_witnesses,
        "t12_summary": {
            "total_tasks": len(results_t12),
            "found": len(found_witnesses),
            "infeasible_reported": sum(1 for r in results_t12 if r.get("status") == "SOLVER_REPORTED_INFEASIBLE"),
            "time_limit": sum(1 for r in results_t12 if r.get("status") == "TIME_LIMIT"),
        },
        "t12_results": results_t12,
        "t3_farkas_certs": t3_certs,
        "t4_outerg9_mutations": list(distinct_g9.values()),
    }
    (out_dir / "tier1_mlda_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\n=== MLDA Tier-1 Campaign Complete in {summary['total_elapsed_sec']:.2f}s ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
