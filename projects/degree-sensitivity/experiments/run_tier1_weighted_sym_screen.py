"""Exact Weighted-Block Symmetrization LP Screen + Targeted MILP for D = 5..9 (m <= 12).

Theorem (Weighted Block Symmetrization):
If F: {0,1}^m -> {0,1} has F(0)=0, F(e_i)=1 and weighted degree <= D under weights
w = (u_1^{a_1}, ..., u_r^{a_r}), then its orbit average p(k_1, ..., k_r) in [0, 1]
over S_{a_1} x ... x S_{a_r} satisfies:
  - p(0,...,0) = 0,  p(e_b) = 1 for every block b = 1..r;
  - For every (j_1,...,j_r) with 0 <= j_b <= a_b and sum_b j_b * u_b > D,
    the multi-dimensional finite difference Delta_1^{j_1} ... Delta_r^{j_r} p(k) = 0
    for all 0 <= k_b <= a_b - j_b.

This collapses 2^m variables down to prod_b (a_b + 1) variables (typically 15..200),
allowing an exact LP screen across THOUSANDS of weight profiles up to m = 12 in seconds!
Any LP-feasible survivor is then tested with exact MILP (unrestricted for m <= 10).
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.weighted_comp import (  # noqa: E402
    KNOWN_BEST_SENS,
    enumerate_breakthrough_weight_profiles,
    equal_weight_cyclic_generators,
    optimize_recursive_weighted_exponent,
    solve_weighted_outer_milp,
)
from mri.certificates import beats_kushilevitz_exact  # noqa: E402


def weighted_sym_lp_feasible(weights: tuple[int, ...], max_wdeg: int) -> tuple[bool, int, int]:
    """Check if the S_{a_1} x ... x S_{a_r} weighted-symmetrization LP is feasible.

    Returns (feasible, num_vars, num_eqs).
    """
    cnt = Counter(weights)
    blocks = sorted(cnt.items(), reverse=True)  # [(u_1, a_1), ..., (u_r, a_r)]
    r = len(blocks)
    us = [b[0] for b in blocks]
    as_ = [b[1] for b in blocks]
    dims = [a + 1 for a in as_]
    nvars = math.prod(dims)

    # Index mapping: tuple k -> flat idx
    strides = [1] * r
    for b in range(r - 2, -1, -1):
        strides[b] = strides[b + 1] * dims[b + 1]

    def flat(k: tuple[int, ...]) -> int:
        idx = 0
        for b in range(r):
            idx += k[b] * strides[b]
        return idx

    # Find minimal (inclusion-minimal in coordinatewise order) multi-indices j with sum j_b u_b > max_wdeg
    # Note: Delta^j p = 0 for all k implies Delta^{j'} p = 0 for all j' >= j,
    # so only minimal j's are needed to span the exact same polynomial subspace!
    minimal_js: list[tuple[int, ...]] = []
    all_js = list(itertools.product(*(range(a + 1) for a in as_)))
    all_js.sort(key=lambda j: sum(j))
    for j in all_js:
        if sum(j[b] * us[b] for b in range(r)) > max_wdeg:
            if not any(all(m_j[b] <= j[b] for b in range(r)) for m_j in minimal_js):
                minimal_js.append(j)

    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs: list[float] = []

    # Boundary conditions: p(0) = 0, p(e_b) = 1
    rows.append(0)
    cols.append(0)
    vals.append(1.0)
    rhs.append(0.0)
    for b in range(r):
        e = [0] * r
        e[b] = 1
        r_idx = len(rhs)
        rows.append(r_idx)
        cols.append(flat(tuple(e)))
        vals.append(1.0)
        rhs.append(1.0)

    # Precompute binomial coefficients
    binom = [[math.comb(n, k) for k in range(n + 1)] for n in range(max(as_) + 1)]

    # For each minimal j and each base k with 0 <= k_b <= a_b - j_b:
    # sum_{0 <= t_b <= j_b} prod_b ((-1)^{j_b - t_b} C(j_b, t_b)) * p(k + t) = 0
    for j in minimal_js:
        # Precompute (offset_flat, coeff) for this j
        t_terms: list[tuple[int, float]] = []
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
            t_terms.append((off, float(c)))
        for k in itertools.product(*(range(as_[b] - j[b] + 1) for b in range(r))):
            base_idx = flat(k)
            r_idx = len(rhs)
            for off, c_val in t_terms:
                rows.append(r_idx)
                cols.append(base_idx + off)
                vals.append(c_val)
            rhs.append(0.0)

    nrows = len(rhs)
    a_eq = csc_matrix((vals, (rows, cols)), shape=(nrows, nvars))
    b_eq = np.array(rhs, dtype=np.float64)
    res = linprog(
        c=np.zeros(nvars, dtype=np.float64),
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs",
    )
    return bool(res.success), nvars, nrows


def main() -> int:
    t0 = time.perf_counter()
    out_dir = Path(__file__).resolve().parents[1] / "work" / "tier1-route-a-screen"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Sanity check: Wei outerG9 (2,2,1^7), D=5 and R2026 G8 (3,3,2,2,1^4), D=7 MUST be LP-feasible!
    ok_g9, _, _ = weighted_sym_lp_feasible((2, 2, 1, 1, 1, 1, 1, 1, 1), 5)
    ok_g8, _, _ = weighted_sym_lp_feasible((3, 3, 2, 2, 1, 1, 1, 1), 7)
    print(f"Sanity check: Wei outerG9 LP feasible={ok_g9}, R2026 G8 LP feasible={ok_g8}")
    assert ok_g9 and ok_g8, "Sanity check failed!"

    all_survivors: list[dict] = []
    stats_by_d: dict[int, dict] = {}

    for target_d, max_m in ((5, 12), (6, 12), (7, 11), (8, 10), (9, 10)):
        profiles = enumerate_breakthrough_weight_profiles(target_d, min_m=3, max_m=max_m)
        feas_list: list[tuple[tuple[int, ...], int, int]] = []
        t_d = time.perf_counter()
        for w_tuple, comp_s in profiles:
            ok, nvars, neqs = weighted_sym_lp_feasible(w_tuple, target_d)
            if ok:
                feas_list.append((w_tuple, comp_s, nvars))
        dt = time.perf_counter() - t_d
        kush_feas = [x for x in feas_list if beats_kushilevitz_exact(x[1], target_d)]
        print(
            f"\nD={target_d} (m<={max_m}, known LB={KNOWN_BEST_SENS[target_d]}): "
            f"screened {len(profiles)} profiles in {dt:.2f}s -> "
            f"{len(feas_list)} LP-FEASIBLE ({len(kush_feas)} beat Kushilevitz!)"
        )
        for w_tuple, comp_s, nvars in feas_list[:25]:
            tag = "KUSH!" if beats_kushilevitz_exact(comp_s, target_d) else "REC+"
            print(f"  [{tag}] s={comp_s:2d} m={len(w_tuple):2d} sym_vars={nvars:3d} w={w_tuple}")
        stats_by_d[target_d] = {
            "max_m": max_m,
            "total_screened": len(profiles),
            "lp_feasible": len(feas_list),
            "kush_lp_feasible": len(kush_feas),
            "screen_sec": dt,
        }
        for w_tuple, comp_s, nvars in feas_list:
            all_survivors.append(
                {
                    "target_d": target_d,
                    "composed_sens": comp_s,
                    "beats_kushilevitz": beats_kushilevitz_exact(comp_s, target_d),
                    "m": len(w_tuple),
                    "weights": list(w_tuple),
                    "sym_vars": nvars,
                }
            )

    # Immediately run exact MILP on top LP-feasible survivors with m <= 10!
    print("\n=== Running Exact MILP on Top LP-Feasible Survivors (m <= 10) ===")
    milp_results: list[dict] = []
    # Prioritize: smallest m first, then Kushilevitz-beating, then highest sensitivity
    candidates = [s for s in all_survivors if s["m"] <= 10]
    candidates.sort(key=lambda s: (s["m"], not s["beats_kushilevitz"], s["target_d"], -s["composed_sens"]))
    for cand in candidates[:40]:
        w_tuple = tuple(cand["weights"])
        target_d = cand["target_d"]
        m = cand["m"]
        comp_s = cand["composed_sens"]
        tag = "KUSH!" if cand["beats_kushilevitz"] else "REC+"
        tlim = 15.0 if m <= 9 else 20.0
        res = solve_weighted_outer_milp(w_tuple, target_d, time_limit_sec=tlim, certify_lp_farkas=False)
        print(
            f"  [MILP {tag}] D={target_d} s={comp_s:2d} m={m:2d} w={w_tuple}: "
            f"{res.status} ({res.math_tier}) vars={res.num_vars} eqs={res.num_constraints} t={res.elapsed_sec:.2f}s"
        )
        rec = {
            **cand,
            "symmetry": res.symmetry_desc,
            "status": res.status,
            "math_tier": res.math_tier,
            "elapsed_sec": res.elapsed_sec,
            "rational_bracket": list(res.rational_bracket) if res.rational_bracket else None,
        }
        if res.status == "FOUND" and res.truth_table is not None:
            alpha_wc, _ = optimize_recursive_weighted_exponent(res.truth_table, m, seed_weights=list(w_tuple))
            rec["alpha_wc"] = alpha_wc
            rec["cert_sha256"] = res.verdict.cert_sha256 if res.verdict else None
            wfile = out_dir / f"WITNESS_D{target_d}_s{comp_s}_m{m}_{'_'.join(map(str, w_tuple))}.json"
            wfile.write_text(
                json.dumps(
                    {
                        "target_d": target_d,
                        "composed_sens": comp_s,
                        "weights": list(w_tuple),
                        "truth_table": res.truth_table,
                        "beats_kushilevitz": cand["beats_kushilevitz"],
                        "rational_bracket": rec["rational_bracket"],
                        "alpha_wc": alpha_wc,
                        "cert_sha256": rec["cert_sha256"],
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            print(f"    *** BREAKTHROUGH / RECORD M2 WITNESS FOUND & SAVED: {wfile.name} (alpha_wc={alpha_wc:.6f}) ***")
        elif res.status == "TIME_LIMIT":
            # Try cyclic symmetry on equal-weight blocks
            gens = equal_weight_cyclic_generators(w_tuple, min_block_for_sym=3)
            if gens:
                res_s = solve_weighted_outer_milp(
                    w_tuple,
                    target_d,
                    time_limit_sec=10.0,
                    symmetry_generators=gens,
                    symmetry_desc="CYCLIC_EQUAL_WEIGHT",
                )
                print(
                    f"    [SYM {tag}] D={target_d} s={comp_s:2d} w={w_tuple}: "
                    f"{res_s.status} ({res_s.math_tier}) vars={res_s.num_vars} t={res_s.elapsed_sec:.2f}s"
                )
                if res_s.status == "FOUND" and res_s.truth_table is not None:
                    alpha_wc, _ = optimize_recursive_weighted_exponent(
                        res_s.truth_table, m, seed_weights=list(w_tuple)
                    )
                    wfile = out_dir / f"WITNESS_SYM_D{target_d}_s{comp_s}_m{m}_{'_'.join(map(str, w_tuple))}.json"
                    wfile.write_text(
                        json.dumps(
                            {
                                "target_d": target_d,
                                "composed_sens": comp_s,
                                "weights": list(w_tuple),
                                "truth_table": res_s.truth_table,
                                "beats_kushilevitz": cand["beats_kushilevitz"],
                                "alpha_wc": alpha_wc,
                                "cert_sha256": res_s.verdict.cert_sha256 if res_s.verdict else None,
                            },
                            indent=2,
                        ),
                        encoding="utf-8",
                    )
                    print(f"    *** SYM M2 WITNESS FOUND & SAVED: {wfile.name} (alpha_wc={alpha_wc:.6f}) ***")
        milp_results.append(rec)

    summary = {
        "stats_by_d": stats_by_d,
        "survivors_count": len(all_survivors),
        "survivors": all_survivors,
        "milp_results": milp_results,
        "total_elapsed_sec": time.perf_counter() - t0,
    }
    (out_dir / "weighted_sym_screen_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nCompleted in {summary['total_elapsed_sec']:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
