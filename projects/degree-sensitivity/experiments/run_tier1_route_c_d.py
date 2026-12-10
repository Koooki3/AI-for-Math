"""Route C (4 Exact Encodings Benchmark) & Route D (Wei (13,5) Anatomy, Mutation & Exact 1-Var Extension).

Key Mathematical Reduction for 1-Variable Extension (13,5) -> (14,5):
Given any normalized (13,5) witness f_0: {0,1}^13 -> {0,1}, an extension f to (14,5)
with f|_{x_13=0} = f_0 exists iff there exists g(y) = f(1, y) - f_0(y) such that:
  - deg(g) <= 4  (ONLY sum_{k=0}^4 C(13, k) = 1,093 integer monomials c_S!)
  - g(0) = 1  (so c_empty = 1, leaving 1,092 free monomials!)
  - For all y in {0,1}^13:  g(y) in {0, 1} if f_0(y) = 0,  and  g(y) in {-1, 0} if f_0(y) = 1.
Equivalently, f_1(y) = f_0(y) + g(y) in {0, 1} with deg(f_1 - f_0) <= 4 and f_1(0) = 1.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.weighted_comp import load_wei_outer_g9  # noqa: E402
from degsens.witnesses import witness_3_2  # noqa: E402
from mri.certificates import (  # noqa: E402
    mobius_transform_int,
    verify_boolean_witness,
)


def build_wei_13_5_truth_table(outer_g9_tt: list[int]) -> list[int]:
    """Compose outerG9(NAE_3(x0,x1,x2), NAE_3(x3,x4,x5), x6..x12) -> 2^13 truth table."""
    _, _, nae = witness_3_2()
    tt = [0] * (1 << 13)
    for x in range(1 << 13):
        y0 = nae[x & 7]
        y1 = nae[(x >> 3) & 7]
        rest = (x >> 6) & 0x7F
        outer_mask = y0 | (y1 << 1) | (rest << 2)
        tt[x] = outer_g9_tt[outer_mask]
    return tt


def test_1var_extension_lp_and_milp(
    f0_tt: list[int],
    n0: int,
    d: int,
    *,
    run_milp: bool = False,
    time_limit: float = 20.0,
) -> dict:
    """Test whether f0 (n0 vars, deg <= d) extends to (n0+1, d) via deg <= d-1 difference g(y)."""
    t0 = time.perf_counter()
    n_states = 1 << n0
    # Build all subsets S of [n0] with 1 <= |S| <= d - 1 (since c_empty = g(0) = 1 is fixed!)
    monomials = [s for s in range(1, n_states) if s.bit_count() <= d - 1]
    nvars = len(monomials)

    # Constraint matrix M: (M c)_y = sum_{S subseteq y, 1 <= |S| <= d-1} c_S = g(y) - 1
    # Bounds on g(y) = 1 + (M c)_y:
    #   if f0[y] == 0: 0 <= 1 + (Mc)_y <= 1  =>  -1 <= (Mc)_y <= 0
    #   if f0[y] == 1: -1 <= 1 + (Mc)_y <= 0 =>  -2 <= (Mc)_y <= -1
    # Note: y = 0 gives (Mc)_0 = 0 automatically, consistent with f0[0]=0 -> g(0)=1.
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    lb_row = np.empty(n_states - 1, dtype=np.float64)
    ub_row = np.empty(n_states - 1, dtype=np.float64)

    # Fast column-wise construction: for each monomial S, iterate supersets y supseteq S
    all_mask = n_states - 1
    for j, s_mask in enumerate(monomials):
        comp = all_mask ^ s_mask
        sub = comp
        while True:
            y = s_mask | sub
            rows.append(y - 1)
            cols.append(j)
            vals.append(1.0)
            if sub == 0:
                break
            sub = (sub - 1) & comp

    for y in range(1, n_states):
        if f0_tt[y] == 0:
            lb_row[y - 1] = -1.0
            ub_row[y - 1] = 0.0
        else:
            lb_row[y - 1] = -2.0
            ub_row[y - 1] = -1.0

    mat = csc_matrix((vals, (rows, cols)), shape=(n_states - 1, nvars))
    # LP relaxation: convert lb <= M c <= ub to M c <= ub and -M c <= -lb
    from scipy.sparse import vstack

    a_ub = vstack([mat, -mat], format="csc")
    b_ub = np.concatenate([ub_row, -lb_row])
    lp_res = linprog(
        c=np.zeros(nvars, dtype=np.float64),
        A_ub=a_ub,
        b_ub=b_ub,
        bounds=(None, None),
        method="highs",
    )
    t_lp = time.perf_counter() - t0
    out = {
        "n0": n0,
        "target_n": n0 + 1,
        "d": d,
        "num_monomials": nvars,
        "num_rows": n_states - 1,
        "lp_feasible": bool(lp_res.success),
        "lp_status": int(lp_res.status),
        "lp_elapsed_sec": t_lp,
    }
    if lp_res.success and run_milp:
        t_m0 = time.perf_counter()
        # Integer monomial coefficients c_S in Z with safe bound |c_S| <= 2^{|S|}
        var_ub = np.array([float(1 << s.bit_count()) for s in monomials], dtype=np.float64)
        res = milp(
            c=np.zeros(nvars, dtype=np.float64),
            integrality=np.ones(nvars, dtype=int),
            bounds=Bounds(-var_ub, var_ub),
            constraints=[LinearConstraint(mat, lb_row, ub_row)],
            options={"time_limit": time_limit},
        )
        out["milp_status"] = int(res.status)
        out["milp_elapsed_sec"] = time.perf_counter() - t_m0
        if res.x is not None and res.status in (0, 1):
            c_int = np.rint(res.x).astype(int)
            # Reconstruct f_1 = f_0 + g and full 2^{n0+1} table
            g_vals = [1] + [1 + int(v) for v in np.rint(mat @ c_int)]
            f1_tt = [f0_tt[y] + g_vals[y] for y in range(n_states)]
            full_tt = f0_tt + f1_tt
            verdict = verify_boolean_witness(full_tt, n0 + 1, claimed_max_degree=d)
            out["milp_found_valid"] = verdict.valid
            out["verdict"] = verdict.__dict__
    return out


def benchmark_four_encodings(n: int, d: int, time_limit: float = 15.0) -> dict:
    """Compare 4 exact MILP encodings for normalized (n, d) Boolean function existence."""
    n_states = 1 << n
    results: dict[str, dict] = {}

    # --- Encoding 1: Full Truth-Table Binary MILP (2^n binary vars, Mobius vanishing |S| > d) ---
    t0 = time.perf_counter()
    free_masks = [x for x in range(n_states) if x.bit_count() >= 2]
    m2v = {x: idx for idx, x in enumerate(free_masks)}
    nvars1 = len(free_masks)
    r1, c1, v1, b1 = [], [], [], []
    for s in range(n_states):
        pc = s.bit_count()
        if pc <= d:
            continue
        r_id = len(b1)
        const_rhs = 0
        t = s
        while True:
            sgn = 1 if ((pc - t.bit_count()) & 1) == 0 else -1
            if t == 0:
                pass  # y_0 = 0
            elif t.bit_count() == 1:
                const_rhs -= sgn  # y_{e_i} = 1
            else:
                r1.append(r_id)
                c1.append(m2v[t])
                v1.append(float(sgn))
            if t == 0:
                break
            t = (t - 1) & s
        b1.append(float(const_rhs))
    a1 = csc_matrix((v1, (r1, c1)), shape=(len(b1), nvars1))
    res1 = milp(
        c=np.zeros(nvars1),
        integrality=np.ones(nvars1, dtype=int),
        bounds=Bounds(np.zeros(nvars1), np.ones(nvars1)),
        constraints=[LinearConstraint(a1, np.array(b1), np.array(b1))],
        options={"time_limit": time_limit},
    )
    results["1_full_truth_table"] = {
        "nvars": nvars1,
        "neqs": len(b1),
        "nnz": len(v1),
        "status": int(res1.status),
        "elapsed_sec": time.perf_counter() - t0,
    }

    # --- Encoding 2: Mobius Low-Layer Compressed MILP (only |T| <= d binary vars!) ---
    # High-layer y_S = sum_{T subseteq S, |T|<=d} (-1)^{d-|T|} C(|S|-|T|-1, d-|T|) y_T in {0, 1}.
    # Wait: since y_T are integers, y_S is automatically an integer! So we only need 0 <= y_S <= 1!
    t0 = time.perf_counter()
    low_masks = [x for x in range(n_states) if 2 <= x.bit_count() <= d]
    lm2v = {x: idx for idx, x in enumerate(low_masks)}
    nvars2 = len(low_masks)
    r2, c2, v2, lo2, hi2 = [], [], [], [], []
    for s in range(n_states):
        sc = s.bit_count()
        if sc <= d:
            continue
        r_id = len(lo2)
        const_val = 0
        t = s
        while True:
            tc = t.bit_count()
            if tc <= d:
                coeff = math.comb(sc - tc - 1, d - tc)
                if ((d - tc) & 1) == 1:
                    coeff = -coeff
                if tc == 0:
                    pass
                elif tc == 1:
                    const_val += coeff
                else:
                    r2.append(r_id)
                    c2.append(lm2v[t])
                    v2.append(float(coeff))
            if t == 0:
                break
            t = (t - 1) & s
        lo2.append(float(-const_val))
        hi2.append(float(1 - const_val))
    a2 = csc_matrix((v2, (r2, c2)), shape=(len(lo2), nvars2))
    res2 = milp(
        c=np.zeros(nvars2),
        integrality=np.ones(nvars2, dtype=int),
        bounds=Bounds(np.zeros(nvars2), np.ones(nvars2)),
        constraints=[LinearConstraint(a2, np.array(lo2), np.array(hi2))],
        options={"time_limit": time_limit},
    )
    results["2_mobius_compressed"] = {
        "nvars": nvars2,
        "ncons": len(lo2),
        "nnz": len(v2),
        "status": int(res2.status),
        "elapsed_sec": time.perf_counter() - t0,
    }

    # --- Encoding 3: Monomial Basis MILP (only 2 <= |S| <= d integer monomial coeffs!) ---
    t0 = time.perf_counter()
    mons = [s for s in range(n_states) if 2 <= s.bit_count() <= d]
    nvars3 = len(mons)
    r3, c3, v3 = [], [], []
    all_mask = n_states - 1
    free_y = [y for y in range(n_states) if y.bit_count() >= 2]
    y2r = {y: idx for idx, y in enumerate(free_y)}
    for j, sm in enumerate(mons):
        comp = all_mask ^ sm
        sub = comp
        while True:
            y = sm | sub
            r3.append(y2r[y])
            c3.append(j)
            v3.append(1.0)
            if sub == 0:
                break
            sub = (sub - 1) & comp
    lo3 = np.array([-float(y.bit_count()) for y in free_y])
    hi3 = np.array([1.0 - float(y.bit_count()) for y in free_y])
    a3 = csc_matrix((v3, (r3, c3)), shape=(len(free_y), nvars3))
    ub3 = np.array([float(1 << s.bit_count()) for s in mons])
    res3 = milp(
        c=np.zeros(nvars3),
        integrality=np.ones(nvars3, dtype=int),
        bounds=Bounds(-ub3, ub3),
        constraints=[LinearConstraint(a3, lo3, hi3)],
        options={"time_limit": time_limit},
    )
    results["3_monomial_basis"] = {
        "nvars": nvars3,
        "ncons": len(free_y),
        "nnz": len(v3),
        "status": int(res3.status),
        "elapsed_sec": time.perf_counter() - t0,
    }

    # --- Encoding 4: Lazy Constraint Generation on Mobius-Compressed Model (start with |S|=d+1 only!) ---
    t0 = time.perf_counter()
    active_s = [s for s in range(n_states) if s.bit_count() == d + 1]
    seen_s = set(active_s)
    iters = 0
    final_status = -1
    total_cuts = len(active_s)
    while time.perf_counter() - t0 < time_limit:
        iters += 1
        r4, c4, v4, lo4, hi4 = [], [], [], [], []
        for s in active_s:
            sc = s.bit_count()
            r_id = len(lo4)
            const_val = 0
            t = s
            while True:
                tc = t.bit_count()
                if tc <= d:
                    coeff = math.comb(sc - tc - 1, d - tc)
                    if ((d - tc) & 1) == 1:
                        coeff = -coeff
                    if tc == 1:
                        const_val += coeff
                    elif tc >= 2:
                        r4.append(r_id)
                        c4.append(lm2v[t])
                        v4.append(float(coeff))
                if t == 0:
                    break
                t = (t - 1) & s
            lo4.append(float(-const_val))
            hi4.append(float(1 - const_val))
        a4 = csc_matrix((v4, (r4, c4)), shape=(len(lo4), nvars2))
        rem = max(0.5, time_limit - (time.perf_counter() - t0))
        res4 = milp(
            c=np.zeros(nvars2),
            integrality=np.ones(nvars2, dtype=int),
            bounds=Bounds(np.zeros(nvars2), np.ones(nvars2)),
            constraints=[LinearConstraint(a4, np.array(lo4), np.array(hi4))],
            options={"time_limit": rem},
        )
        final_status = int(res4.status)
        if res4.x is None or res4.status != 0:
            break
        # Reconstruct full table via exact Mobius inverse from low_masks and find violated high-layer S!
        x_low = np.rint(res4.x).astype(int)
        # First compute low-layer Mobius coeffs directly
        low_tt = [0] * n_states
        for i in range(n):
            low_tt[1 << i] = 1
        for idx, mask in enumerate(low_masks):
            low_tt[mask] = int(x_low[idx])
        # Compute degree-<=d polynomial coefficients from low_tt on masks |S| <= d
        c_full = mobius_transform_int(low_tt, n)
        for s in range(n_states):
            if s.bit_count() > d:
                c_full[s] = 0
        # Evaluate everywhere via inverse Mobius
        eval_vals = c_full[:]
        for bit in range(n):
            step = 1 << bit
            stride = step << 1
            for base in range(0, n_states, stride):
                for off in range(step):
                    eval_vals[base + off + step] += eval_vals[base + off]
        viol = [s for s in range(n_states) if s.bit_count() > d and eval_vals[s] not in (0, 1) and s not in seen_s]
        if not viol:
            # Found a TRUE valid witness!
            final_status = 0
            break
        # Add up to 64 lowest-weight violated constraints
        viol.sort(key=lambda s: (s.bit_count(), abs(eval_vals[s] - 0.5)), reverse=False)
        add_now = viol[:64]
        active_s.extend(add_now)
        seen_s.update(add_now)
        total_cuts += len(add_now)
    results["4_lazy_mobius_compressed"] = {
        "nvars": nvars2,
        "final_cons": len(active_s),
        "lazy_iters": iters,
        "status": final_status,
        "elapsed_sec": time.perf_counter() - t0,
    }
    return results


def main() -> int:
    out_dir = Path(__file__).resolve().parents[1] / "work" / "tier1-route-cd"
    out_dir.mkdir(parents=True, exist_ok=True)
    report: dict = {}

    # === Part 1: Wei (13, 5) Anatomy & Exact 1-Variable Extension to (14, 5) ===
    print("=== 1. [Wei2026] (13, 5) Witness Anatomy & Exact 1-Var Extension -> (14, 5) ===")
    wei_path = (
        Path(__file__).resolve().parents[1]
        / "work"
        / "ref-degree-sensitivity-lean"
        / "DegreeSensitivity"
        / "Witnesses.lean"
    )
    g9_tt, _, _ = load_wei_outer_g9(wei_path)
    f13_tt = build_wei_13_5_truth_table(g9_tt)
    v13 = verify_boolean_witness(f13_tt, 13, claimed_max_degree=5)
    assert v13.valid and v13.degree == 5 and v13.sensitivity_origin == 13, v13
    layers = [0] * 14
    for x, val in enumerate(f13_tt):
        if val:
            layers[x.bit_count()] += 1
    print(f"Wei (13, 5) verified M2: deg={v13.degree} s0={v13.sensitivity_origin} monomials={v13.nonzero_monomials}")
    print(f"Layer sums S_0..S_13: {layers}")
    print(f"S_2 = {layers[2]}/{math.comb(13, 2)} ({layers[2]/math.comb(13,2):.4f}), S_13 = {layers[13]}/1")
    ext13 = test_1var_extension_lp_and_milp(f13_tt, 13, 5, run_milp=True, time_limit=20.0)
    print(f"Exact 1-var extension (13,5)->(14,5): {ext13}")
    report["wei_13_5"] = {"layers": layers, "ext_to_14_5": ext13}

    # === Part 2: Benchmark 4 Exact Encodings on (9, 4) [feasible] and (10, 4) [infeasible] ===
    print("\n=== 2. Route C: 4-Encoding Exact MILP Benchmark ===")
    for n, d, tlim in ((6, 3, 5.0), (9, 4, 15.0), (10, 4, 15.0)):
        print(f"\n-- Instance (n={n}, d={d}) --")
        bm = benchmark_four_encodings(n, d, time_limit=tlim)
        for name, stat in bm.items():
            print(f"  {name:26s}: {stat}")
        report[f"bench_{n}_{d}"] = bm

    (out_dir / "route_cd_summary.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_dir / 'route_cd_summary.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
