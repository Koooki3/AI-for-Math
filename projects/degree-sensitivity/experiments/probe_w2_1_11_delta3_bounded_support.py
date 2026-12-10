"""Test if ANY degree-3 Delta: {0,1}^11 -> {-1, 0, 1} satisfies BOTH the forced layer sums DS
AND the mandatory support bounds N_+(L_k) <= S1[k] (equivalently N_-(L_k) <= S0[k]) for all k!

For each y with |y| in 3..8, decompose Delta(y) = u_y - v_y with u_y, v_y in {0, 1}, u_y + v_y <= 1.
Then:
  sum_{|y|=k} u_y <= S1[k]   (and automatically sum_{|y|=k} v_y = sum u_y - DS[k] <= S0[k]!).
Notice on k=3: S1[3]=15, on k=4: S1[4]=13 (EXTREMELY SPARSE!!).
Also on k=8: S0[8]=45, on k=7: S0[7]=155.

First test pure LP relaxation, then exact MILP (with HiGHS)!
"""
from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
S1 = [1, 11, 27, 15, 13, 141, 321, 317, 150, 28, 0, 0]
DS = [S1[k] - S0[k] for k in range(12)]
OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph" / "w2_1_11_delta3_bounded_support.json"


def mobius_weight_coeff(s_size: int, t_size: int, d: int) -> int:
    if s_size <= d:
        return 1 if s_size == t_size else 0
    sgn = 1 if ((d - t_size) & 1) == 0 else -1
    return sgn * math.comb(s_size - t_size - 1, d - t_size)


def main() -> int:
    n = 11
    d = 3
    # Variables:
    # 1. For |T|=2 (55 masks): d2[i] in {-1, 0}  (Wait: u=0, v=-d2 in {0, 1}!)
    # 2. For |T|=3 (165 masks): u3[i], v3[i] in {0, 1}, u3+v3 <= 1, Delta = u3 - v3
    # 3. For |S| in {4, 5, 6, 7, 8} (330+462+462+330+165 = 1749 masks):
    #    u[m], v[m] in {0, 1}, u+v <= 1, and u - v == Mobius(Delta(S))!
    # 4. For |S| = 9 (55 masks): Delta(S) in {0, 1} (so u=Delta, v=0)
    # 5. For |S| = 10: Delta = 0; |S| = 11: Delta = -1!
    masks_by_k = {
        k: [sum(1 << i for i in comb) for comb in itertools.combinations(range(n), k)]
        for k in range(n + 1)
    }

    var_idx: dict[tuple[str, int], int] = {}
    nxt = 0
    # Layer 2: only v_m in {0, 1}, Delta = -v_m
    for m in masks_by_k[2]:
        var_idx[("v", m)] = nxt; nxt += 1
    # Layers 3..8: u_m, v_m in {0, 1}
    for k in range(3, 9):
        for m in masks_by_k[k]:
            var_idx[("u", m)] = nxt; nxt += 1
            var_idx[("v", m)] = nxt; nxt += 1
    nvars = nxt  # 55 + 2*(165+330+462+462+330+165) = 55 + 3828 = 3883 binary vars (only 220 independent!)

    rows, cols, vals, lhs, rhs = [], [], [], [], []
    r = 0

    # u + v <= 1 for layers 3..8
    for k in range(3, 9):
        for m in masks_by_k[k]:
            rows.extend([r, r]); cols.extend([var_idx[("u", m)], var_idx[("v", m)]]); vals.extend([1.0, 1.0])
            lhs.append(-np.inf); rhs.append(1.0); r += 1

    # Layer-sum constraints:
    # Layer 2: sum v_m = 28
    for m in masks_by_k[2]:
        rows.append(r); cols.append(var_idx[("v", m)]); vals.append(1.0)
    lhs.append(28.0); rhs.append(28.0); r += 1

    # Layers 3..8: sum (u_m - v_m) = DS[k] AND sum u_m <= S1[k] (which also enforces sum v_m <= S0[k]!)
    for k in range(3, 9):
        for m in masks_by_k[k]:
            rows.append(r); cols.append(var_idx[("u", m)]); vals.append(1.0)
            rows.append(r); cols.append(var_idx[("v", m)]); vals.append(-1.0)
        lhs.append(float(DS[k])); rhs.append(float(DS[k])); r += 1

        for m in masks_by_k[k]:
            rows.append(r); cols.append(var_idx[("u", m)]); vals.append(1.0)
        lhs.append(-np.inf); rhs.append(float(S1[k])); r += 1

    # Mobius degree <= 3 equations for ALL |S| >= 4:
    for k in range(4, n + 1):
        c0 = mobius_weight_coeff(k, 0, d)
        c2 = mobius_weight_coeff(k, 2, d)
        c3 = mobius_weight_coeff(k, 3, d)
        for comb in itertools.combinations(range(n), k):
            m_full = sum(1 << i for i in comb)
            for c_sub in itertools.combinations(comb, 2):
                m2 = (1 << c_sub[0]) | (1 << c_sub[1])
                rows.append(r); cols.append(var_idx[("v", m2)]); vals.append(float(-c2))
            for c_sub in itertools.combinations(comb, 3):
                m3 = (1 << c_sub[0]) | (1 << c_sub[1]) | (1 << c_sub[2])
                rows.append(r); cols.append(var_idx[("u", m3)]); vals.append(float(c3))
                rows.append(r); cols.append(var_idx[("v", m3)]); vals.append(float(-c3))
            if 4 <= k <= 8:
                rows.append(r); cols.append(var_idx[("u", m_full)]); vals.append(-1.0)
                rows.append(r); cols.append(var_idx[("v", m_full)]); vals.append(1.0)
                lhs.append(float(-c0)); rhs.append(float(-c0)); r += 1
            elif k == 9:
                lhs.append(0.0 - float(c0)); rhs.append(1.0 - float(c0)); r += 1
            elif k == 10:
                lhs.append(0.0 - float(c0)); rhs.append(0.0 - float(c0)); r += 1
            elif k == 11:
                lhs.append(-1.0 - float(c0)); rhs.append(-1.0 - float(c0)); r += 1

    A = csc_matrix((vals, (rows, cols)), shape=(r, nvars))
    bounds = Bounds(np.zeros(nvars), np.ones(nvars))

    t0 = time.perf_counter()
    res_lp = milp(c=np.zeros(nvars), integrality=np.zeros(nvars, dtype=int), bounds=bounds, constraints=LinearConstraint(A, lhs, rhs))
    print(f"[LP relaxation with support bounds N_+ <= S1] status={res_lp.status} feas={res_lp.success} time={time.perf_counter()-t0:.3f}s (nvars={nvars}, ncons={r})", flush=True)

    # Also check: what is the MINIMUM of sum_{L_4} u_m in LP relaxation?!
    c_u4 = np.zeros(nvars)
    for m in masks_by_k[4]:
        c_u4[var_idx[("u", m)]] = 1.0
    # Drop the sum u_4 <= 13 constraint? No, keep it to test feasibility; if LP is already infeasible we're DONE!
    res_milp = None
    if res_lp.success:
        t1 = time.perf_counter()
        res_milp = milp(
            c=np.zeros(nvars),
            integrality=np.ones(nvars, dtype=int),
            bounds=bounds,
            constraints=LinearConstraint(A, lhs, rhs),
            options={"time_limit": 60.0},
        )
        print(f"[MILP with support bounds N_+ <= S1] status={res_milp.status} feas={res_milp.success} time={time.perf_counter()-t1:.3f}s msg={res_milp.message}", flush=True)
    OUT_JSON.write_text(
        json.dumps(
            {
                "nvars": nvars,
                "ncons": r,
                "lp_status": int(res_lp.status),
                "lp_feasible": bool(res_lp.success),
                "milp_status": int(res_milp.status) if res_milp else None,
                "milp_feasible": bool(res_milp.success) if res_milp else None,
                "milp_msg": str(res_milp.message) if res_milp else None,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
