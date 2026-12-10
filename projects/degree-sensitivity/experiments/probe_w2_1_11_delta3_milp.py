"""Sharp Exact MILP / Feasibility Probe on the UNIQUE surviving `(S0, S1)` profile of `w=(2, 1^11), D=5`!

  S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
  S1 = [1, 11, 27,  15,  13, 141, 321, 317, 150, 28, 0, 0]

Phase 1 (TINY, 208 vars!): Does a degree-3 function Delta: {0,1}^11 -> {-1, 0, 1} even exist with:
  - Delta(0) = 1
  - Delta(e_j) = 0 (all 11)
  - Delta(y) in {-1, 0} on |y|=2, sum = -28
  - Delta(y) in {0, 1}  on |y|=9, sum = +28
  - Delta(y) = 0        on |y|=10
  - Delta(1^11) = -1
  - sum_{|y|=k} Delta(y) = S1[k] - S0[k] for all k=0..11!
  AND check the exact Möbius-compressed MILP (with HiGHS + optional symmetry-breaking on layer 2)!

Phase 2 (if Phase 1 is feasible): Solve the FULL coupled (F_0, F_1) MILP with ALL pinned layers
  (F_0 fixed on layers 0,1,2,9,10,11; F_1 fixed on layers 0,1,10,11; deg(F_0)<=5; deg(F_1-F_0)<=3)!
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
OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph" / "w2_1_11_delta3_probe.json"


def mobius_weight_coeff(s_size: int, t_size: int, d: int) -> int:
    """For deg(g) <= d and |S| > d: g(S) = sum_{T subset S, |T| <= d} (-1)^(d-|T|) C(|S|-|T|-1, d-|T|) g(T)."""
    if s_size <= d:
        return 1 if s_size == t_size else 0
    sgn = 1 if ((d - t_size) & 1) == 0 else -1
    return sgn * math.comb(s_size - t_size - 1, d - t_size)


def test_delta_deg3(time_limit: float = 30.0) -> dict:
    """Test if ANY degree-3 function Delta: {0,1}^11 -> {-1, 0, 1} matches the forced profile DS!"""
    n = 11
    d = 3
    # Independent integer variables: Delta(T) for |T| in {2, 3} (55 + 165 = 220 integer vars!)
    # Because |T|=0 -> Delta(0)=1, |T|=1 -> Delta(e_j)=0!
    masks_2 = [sum(1 << i for i in comb) for comb in itertools.combinations(range(n), 2)]
    masks_3 = [sum(1 << i for i in comb) for comb in itertools.combinations(range(n), 3)]
    var_masks = masks_2 + masks_3
    mask_to_col = {m: idx for idx, m in enumerate(var_masks)}
    nvars = len(var_masks)  # 220!

    # Variable bounds: on |T|=2, Delta(T) in {-1, 0}; on |T|=3, Delta(T) in {-1, 0, 1}!
    lb = np.array([-1.0] * len(masks_2) + [-1.0] * len(masks_3))
    ub = np.array([0.0] * len(masks_2) + [1.0] * len(masks_3))
    integrality = np.ones(nvars, dtype=int)

    rows, cols, vals, lhs, rhs = [], [], [], [], []
    r_idx = 0

    # Layer-sum equations for |T|=2 and |T|=3 (others follow automatically from deg <= 3 once |S|=10,11 fixed!)
    for col in range(len(masks_2)):
        rows.append(r_idx); cols.append(col); vals.append(1.0)
    lhs.append(float(DS[2])); rhs.append(float(DS[2])); r_idx += 1

    for col in range(len(masks_2), nvars):
        rows.append(r_idx); cols.append(col); vals.append(1.0)
    lhs.append(float(DS[3])); rhs.append(float(DS[3])); r_idx += 1

    # Higher-layer constraints for ALL S with |S| >= 4:
    # Delta(S) = c0 * 1 + sum_{|T|=2, T sub S} c2 * Delta(T) + sum_{|T|=3, T sub S} c3 * Delta(T)
    for k in range(4, n + 1):
        c0 = mobius_weight_coeff(k, 0, d)
        c2 = mobius_weight_coeff(k, 2, d)
        c3 = mobius_weight_coeff(k, 3, d)
        if k == 9:
            lo_v, hi_v = 0.0, 1.0  # F0 = 0 on layer 9 => Delta in {0, 1}!
        elif k == 10:
            lo_v, hi_v = 0.0, 0.0  # F0 = F1 = 0 on layer 10 => Delta = 0!
        elif k == 11:
            lo_v, hi_v = -1.0, -1.0  # F0 = 1, F1 = 0 => Delta = -1!
        else:
            lo_v, hi_v = -1.0, 1.0
        for comb in itertools.combinations(range(n), k):
            # Subsets of size 2 and 3 inside comb
            for c_sub in itertools.combinations(comb, 2):
                m = (1 << c_sub[0]) | (1 << c_sub[1])
                rows.append(r_idx); cols.append(mask_to_col[m]); vals.append(float(c2))
            for c_sub in itertools.combinations(comb, 3):
                m = (1 << c_sub[0]) | (1 << c_sub[1]) | (1 << c_sub[2])
                rows.append(r_idx); cols.append(mask_to_col[m]); vals.append(float(c3))
            lhs.append(lo_v - float(c0))
            rhs.append(hi_v - float(c0))
            r_idx += 1

    A = csc_matrix((vals, (rows, cols)), shape=(r_idx, nvars))
    t0 = time.perf_counter()
    # First check pure LP relaxation!
    res_lp = milp(
        c=np.zeros(nvars),
        integrality=np.zeros(nvars, dtype=int),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A, lhs, rhs),
    )
    t_lp = time.perf_counter() - t0
    print(f"[Delta deg<=3 LP] status={res_lp.status} success={res_lp.success} time={t_lp:.3f}s (nvars={nvars}, ncons={r_idx})", flush=True)

    # Now solve exact MILP!
    t1 = time.perf_counter()
    res_milp = milp(
        c=np.zeros(nvars),
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A, lhs, rhs),
        options={"time_limit": time_limit, "disp": False},
    )
    t_m = time.perf_counter() - t1
    print(f"[Delta deg<=3 MILP] status={res_milp.status} success={res_milp.success} time={t_m:.3f}s msg={res_milp.message}", flush=True)
    out = {
        "nvars": nvars,
        "ncons": r_idx,
        "lp_status": int(res_lp.status),
        "lp_feasible": bool(res_lp.success),
        "milp_status": int(res_milp.status),
        "milp_feasible": bool(res_milp.success),
        "milp_time_sec": round(t_m, 3),
        "milp_msg": str(res_milp.message),
    }
    if res_milp.success:
        x_int = np.round(res_milp.x).astype(int)
        # Reconstruct full Delta truth table on 2^11 and verify exact degree <= 3!
        tt = np.zeros(1 << n, dtype=int)
        tt[0] = 1
        for col, m in enumerate(var_masks):
            tt[m] = int(x_int[col])
        for k in range(4, n + 1):
            c0 = mobius_weight_coeff(k, 0, d)
            c2 = mobius_weight_coeff(k, 2, d)
            c3 = mobius_weight_coeff(k, 3, d)
            for comb in itertools.combinations(range(n), k):
                m_full = sum(1 << i for i in comb)
                v = c0
                for c_sub in itertools.combinations(comb, 2):
                    v += c2 * tt[(1 << c_sub[0]) | (1 << c_sub[1])]
                for c_sub in itertools.combinations(comb, 3):
                    v += c3 * tt[(1 << c_sub[0]) | (1 << c_sub[1]) | (1 << c_sub[2])]
                tt[m_full] = v
        vals_set = sorted(set(int(v) for v in tt))
        layer_sums = [int(sum(tt[m] for m in range(1 << n) if m.bit_count() == k)) for k in range(n + 1)]
        layer_neg = [int(sum(1 for m in range(1 << n) if m.bit_count() == k and tt[m] == -1)) for k in range(n + 1)]
        layer_pos = [int(sum(1 for m in range(1 << n) if m.bit_count() == k and tt[m] == 1)) for k in range(n + 1)]
        print(f"  FOUND EXACT DEGREE-3 DELTA! values={vals_set}", flush=True)
        print(f"  layer_sums={layer_sums} (target={DS})", flush=True)
        print(f"  layer_neg={layer_neg}", flush=True)
        print(f"  layer_pos={layer_pos}", flush=True)
        # Check compatibility with S0, S1:
        # Delta(y) = +1 => F0(y)=0, F1(y)=1; Delta(y) = -1 => F0(y)=1, F1(y)=0!
        # So MUST have layer_neg[k] <= S0[k] and layer_pos[k] <= S1[k] and S0[k] <= C(11,k) - layer_pos[k]!
        compat = all(layer_neg[k] <= S0[k] and layer_pos[k] <= S1[k] for k in range(12))
        print(f"  layer_neg <= S0 and layer_pos <= S1 compatible? {compat}", flush=True)
        out["found_delta"] = {
            "values": vals_set,
            "layer_sums": layer_sums,
            "layer_neg": layer_neg,
            "layer_pos": layer_pos,
            "compatible_with_S0_S1": compat,
        }
    return out


def main() -> int:
    res = test_delta_deg3(time_limit=45.0)
    OUT_JSON.write_text(json.dumps(res, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
