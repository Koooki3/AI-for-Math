"""1-Variable Incremental Extension Engine: Extend (n, d) -> (n+1, d) via degree-(d-1) Delta.

Theorem (Exact 1-Variable Extension):
  A valid (n, d) origin-witness f: {0,1}^n -> {0,1} extends to a valid (n+1, d) witness
  F(x, z) = f(x) + z * Delta(x)  iff  there exists Delta: {0,1}^n -> {-1, 0, +1} with:
    1. deg_R(Delta) <= d - 1  (in particular, only sum_{k=0}^{d-1} C(n,k) coefficients!),
    2. Delta(0^n) = +1,
    3. Delta(x) in {0, +1} when f(x) = 0, and Delta(x) in {-1, 0} when f(x) = 1.

Remarkably, the LP relaxation (allowing Delta(x) in [0,1] / [-1,0]) is a small exact LP
that IMMEDIATELY certifies non-extendability if infeasible, and the MILP finds exact
asymmetric extensions WITHOUT ANY SYMMETRY ASSUMPTIONS!
"""
from __future__ import annotations

import itertools
import json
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

from degsens.witnesses import (  # noqa: E402
    witness_3_2,
    witness_6_3_kushilevitz,
    witness_9_4,
)
from mri.certificates import verify_boolean_witness  # noqa: E402


def build_w12_5_mode_a() -> list[int]:
    """f_{3,2}(K_6, f_{3,2}, f_{3,2}) on 6 + 3 + 3 = 12 variables, deg = 5."""
    _, _, tt3 = witness_3_2()
    _, _, tt6 = witness_6_3_kushilevitz()
    out = [0] * (1 << 12)
    for x in range(1 << 12):
        y = tt6[x & 63] | (tt3[(x >> 6) & 7] << 1) | (tt3[(x >> 9) & 7] << 2)
        out[x] = tt3[y]
    return out


def build_w12_5_mode_b() -> list[int]:
    """K_6(f_{3,2}, x1, f_{3,2}, x2, f_{3,2}, x3) putting f_{3,2} on non-triangle {0, 2, 4}."""
    _, _, tt3 = witness_3_2()
    _, _, tt6 = witness_6_3_kushilevitz()
    out = [0] * (1 << 12)
    for x in range(1 << 12):
        b0 = tt3[x & 7]
        b1 = (x >> 3) & 1
        b2 = tt3[(x >> 4) & 7]
        b3 = (x >> 7) & 1
        b4 = tt3[(x >> 8) & 7]
        b5 = (x >> 11) & 1
        y = b0 | (b1 << 1) | (b2 << 2) | (b3 << 3) | (b4 << 4) | (b5 << 5)
        out[x] = tt6[y]
    return out


def extend_by_one_variable(
    f_tt: list[int],
    n: int,
    d: int,
    *,
    label: str = "",
    run_milp: bool = True,
    time_limit_sec: float = 30.0,
) -> dict:
    """Test LP feasibility and (if feasible) run exact MILP to extend f(n, d) -> F(n+1, d).

    Formulation in monomial basis of Delta (weight 1..d-1; weight 0 is fixed c_empty = +1!):
      For each x in {0,1}^n with x != 0:
        Delta(x) = 1 + sum_{1 <= |S| <= d-1, S subseteq x} c_S
      Bounds on Delta(x):
        - If f(x) == 0: 0 <= Delta(x) <= 1  =>  -1 <= sum c_S <= 0
        - If f(x) == 1: -1 <= Delta(x) <= 0 =>  -2 <= sum c_S <= -1
      For exact MILP: introduce binary y_x in {0, 1} for x != 0 representing g(x) = f(x) + Delta(x):
        sum_{S subseteq x} c_S - y_x = -(1 + f(x))  ???
        Wait: g(x) = f(x) + 1 + sum_{S subseteq x} c_S  =>  sum_{S subseteq x} c_S - g(x) = -1 - f(x)!
        WAIT: Check at x=0: g(0) = f(0) + 1 = 1 (automatic!).
        Check at f(x)=0: g(x) = 1 + sum c_S in {0, 1} => Delta(x) = g(x) in {0, 1}!
        Check at f(x)=1: g(x) = 2 + sum c_S in {0, 1} => Delta(x) = g(x) - 1 in {-1, 0}!
        EXACT!!
    """
    t0 = time.perf_counter()
    size = 1 << n
    assert len(f_tt) == size

    # List all non-empty monomials S of size 1..d-1
    mons: list[int] = []
    for k in range(1, d):
        for comb in itertools.combinations(range(n), k):
            m = 0
            for bit in comb:
                m |= 1 << bit
            mons.append(m)
    num_c = len(mons)

    # Build sparse evaluation matrix M[x-1, j] = 1 iff mons[j] subseteq x (for x = 1..size-1)
    # Fast construction by iterating over each monomial m and its supersets!
    rows_m: list[int] = []
    cols_m: list[int] = []
    full_mask = size - 1
    for j, m in enumerate(mons):
        # Iterate over all supersets x of m in {0,1}^n:
        # complement bits = full_mask ^ m; iterate submasks of comp
        comp = full_mask ^ m
        sub = comp
        while True:
            x = m | sub
            rows_m.append(x - 1)
            cols_m.append(j)
            if sub == 0:
                break
            sub = (sub - 1) & comp

    data_m = np.ones(len(rows_m), dtype=np.float64)
    mat_eval = csc_matrix((data_m, (rows_m, cols_m)), shape=(size - 1, num_c))

    # Stage 1: Exact LP relaxation (ZERO binary variables! Only num_c variables!)
    # If f(x)=0: -1 <= (M c)_x <= 0
    # If f(x)=1: -2 <= (M c)_x <= -1
    f_arr = np.array(f_tt[1:], dtype=np.float64)
    lb_row = -1.0 - f_arr
    ub_row = 0.0 - f_arr

    # Solve LP: A_ub = [M; -M], b_ub = [ub_row; -lb_row]
    from scipy.sparse import vstack

    a_ub = vstack([mat_eval, -mat_eval], format="csc")
    b_ub = np.concatenate([ub_row, -lb_row])
    res_lp = linprog(c=np.zeros(num_c), A_ub=a_ub, b_ub=b_ub, bounds=[(None, None)] * num_c, method="highs")
    lp_time = time.perf_counter() - t0

    if not res_lp.success:
        return {
            "label": label,
            "n": n,
            "d": d,
            "num_mon": num_c,
            "lp_feasible": False,
            "milp_status": "LP_INFEASIBLE",
            "lp_sec": round(lp_time, 3),
            "total_sec": round(time.perf_counter() - t0, 3),
        }

    if not run_milp:
        return {
            "label": label,
            "n": n,
            "d": d,
            "num_mon": num_c,
            "lp_feasible": True,
            "milp_status": "NOT_RUN",
            "lp_sec": round(lp_time, 3),
        }

    # Stage 2: Exact MILP! Variables: [c_0..c_{num_c-1}, g_1..g_{size-1}]
    # Equality: M c - g = -1 - f  (since g(x) = f(x) + 1 + (M c)_x)
    from scipy.sparse import eye, hstack

    a_eq = hstack([mat_eval, -eye(size - 1, format="csc")], format="csc")
    rhs = -1.0 - f_arr
    total_vars = num_c + (size - 1)
    lb_v = np.empty(total_vars, dtype=np.float64)
    ub_v = np.empty(total_vars, dtype=np.float64)
    for j, m in enumerate(mons):
        bnd = float(1 << (m.bit_count() + 1))
        lb_v[j] = -bnd
        ub_v[j] = bnd
    lb_v[num_c:] = 0.0
    ub_v[num_c:] = 1.0

    # Notice: if g is binary, c is AUTOMATICALLY integer by Mobius inversion!!
    # So we can set integrality=1 on c AND g (or just g, keeping c integer for solver cuts).
    res_m = milp(
        c=np.zeros(total_vars, dtype=np.float64),
        integrality=np.ones(total_vars, dtype=int),
        bounds=Bounds(lb_v, ub_v),
        constraints=LinearConstraint(a_eq, rhs, rhs),
        options={"time_limit": time_limit_sec},
    )
    tot_time = time.perf_counter() - t0

    if res_m.success and res_m.x is not None:
        g_tt = [1] + [int(round(float(v))) for v in res_m.x[num_c:]]
        ext_tt = list(f_tt) + g_tt  # bit n = 0 => f_tt; bit n = 1 => g_tt
        verdict = verify_boolean_witness(ext_tt, n + 1, claimed_max_degree=d)
        return {
            "label": label,
            "n": n,
            "target_n": n + 1,
            "d": d,
            "num_mon": num_c,
            "lp_feasible": True,
            "milp_status": "FOUND_EXACT_VERIFIED" if verdict.valid else "VERIFICATION_FAILED",
            "verdict": verdict.__dict__,
            "truth_table": ext_tt,
            "lp_sec": round(lp_time, 3),
            "total_sec": round(tot_time, 3),
        }

    st = "MILP_INFEASIBLE" if res_m.status == 2 else f"MILP_TIMEOUT_{res_m.status}"
    return {
        "label": label,
        "n": n,
        "target_n": n + 1,
        "d": d,
        "num_mon": num_c,
        "lp_feasible": True,
        "milp_status": st,
        "lp_sec": round(lp_time, 3),
        "total_sec": round(tot_time, 3),
    }


def main() -> None:
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)

    # 1. Sanity check: restrict Kushilevitz(6,3) to 5 vars -> extend back to (6,3)!
    _, _, tt6 = witness_6_3_kushilevitz()
    r6 = extend_by_one_variable(tt6[:32], 5, 3, label="SANITY_5->6_d3", time_limit_sec=10.0)
    print(f"[SANITY 5->6, d=3] lp={r6['lp_feasible']} milp={r6['milp_status']} t={r6['total_sec']}s", flush=True)

    # 2. Sanity check: restrict (9,4) to 8 vars -> extend back to (9,4)!
    _, _, tt9 = witness_9_4()
    r9 = extend_by_one_variable(tt9[:256], 8, 4, label="SANITY_8->9_d4", time_limit_sec=15.0)
    print(f"[SANITY 8->9, d=4] lp={r9['lp_feasible']} milp={r9['milp_status']} t={r9['total_sec']}s", flush=True)

    # 3. Sanity check: try extending (9,4) -> (10,4) (MUST be impossible since B_4=9!)
    r10 = extend_by_one_variable(tt9, 9, 4, label="NEG_9->10_d4", time_limit_sec=15.0)
    print(f"[NEG    9->10, d=4] lp={r10['lp_feasible']} milp={r10['milp_status']} t={r10['total_sec']}s", flush=True)

    # 4. REAL TEST: Try extending BOTH (12,5) witnesses -> (13,5) WITHOUT ANY SYMMETRY!!
    for name, fn in [("w12_5_modeA_f32_K6_f32_f32", build_w12_5_mode_a), ("w12_5_modeB_K6_with_3_f32", build_w12_5_mode_b)]:
        tt12 = fn()
        v12 = verify_boolean_witness(tt12, 12, claimed_max_degree=5)
        assert v12.valid and v12.degree == 5 and v12.sensitivity_origin == 12
        r13 = extend_by_one_variable(tt12, 12, 5, label=f"EXT_{name}_12->13", time_limit_sec=45.0)
        print(
            f"[EXT 12->13, d=5] {name:28s} | lp={r13['lp_feasible']} milp={r13['milp_status']} "
            f"(lp={r13['lp_sec']}s, tot={r13['total_sec']}s)",
            flush=True,
        )
        if r13["milp_status"] == "FOUND_EXACT_VERIFIED":
            cpath = cert_dir / f"ext_13_5_{name}.json"
            cpath.write_text(json.dumps(r13, indent=2), encoding="utf-8")
            print(f"  !!! FOUND EXACT (13, 5) WITNESS: {cpath} !!!", flush=True)
            # IMMEDIATELY TRY EXTENDING (13, 5) -> (14, 5)!! (KUSHILEVITZ BREAKER!)
            r14 = extend_by_one_variable(r13["truth_table"], 13, 5, label=f"H1_EXT_{name}_13->14", time_limit_sec=60.0)
            print(
                f"[H1 EXT 13->14, d=5] {name:25s} | lp={r14['lp_feasible']} milp={r14['milp_status']} "
                f"(lp={r14['lp_sec']}s, tot={r14['total_sec']}s)",
                flush=True,
            )
            if r14["milp_status"] == "FOUND_EXACT_VERIFIED":
                c14 = cert_dir / f"BREAKTHROUGH_14_5_{name}.json"
                c14.write_text(json.dumps(r14, indent=2), encoding="utf-8")
                print(f"  !!!!!! KUSHILEVITZ BARRIER BROKEN (14, 5): {c14} !!!!!!", flush=True)


if __name__ == "__main__":
    main()
