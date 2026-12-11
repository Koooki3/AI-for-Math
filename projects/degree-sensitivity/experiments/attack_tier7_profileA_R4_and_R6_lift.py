"""Tier-7 Deep Attack on Profile A (e = 0):
1. Inspect the R_Delta = 6 valid Delta solutions found by classify_tier7_delta_profileB_and_A.py:
   - Check isomorphism classes and combinatorial structure of their degree-1 & degree-3 spectra.
   - Test IMMEDIATELY whether ANY of them admits a degree-<=5 Boolean lift F_0 (with F_1 = F_0 + Delta)!
     * Note: F_0(y) is FIXED at all 1088 points where Delta(y) != 0, and must satisfy deg(F_0) <= 5
       and F_0(0)=0, F_0(e_i)=1, F_0(e_i+e_j)=1, F_0(1-y)=1-F_0(y)!
     * First check exact R-linear feasibility (is there ANY real polynomial of deg <= 5 matching
       the locked 1088 values + 55 layer-2 ones + 11 layer-1 ones + 1 origin zero, with values in [0,1] on the remaining 960 points?),
       then check exact Boolean {0,1} feasibility via MILP!
2. Decompose R_Delta = 4 (all edge degrees in {0, 2}) into its exact anomaly-type subcases with
   symmetry breaking so HiGHS solves each subcase in seconds!
"""

from __future__ import annotations

import itertools
import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix

import classify_tier7_delta_profileB_and_A as c7


N = 11
TRIPLES = c7.TRIPLES
PAIRS = c7.PAIRS
PAIR_IDX = c7.PAIR_IDX


def build_odd_deg5_walsh_matrix() -> tuple[np.ndarray, list[tuple[int, ...]]]:
    """Walsh matrix for all 1024 inputs with y_0=0 against all 638 odd subsets of size 1, 3, 5."""
    ys = np.zeros((1024, N), dtype=np.int8)
    for idx in range(1024):
        for bit in range(1, N):
            ys[idx, bit] = (idx >> (bit - 1)) & 1
    signs = 1 - 2 * ys  # +1 if y_i=0 else -1
    subsets = (
        list(itertools.combinations(range(N), 1))
        + list(itertools.combinations(range(N), 3))
        + list(itertools.combinations(range(N), 5))
    )
    W = np.empty((1024, len(subsets)), dtype=np.int8)
    for col, sub in enumerate(subsets):
        prod = np.ones(1024, dtype=np.int8)
        for i in sub:
            prod *= signs[:, i]
        W[:, col] = prod
    return W, subsets


def test_delta_lift_to_F0(u1: list[int], u3_nz: list[tuple[list[int], int]], W5: np.ndarray, subsets5: list[tuple[int, ...]]) -> dict:
    """Given an explicit valid Delta (via u1, u3_nz), test whether there exists a self-dual
    degree-<=5 Boolean function F_0 : {0,1}^11 -> {0,1} with F_0(0)=0, F_0(e_i)=1, F_0(e_i+e_j)=1
    and F_0(y) = 0 whenever Delta(y) = +1, F_0(y) = 1 whenever Delta(y) = -1.
    """
    u1_arr = np.array(u1, dtype=int)
    u3_arr = np.zeros(len(TRIPLES), dtype=int)
    for tri, val in u3_nz:
        u3_arr[c7.TRIPLE_IDX[tuple(tri)]] = val
    ok, n_bad, vals8 = c7.check_delta_full(u1_arr, u3_arr)
    assert ok and n_bad == 0
    delta = vals8 // 8  # in {-1, 0, 1} on 1024 points with y_0 = 0

    # Check Hamming-weight-2 layer of delta:
    ys = np.zeros((1024, N), dtype=int)
    for idx in range(1024):
        for bit in range(1, N):
            ys[idx, bit] = (idx >> (bit - 1)) & 1
    wt = ys.sum(axis=1)

    # Determine h_0(y) = 1 - 2*F_0(y) in {-1, +1} constraints on the 1024 points (y_0 = 0):
    # - Delta(y) == +1 => F_0(y) = 0 => h_0(y) = +1
    # - Delta(y) == -1 => F_0(y) = 1 => h_0(y) = -1
    # - wt(y) == 0 (origin) => F_0(0) = 0 => h_0(0) = +1
    # - wt(y) == 1 (e_i, i>=1) => F_0(e_i) = 1 => h_0 = -1
    # - wt(y) == 10 (1 - e_0) => by self-duality, F_0(1-e_0) = 1 - F_0(e_0) = 0 => h_0 = +1
    # - wt(y) == 2 (e_i + e_j, 1<=i<j) => F_0 = 1 (Profile A, e=0!) => h_0 = -1
    # - wt(y) == 9 (1 - e_0 - e_j, j>=1) => by self-duality, F_0 = 1 - F_0(e_0+e_j) = 0 => h_0 = +1
    fixed: dict[int, int] = {}
    conflict = False
    for idx in range(1024):
        req = None
        if delta[idx] == 1:
            req = 1
        elif delta[idx] == -1:
            req = -1
        w = int(wt[idx])
        if w == 0 or w == 10 or w == 9:
            req2 = 1
        elif w == 1 or w == 2:
            req2 = -1
        else:
            req2 = None
        if req is not None and req2 is not None and req != req2:
            conflict = True
        if req is None:
            req = req2
        if req is not None:
            fixed[idx] = req

    if conflict:
        return {"status": "POINTWISE_CONFLICT", "n_fixed": len(fixed)}

    # Check if there is ANY real polynomial h_0 = (1/16) * W5 @ c of odd degree <= 5
    # matching fixed points and lying in [-1, 1] on free points!
    # Variables: c in R^638 (unbounded, actually 16*hat(h_0)(T) in Z! Let's check R-LP first!).
    # Wait: even better, check exact R-linear system on fixed points FIRST (rank / residual),
    # and LP with [-1, 1] bounds on ALL 1024 points!
    fixed_idxs = sorted(fixed.keys())
    free_idxs = [i for i in range(1024) if i not in fixed]

    A_eq = W5[fixed_idxs].astype(float)
    b_eq = np.array([16.0 * fixed[i] for i in fixed_idxs], dtype=float)
    A_ub = np.vstack([W5[free_idxs].astype(float), -W5[free_idxs].astype(float)])
    b_ub = np.full(2 * len(free_idxs), 16.0, dtype=float)

    res_lp = linprog(
        c=np.zeros(W5.shape[1]),
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=(-64.0, 64.0),
        method="highs",
    )
    out = {
        "n_fixed_of_1024": len(fixed_idxs),
        "n_free_of_1024": len(free_idxs),
        "lp_status": int(res_lp.status),
        "lp_message": res_lp.message,
        "lp_feasible": bool(res_lp.success),
    }
    if res_lp.success:
        # Also test exact Boolean MILP!
        # Wait: h_0(y) = 2*b_y - 1 for free y (b_y in {0, 1}), and c_T in Z!
        # Furthermore, pure-light z_T(f) = (c_T + c'_T)/2 - u_T/2 = c_T + u_T/2 (since h_1 = h_0 - 2*Delta => hat(h_1) = hat(h_0) - 2*hat(Delta), so 16*hat(L) = 16*hat(h_0) - 24*hat(Delta) = c_T - 3*u_T? Wait: L = (h_0 + h_1)/2 - Delta/2 = h_0 - (3/2)*Delta!
        # YES! h_1 = 1 - 2(F_0 + Delta) = h_0 - 2*Delta, so (h_0 + h_1)/2 - Delta/2 = h_0 - (3/2)*Delta!
        # Let's check: when Delta=+1, h_0=+1 => L = 1 - 3/2 = -1/2! Correct!
        # So z_T(f) = 16*hat(L)(T) = c_T - 3*u_T for |T| in {1,3}, and c_T for |T|=5!
        # Thus c_T = z_T(f) + 3*u_T in Z!
        n_c = W5.shape[1]
        n_free = len(free_idxs)
        n_tot = n_c + n_free
        A = lil_matrix((len(fixed_idxs) + n_free, n_tot), dtype=float)
        r_lo = np.zeros(len(fixed_idxs) + n_free, dtype=float)
        r_hi = np.zeros(len(fixed_idxs) + n_free, dtype=float)
        for row_i, y_i in enumerate(fixed_idxs):
            A[row_i, :n_c] = W5[y_i]
            r_lo[row_i] = 16.0 * fixed[y_i]
            r_hi[row_i] = 16.0 * fixed[y_i]
        for f_pos, y_i in enumerate(free_idxs):
            row_i = len(fixed_idxs) + f_pos
            A[row_i, :n_c] = W5[y_i]
            A[row_i, n_c + f_pos] = -32.0  # h_0 = 2*b - 1 => 16*h_0 = 32*b - 16
            r_lo[row_i] = -16.0
            r_hi[row_i] = -16.0
        lb = np.concatenate([np.full(n_c, -16.0), np.zeros(n_free)])
        ub = np.concatenate([np.full(n_c, 16.0), np.ones(n_free)])
        res_m = milp(
            c=np.zeros(n_tot),
            integrality=np.ones(n_tot, dtype=int),
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(A.tocsc(), r_lo, r_hi),
            options={"disp": False, "time_limit": 60.0},
        )
        out["milp_status"] = int(res_m.status)
        out["milp_feasible"] = bool(res_m.success)
    return out


def solve_R4_by_subcases() -> list[dict]:
    """Exhaustively classify ALL R_Delta = 4 (Profile A, all edge degrees in {0, 2})
    by splitting on the exact (R_1, R_3) slack partition with full symmetry breaking!

    Since R_Delta = R_1 + R_3 = 4 (both even nonnegative integers):
      1. (R_1=4, R_3=0): two deg-1 anomalies (u_i in {-2, +1}), all u_t in {0, 1}.
         Subcases of u_1 multiset summing to -10:
         - (a) two +1, nine -1? sum = 2 - 9 = -7 != -10 (IMPOSSIBLE!)
         - (b) one +1, one -2, nine -1: sum = 1 - 2 - 9 = -10! (ONLY 1 multiset!)
         - (c) two -2, six -1, three 0: sum = -4 - 6 = -10!
      2. (R_1=2, R_3=2): one deg-1 anomaly (must be u_0 = -2; u_0=+1 gives sum >= -9 > -10 IMPOSSIBLE!)
         and one deg-3 anomaly (either +2 or -1):
         - (a) u_0 = -2, one u_t = +2 (orbit: 0 in t or 0 not in t)
         - (b) u_0 = -2, one u_t = -1 (orbit: 0 in t or 0 not in t)
      3. (R_1=0, R_3=4): all u_i in {-1, 0} (ten -1, one 0: fix u_10 = 0!), two deg-3 anomalies in {-1, +2}:
         - (a) two +2, fourteen +1 (U_3 = 18)
         - (b) one +2, one -1, seventeen +1 (U_3 = 18)
         - (c) two -1, twenty +1 (U_3 = 18)
    """
    u1_vals = [-2, -1, 0, 1]
    u3_vals = [-1, 0, 1, 2]
    n_x1 = N * len(u1_vals)
    n_x3 = len(TRIPLES) * len(u3_vals)
    n_dp = len(PAIRS)
    n_d3 = len(TRIPLES)
    n_base = n_x1 + n_x3 + n_dp + n_d3

    def idx_x1(i: int, vi: int) -> int:
        return i * len(u1_vals) + vi

    def idx_x3(t: int, vi: int) -> int:
        return n_x1 + t * len(u3_vals) + vi

    def idx_dp(p: int) -> int:
        return n_x1 + n_x3 + p

    def idx_w3(t: int) -> int:
        return n_x1 + n_x3 + n_dp + t

    # Base rows (identical to R=4, allow_deg4_edge=False)
    base_rows: list[tuple[dict[int, float], float, float]] = []
    for i in range(N):
        base_rows.append(({idx_x1(i, vi): 1.0 for vi in range(len(u1_vals))}, 1.0, 1.0))
    for t in range(len(TRIPLES)):
        base_rows.append(({idx_x3(t, vi): 1.0 for vi in range(len(u3_vals))}, 1.0, 1.0))
    base_rows.append(({idx_x1(i, vi): float(v) for i in range(N) for vi, v in enumerate(u1_vals) if v != 0}, -10.0, -10.0))
    base_rows.append(({idx_x3(t, vi): float(v) for t in range(len(TRIPLES)) for vi, v in enumerate(u3_vals) if v != 0}, 18.0, 18.0))
    for i in range(N):
        r = {idx_x1(i, vi): float(v) for vi, v in enumerate(u1_vals) if v != 0}
        for t_i, tri in enumerate(TRIPLES):
            if i in tri:
                for vi, v in enumerate(u3_vals):
                    if v != 0:
                        r[idx_x3(t_i, vi)] = float(v)
        base_rows.append((r, 4.0, 4.0))
    for p_i, (a, b) in enumerate(PAIRS):
        r = {idx_dp(p_i): -2.0}
        for t_i, tri in enumerate(TRIPLES):
            if a in tri and b in tri:
                for vi, v in enumerate(u3_vals):
                    if v != 0:
                        r[idx_x3(t_i, vi)] = float(v)
        base_rows.append((r, 0.0, 0.0))
    for t_i, (a, b, c) in enumerate(TRIPLES):
        r = {
            idx_dp(PAIR_IDX[(a, b)]): 1.0,
            idx_dp(PAIR_IDX[(a, c)]): 1.0,
            idx_dp(PAIR_IDX[(b, c)]): 1.0,
            idx_w3(t_i): -1.0,
        }
        for vi, v in enumerate(u3_vals):
            if v != 0:
                r[idx_x3(t_i, vi)] = -float(v)
        base_rows.append((r, 2.0, 2.0))
    base_rows.append(({idx_w3(t_i): 1.0 for t_i in range(len(TRIPLES))}, -105.0, -105.0))

    # Define exact exhaustive subcase constraints:
    # Helper to fix u1 exact vector (up to symmetry!)
    def fix_u1(vec: list[int]) -> list[tuple[dict[int, float], float, float]]:
        return [({idx_x1(i, u1_vals.index(v)): 1.0}, 1.0, 1.0) for i, v in enumerate(vec)]

    def count_u3_val(val: int, cnt: int) -> tuple[dict[int, float], float, float]:
        vi = u3_vals.index(val)
        return ({idx_x3(t, vi): 1.0 for t in range(len(TRIPLES))}, float(cnt), float(cnt))

    subcases: list[tuple[str, list[tuple[dict[int, float], float, float]]]] = [
        # (R1=4, R3=0)
        ("R1=4_R3=0_pos1_neg2", fix_u1([1, -2] + [-1] * 9) + [count_u3_val(-1, 0), count_u3_val(2, 0)]),
        ("R1=4_R3=0_two_neg2", fix_u1([-2, -2, 0, 0, 0] + [-1] * 6) + [count_u3_val(-1, 0), count_u3_val(2, 0)]),
        # (R1=2, R3=2): u1 = [-2, 0, 0, -1*8], plus 1 deg-3 anomaly
        ("R1=2_R3=2_pos2", fix_u1([-2, 0, 0] + [-1] * 8) + [count_u3_val(2, 1), count_u3_val(-1, 0)]),
        ("R1=2_R3=2_neg1", fix_u1([-2, 0, 0] + [-1] * 8) + [count_u3_val(2, 0), count_u3_val(-1, 1)]),
        # (R1=0, R3=4): u1 = [0, -1*10], plus 2 deg-3 anomalies
        ("R1=0_R3=4_two_pos2", fix_u1([0] + [-1] * 10) + [count_u3_val(2, 2), count_u3_val(-1, 0)]),
        ("R1=0_R3=4_pos2_neg1", fix_u1([0] + [-1] * 10) + [count_u3_val(2, 1), count_u3_val(-1, 1)]),
        ("R1=0_R3=4_two_neg1", fix_u1([0] + [-1] * 10) + [count_u3_val(2, 0), count_u3_val(-1, 2)]),
    ]

    lb = np.zeros(n_base, dtype=float)
    ub = np.ones(n_base, dtype=float)
    for t_i in range(n_d3):
        lb[idx_w3(t_i)] = -1.0
        ub[idx_w3(t_i)] = 1.0

    results = []
    for name, extra_rows in subcases:
        t0 = time.time()
        rows = base_rows + extra_rows
        added_y: list[int] = []
        added_y_set: set[int] = set()
        iters = 0
        while True:
            iters += 1
            n_vars = n_base + len(added_y)
            cur_lb = np.concatenate([lb, -np.ones(len(added_y))])
            cur_ub = np.concatenate([ub, np.ones(len(added_y))])
            n_rows = len(rows) + len(added_y)
            A = lil_matrix((n_rows, n_vars), dtype=float)
            r_lo = np.empty(n_rows, dtype=float)
            r_hi = np.empty(n_rows, dtype=float)
            rp = 0
            for rdict, lo_v, hi_v in rows:
                for col, val in rdict.items():
                    A[rp, col] = val
                r_lo[rp] = lo_v
                r_hi[rp] = hi_v
                rp += 1
            for y_pos, y_idx in enumerate(added_y):
                w_row = c7.W_MAT[y_idx]
                for i in range(N):
                    wi = int(w_row[i])
                    for vi, v in enumerate(u1_vals):
                        if v != 0:
                            A[rp, idx_x1(i, vi)] = float(wi * v)
                for t_i in range(len(TRIPLES)):
                    wt = int(w_row[N + t_i])
                    for vi, v in enumerate(u3_vals):
                        if v != 0:
                            A[rp, idx_x3(t_i, vi)] = float(wt * v)
                A[rp, n_base + y_pos] = -8.0
                r_lo[rp] = 0.0
                r_hi[rp] = 0.0
                rp += 1

            res = milp(
                c=np.zeros(n_vars),
                integrality=np.ones(n_vars, dtype=int),
                bounds=Bounds(cur_lb, cur_ub),
                constraints=LinearConstraint(A.tocsc(), r_lo, r_hi),
                options={"disp": False, "time_limit": 90.0},
            )
            if not res.success:
                st = "INFEASIBLE" if res.status == 2 else f"STATUS_{res.status}"
                rec = {"subcase": name, "status": st, "iters": iters, "y_cuts": len(added_y), "elapsed_s": round(time.time() - t0, 3)}
                print(f"  R=4 {name:24s}: {st} (iters={iters}, y_cuts={len(added_y)}, {rec['elapsed_s']}s)")
                results.append(rec)
                break
            x = np.rint(res.x).astype(int)
            u1 = np.array([sum(v * x[idx_x1(i, vi)] for vi, v in enumerate(u1_vals)) for i in range(N)], dtype=int)
            u3 = np.array([sum(v * x[idx_x3(t, vi)] for vi, v in enumerate(u3_vals)) for t in range(len(TRIPLES))], dtype=int)
            ok, n_bad, vals = c7.check_delta_full(u1, u3)
            if ok:
                rec = {
                    "subcase": name,
                    "status": "VALID_DELTA_FOUND",
                    "iters": iters,
                    "y_cuts": len(added_y),
                    "elapsed_s": round(time.time() - t0, 3),
                    "u1": u1.tolist(),
                    "u3_nonzero": [(TRIPLES[k], int(u3[k])) for k in range(len(TRIPLES)) if u3[k] != 0],
                }
                print(f"  R=4 {name:24s}: VALID_DELTA_FOUND!! u1={u1.tolist()} nnz3={int(np.count_nonzero(u3))} ({rec['elapsed_s']}s)")
                results.append(rec)
                break
            else:
                bad_idxs = np.where((vals != -8) & (vals != 0) & (vals != 8))[0]
                dist = np.minimum(np.abs(vals[bad_idxs]), np.minimum(np.abs(vals[bad_idxs] - 8), np.abs(vals[bad_idxs] + 8)))
                order = bad_idxs[np.argsort(-dist)]
                added_now = 0
                for y_idx in order:
                    yi = int(y_idx)
                    if yi not in added_y_set:
                        added_y_set.add(yi)
                        added_y.append(yi)
                        added_now += 1
                        if added_now >= 24:
                            break
                if added_now == 0:
                    raise RuntimeError("No new violated y found!")
    return results


def main() -> None:
    print("=== [1] Testing R_Delta = 6 valid Delta lifts to F_0 (degree <= 5 Boolean function) ===")
    W5, subsets5 = build_odd_deg5_walsh_matrix()
    data = json.loads(Path("projects/degree-sensitivity/work/tier7-delta/delta_classification_results.json").read_text(encoding="utf-8"))
    r6_entry = [r for r in data if r["R_target"] == 6][0]
    lift_results = []
    for idx, sol in enumerate(r6_entry["solutions"]):
        u3_vals_hist = {}
        for _, v in sol["u3_nonzero"]:
            u3_vals_hist[v] = u3_vals_hist.get(v, 0) + 1
        res = test_delta_lift_to_F0(sol["u1"], sol["u3_nonzero"], W5, subsets5)
        res["sol_idx"] = idx
        res["u1"] = sol["u1"]
        res["u3_hist"] = u3_vals_hist
        lift_results.append(res)
        print(f"  R=6 sol #{idx}: u3_hist={u3_vals_hist} | fixed={res.get('n_fixed_of_1024')} | LP_feasible={res.get('lp_feasible')} | MILP_feasible={res.get('milp_feasible')}")

    print("\n=== [2] Exact Subcase Classification of R_Delta = 4 (Profile A, all edge degrees in {0, 2}) ===")
    r4_results = solve_R4_by_subcases()
    # If any R=4 valid Delta found, test lifting it immediately!
    for r in r4_results:
        if r["status"] == "VALID_DELTA_FOUND":
            lift = test_delta_lift_to_F0(r["u1"], r["u3_nonzero"], W5, subsets5)
            r["lift_test"] = lift
            print(f"    -> LIFT TEST for R=4 {r['subcase']}: LP_feasible={lift.get('lp_feasible')} MILP_feasible={lift.get('milp_feasible')}")

    out = {"r6_lift_tests": lift_results, "r4_subcases": r4_results}
    Path("projects/degree-sensitivity/work/tier7-delta/profileA_R4_R6_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print("\nSaved to projects/degree-sensitivity/work/tier7-delta/profileA_R4_R6_results.json")


if __name__ == "__main__":
    main()
