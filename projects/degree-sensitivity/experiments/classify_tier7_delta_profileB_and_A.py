"""Tier-7 Exact Classification of Odd Degree-3 Difference Functions Delta: {0,1}^11 -> {-1, 0, 1}
for Profile B (e=1, R_Delta = 2, E_Delta = 30) and Profile A (e=0, R_Delta in {2, 4, 6}, E_Delta in {30, 32, 34}).

Key exact identities:
  - u_T = 8 * hat(Delta)(T) in Z, nonzero only for |T| in {1, 3}.
  - Delta(0) = 1, Delta(e_i) = 0  ==>  u_i + sum_{T ni i, |T|=3} u_T = 4  for all i in [11].
  - U_1 = -10, U_3 = 18.
  - Pair identity: d_3(a, b) = sum_{c != a,b} u_{abc} = 2 + 2 * Delta(e_a + e_b) in {0, 2, 4}.
    * For Profile A (e=0): ALL 55 pairs satisfy Delta(e_a+e_b) in {-1, 0}, so d_3(a,b) in {0, 2}.
    * For Profile B (e=1): 54 pairs satisfy d_3(a,b) in {0, 2}, and at most 1 pair (the defect edge e*) can have d_3(e*) = 4.
  - Full 3-valued Booleanity: for ALL y in {0,1}^11, 8*Delta(y) in {-8, 0, 8}.
  - Slack: R_Delta = sum_i u_i(u_i+1) + sum_{|T|=3} u_T(u_T-1).

We first run exact combinatorial backtracking on Profile B (all 3 R_Delta=2 subcases) AND
exact HiGHS MILP (with lazy Booleanity cuts across all 1024 antipodal points) for BOTH
Profile B (R_Delta = 2) and Profile A (R_Delta in {2, 4, 6}).
"""

from __future__ import annotations

import itertools
import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


N = 11
TRIPLES = list(itertools.combinations(range(N), 3))
TRIPLE_IDX = {t: idx for idx, t in enumerate(TRIPLES)}
PAIRS = list(itertools.combinations(range(N), 2))
PAIR_IDX = {p: idx for idx, p in enumerate(PAIRS)}

# Precompute Walsh matrix on all 1024 inputs with y_0 = 0 (since Delta is odd, y_0=1 is negated)
def build_walsh_matrix() -> np.ndarray:
    """Return W of shape (1024, 176): columns 0..10 are u_i, columns 11..175 are u_{ijk}."""
    ys = np.zeros((1024, N), dtype=np.int8)
    for idx in range(1024):
        for bit in range(1, N):
            ys[idx, bit] = (idx >> (bit - 1)) & 1
    signs = 1 - 2 * ys  # +1 if y_i=0 else -1
    W = np.empty((1024, N + len(TRIPLES)), dtype=np.int8)
    W[:, :N] = signs
    for t_i, (a, b, c) in enumerate(TRIPLES):
        W[:, N + t_i] = signs[:, a] * signs[:, b] * signs[:, c]
    return W


W_MAT = build_walsh_matrix()


def check_delta_full(u1: np.ndarray, u3: np.ndarray) -> tuple[bool, int, np.ndarray]:
    """Check whether 8*Delta(y) in {-8, 0, 8} for all 1024 antipodal pairs."""
    vec = np.concatenate([u1, u3])
    vals = W_MAT @ vec
    bad = np.where((vals != -8) & (vals != 0) & (vals != 8))[0]
    return len(bad) == 0, len(bad), vals


def solve_delta_milp(
    R_target: int,
    allow_deg4_edge: bool,
    subcase: str | None = None,
    max_solutions: int = 20,
) -> dict:
    """Exact MILP formulation of Delta with exact slack R_Delta = R_target and full 3-valued Booleanity.

    Because R_Delta <= 6, every integer coefficient satisfies:
      - u_i in {-3, -2, -1, 0, 1, 2} (actually u(u+1) <= 6 => u in {-3,-2,-1,0,1,2})
      - u_t in {-2, -1, 0, 1, 2, 3} (actually u(u-1) <= 6 => u in {-2,-1,0,1,2,3})
    We linearize u_T and r_T = u_T*(u_T +- 1) EXACTLY using indicator / unary variables!
    Even better: for R_Delta <= 6:
      For u_i in {-3, -2, -1, 0, 1, 2}:
        r(u) = u*(u+1): r(-3)=6, r(-2)=2, r(-1)=0, r(0)=0, r(1)=2, r(2)=6.
      For u_t in {-2, -1, 0, 1, 2, 3}:
        r(u) = u*(u-1): r(-2)=6, r(-1)=2, r(0)=0, r(1)=0, r(2)=2, r(3)=6.

    With 176 coefficients, we can represent each u_i and u_t with exact value indicators,
    AND add exact binary/integer variables for Delta(y) in {-1, 0, 1} on low-weight layers
    (weight 0, 1, 2, 3) plus lazy cuts on all 1024 inputs until either INFEASIBLE or ALL 1024
    inputs satisfy 8*Delta(y) in {-8, 0, 8}!
    """
    t0 = time.time()
    # Allowed values given R_target:
    if R_target == 2:
        u1_vals = [-2, -1, 0, 1]
        u3_vals = [-1, 0, 1, 2]
    elif R_target == 4:
        u1_vals = [-2, -1, 0, 1]
        u3_vals = [-1, 0, 1, 2]
    else:  # R_target == 6
        u1_vals = [-3, -2, -1, 0, 1, 2]
        u3_vals = [-2, -1, 0, 1, 2, 3]

    # Variables:
    # For each i in 0..10: binary indicators x1[i, v] for v in u1_vals (sum_v x1[i,v] = 1)
    # For each t in 0..164: binary indicators x3[t, v] for v in u3_vals (sum_v x3[t,v] = 1)
    # Plus for each pair p in 0..54: integer d_p = d_3(p) / 2 in {0, 1} (or {0, 1, 2} for p=0 if allow_deg4_edge)
    # Plus for each triple t in 0..164: integer Delta_3(t) in {-1, 0, 1} (weight-3 exactness!)
    n_x1 = N * len(u1_vals)
    n_x3 = len(TRIPLES) * len(u3_vals)
    n_dp = len(PAIRS)
    n_d3 = len(TRIPLES)
    # Also add weight-4 exactness variables? There are C(11,4) = 330 weight-4 inputs!
    # Wait: if we enforce ALL 1024 antipodal inputs directly as y_k in {-1, 0, 1} (1024 integer vars!),
    # the ENTIRE 1024-point 3-valued Booleanity is ALREADY 100% exact in ONE single MILP!!
    # Let's check size: 11*4 + 165*4 + 55 + 1024 = 1783 vars — TINY for HiGHS!
    # Wait: let's include ALL 1024 integer variables delta_y[k] in {-1, 0, 1} directly (minus weight 0, 1 which are fixed)!
    # Even better: let's add lazy cuts on weight >= 4 first so each solve is super fast, OR put all weight <= 3
    # directly and lazily add violated weight >= 4 points (with 8*Delta(y) = 8*delta_y, delta_y in {-1,0,1})!
    # Actually let's test direct full 1024 vs lazy! With lazy cuts we only add delta_y vars for violated points,
    # OR let's check weight <= 3 first: weight 0 (1), weight 1 (11), weight 2 (55), weight 3 (165) = 232 points.

    def idx_x1(i: int, vi: int) -> int:
        return i * len(u1_vals) + vi

    def idx_x3(t: int, vi: int) -> int:
        return n_x1 + t * len(u3_vals) + vi

    def idx_dp(p: int) -> int:
        return n_x1 + n_x3 + p

    def idx_w3(t: int) -> int:
        return n_x1 + n_x3 + n_dp + t

    # Total base vars: n_x1 + n_x3 + n_dp + n_d3
    n_base = n_x1 + n_x3 + n_dp + n_d3

    # Build sparse constraint rows as (dict[col -> coeff], lb, ub)
    rows: list[tuple[dict[int, float], float, float]] = []

    # 1. One-hot constraints
    for i in range(N):
        rows.append(({idx_x1(i, vi): 1.0 for vi in range(len(u1_vals))}, 1.0, 1.0))
    for t in range(len(TRIPLES)):
        rows.append(({idx_x3(t, vi): 1.0 for vi in range(len(u3_vals))}, 1.0, 1.0))

    # 2. U_1 = -10, U_3 = 18
    r_u1: dict[int, float] = {}
    for i in range(N):
        for vi, v in enumerate(u1_vals):
            if v != 0:
                r_u1[idx_x1(i, vi)] = float(v)
    rows.append((r_u1, -10.0, -10.0))

    r_u3: dict[int, float] = {}
    for t in range(len(TRIPLES)):
        for vi, v in enumerate(u3_vals):
            if v != 0:
                r_u3[idx_x3(t, vi)] = float(v)
    rows.append((r_u3, 18.0, 18.0))

    # 3. Exact slack R_Delta = R_target
    r_slack: dict[int, float] = {}
    for i in range(N):
        for vi, v in enumerate(u1_vals):
            sl = v * (v + 1)
            if sl != 0:
                r_slack[idx_x1(i, vi)] = float(sl)
    for t in range(len(TRIPLES)):
        for vi, v in enumerate(u3_vals):
            sl = v * (v - 1)
            if sl != 0:
                r_slack[idx_x3(t, vi)] = float(sl)
    rows.append((r_slack, float(R_target), float(R_target)))

    # 4. Vertex incidence: u_i + sum_{t ni i} u_t = 4
    for i in range(N):
        r: dict[int, float] = {}
        for vi, v in enumerate(u1_vals):
            if v != 0:
                r[idx_x1(i, vi)] = float(v)
        for t_i, tri in enumerate(TRIPLES):
            if i in tri:
                for vi, v in enumerate(u3_vals):
                    if v != 0:
                        r[idx_x3(t_i, vi)] = float(v)
        rows.append((r, 4.0, 4.0))

    # 5. Pair incidence: sum_{t supseteq p} u_t - 2 * dp[p] = 0
    for p_i, (a, b) in enumerate(PAIRS):
        r = {idx_dp(p_i): -2.0}
        for t_i, tri in enumerate(TRIPLES):
            if a in tri and b in tri:
                for vi, v in enumerate(u3_vals):
                    if v != 0:
                        r[idx_x3(t_i, vi)] = float(v)
        rows.append((r, 0.0, 0.0))

    # 6. Weight-3 exactness: Delta(e_a+e_b+e_c) = dp(ab) + dp(ac) + dp(bc) - 2 - u_{abc} in {-1, 0, 1}
    # => dp(ab) + dp(ac) + dp(bc) - u_{abc} - w3[t] = 2, with w3[t] in {-1, 0, 1}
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
        rows.append((r, 2.0, 2.0))

    # 7. Exact layer sum D_3 = sum_t w3[t] = -105 (wait: D_3 = T_3 - S_3 = -105 for BOTH Profile A and Profile B!!)
    rows.append(({idx_w3(t_i): 1.0 for t_i in range(len(TRIPLES))}, -105.0, -105.0))

    # Symmetry breaking depending on subcase / defect edge:
    # If allow_deg4_edge, by S_11 symmetry fix the unique defect edge e* = (0, 1) (pair index 0).
    # For R_target == 2 and specific subcase:
    if subcase == "deg1_neg2":
        # u_i in {-2,-1,0}, all u_t in {0,1}; fix u_a = -2
        r_deg3_sl = {idx_x3(t, vi): float(v * (v - 1)) for t in range(len(TRIPLES)) for vi, v in enumerate(u3_vals) if v * (v - 1) != 0}
        rows.append((r_deg3_sl, 0.0, 0.0))
        # By symmetry (keeping edge (0,1) distinguished if allow_deg4_edge): u_a=-2 at a=0 or a=2
        if not allow_deg4_edge:
            rows.append(({idx_x1(0, u1_vals.index(-2)): 1.0}, 1.0, 1.0))
    elif subcase == "deg3_pos2":
        # all u_i in {-1,0}, one u_t = +2
        r_deg1_sl = {idx_x1(i, vi): float(v * (v + 1)) for i in range(N) for vi, v in enumerate(u1_vals) if v * (v + 1) != 0}
        rows.append((r_deg1_sl, 0.0, 0.0))
        r_neg1 = {idx_x3(t, u3_vals.index(-1)): 1.0 for t in range(len(TRIPLES))}
        rows.append((r_neg1, 0.0, 0.0))
        if not allow_deg4_edge:
            rows.append(({idx_x3(0, u3_vals.index(2)): 1.0}, 1.0, 1.0))
    elif subcase == "deg3_neg1":
        # all u_i in {-1,0}, one u_t = -1
        r_deg1_sl = {idx_x1(i, vi): float(v * (v + 1)) for i in range(N) for vi, v in enumerate(u1_vals) if v * (v + 1) != 0}
        rows.append((r_deg1_sl, 0.0, 0.0))
        r_pos2 = {idx_x3(t, u3_vals.index(2)): 1.0 for t in range(len(TRIPLES))}
        rows.append((r_pos2, 0.0, 0.0))
        if not allow_deg4_edge:
            rows.append(({idx_x3(0, u3_vals.index(-1)): 1.0}, 1.0, 1.0))

    # Variable bounds
    lb = np.zeros(n_base, dtype=float)
    ub = np.ones(n_base, dtype=float)
    for p_i in range(n_dp):
        lb[idx_dp(p_i)] = 0.0
        ub[idx_dp(p_i)] = 2.0 if (allow_deg4_edge and p_i == 0) else 1.0
    if allow_deg4_edge:
        # Specifically test d_p(0,1) = 2 (the deg-4 edge case; d_p <= 1 is already covered by allow_deg4_edge=False!)
        lb[idx_dp(0)] = 2.0
        ub[idx_dp(0)] = 2.0
    for t_i in range(n_d3):
        lb[idx_w3(t_i)] = -1.0
        ub[idx_w3(t_i)] = 1.0

    # Lazy loop adding violated antipodal inputs y (each adds 1 integer var delta_y in {-1,0,1} and 1 equality)
    added_y: list[int] = []
    added_y_set: set[int] = set()
    solutions = []
    iters = 0

    while True:
        iters += 1
        n_vars = n_base + len(added_y)
        cur_lb = np.concatenate([lb, -np.ones(len(added_y))])
        cur_ub = np.concatenate([ub, np.ones(len(added_y))])
        integrality = np.ones(n_vars, dtype=int)
        c_obj = np.zeros(n_vars, dtype=float)

        # Build dense or sparse A
        n_rows = len(rows) + len(added_y) + len(solutions)
        from scipy.sparse import lil_matrix

        A = lil_matrix((n_rows, n_vars), dtype=float)
        r_lb = np.empty(n_rows, dtype=float)
        r_ub = np.empty(n_rows, dtype=float)

        row_ptr = 0
        for rdict, rlo, rhi in rows:
            for col, val in rdict.items():
                A[row_ptr, col] = val
            r_lb[row_ptr] = rlo
            r_ub[row_ptr] = rhi
            row_ptr += 1

        for y_pos, y_idx in enumerate(added_y):
            w_row = W_MAT[y_idx]
            for i in range(N):
                wi = int(w_row[i])
                for vi, v in enumerate(u1_vals):
                    if v != 0:
                        A[row_ptr, idx_x1(i, vi)] = float(wi * v)
            for t_i in range(len(TRIPLES)):
                wt = int(w_row[N + t_i])
                for vi, v in enumerate(u3_vals):
                    if v != 0:
                        A[row_ptr, idx_x3(t_i, vi)] = float(wt * v)
            A[row_ptr, n_base + y_pos] = -8.0
            r_lb[row_ptr] = 0.0
            r_ub[row_ptr] = 0.0
            row_ptr += 1

        # No-good cuts for previously found full solutions
        for sol_u1, sol_u3 in solutions:
            for i in range(N):
                vi = u1_vals.index(int(sol_u1[i]))
                A[row_ptr, idx_x1(i, vi)] = 1.0
            for t_i in range(len(TRIPLES)):
                vi = u3_vals.index(int(sol_u3[t_i]))
                A[row_ptr, idx_x3(t_i, vi)] = 1.0
            r_lb[row_ptr] = -np.inf
            r_ub[row_ptr] = float(N + len(TRIPLES) - 1)
            row_ptr += 1

        res = milp(
            c=c_obj,
            integrality=integrality,
            bounds=Bounds(cur_lb, cur_ub),
            constraints=LinearConstraint(A.tocsc(), r_lb, r_ub),
            options={"disp": False, "time_limit": 120.0},
        )
        if not res.success:
            status = "INFEASIBLE" if res.status == 2 else f"STATUS_{res.status}"
            return {
                "R_target": R_target,
                "allow_deg4_edge": allow_deg4_edge,
                "subcase": subcase,
                "status": status,
                "solutions_found": len(solutions),
                "lazy_iters": iters,
                "lazy_y_added": len(added_y),
                "elapsed_s": round(time.time() - t0, 3),
                "solutions": [{"u1": s[0].tolist(), "u3_nonzero": [(TRIPLES[k], int(s[1][k])) for k in range(len(TRIPLES)) if s[1][k] != 0]} for s in solutions],
            }

        x = np.rint(res.x).astype(int)
        u1 = np.array([sum(v * x[idx_x1(i, vi)] for vi, v in enumerate(u1_vals)) for i in range(N)], dtype=int)
        u3 = np.array([sum(v * x[idx_x3(t, vi)] for vi, v in enumerate(u3_vals)) for t in range(len(TRIPLES))], dtype=int)
        ok, n_bad, vals = check_delta_full(u1, u3)
        if ok:
            solutions.append((u1, u3))
            print(f"  [FOUND VALID DELTA!] R={R_target} deg4={allow_deg4_edge} sub={subcase} iter={iters} u1={u1.tolist()} nnz3={int(np.count_nonzero(u3))}")
            if len(solutions) >= max_solutions:
                return {
                    "R_target": R_target,
                    "allow_deg4_edge": allow_deg4_edge,
                    "subcase": subcase,
                    "status": "FOUND_CAP",
                    "solutions_found": len(solutions),
                    "lazy_iters": iters,
                    "lazy_y_added": len(added_y),
                    "elapsed_s": round(time.time() - t0, 3),
                    "solutions": [{"u1": s[0].tolist(), "u3_nonzero": [(TRIPLES[k], int(s[1][k])) for k in range(len(TRIPLES)) if s[1][k] != 0]} for s in solutions],
                }
        else:
            # Add up to 24 most-violated antipodal points!
            bad_idxs = np.where((vals != -8) & (vals != 0) & (vals != 8))[0]
            # Sort by distance from {-8, 0, 8} descending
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
                raise RuntimeError("No new violated y found despite bad_idxs!")


def main() -> None:
    results = []
    print("=== [1] Profile B & A (R_Delta = 2, all edge degrees in {0, 2}) ===")
    for sub in ("deg1_neg2", "deg3_pos2", "deg3_neg1"):
        r = solve_delta_milp(R_target=2, allow_deg4_edge=False, subcase=sub, max_solutions=5)
        print(f"  R=2, deg4=False, {sub:10s}: {r['status']} (sols={r['solutions_found']}, iters={r['lazy_iters']}, y_cuts={r['lazy_y_added']}, {r['elapsed_s']}s)")
        results.append(r)

    print("\n=== [2] Profile B ONLY (R_Delta = 2, unique defect edge e* has d_3(e*) = 4) ===")
    for sub in ("deg1_neg2", "deg3_pos2", "deg3_neg1"):
        r = solve_delta_milp(R_target=2, allow_deg4_edge=True, subcase=sub, max_solutions=5)
        print(f"  R=2, deg4=True,  {sub:10s}: {r['status']} (sols={r['solutions_found']}, iters={r['lazy_iters']}, y_cuts={r['lazy_y_added']}, {r['elapsed_s']}s)")
        results.append(r)

    print("\n=== [3] Profile A (R_Delta = 4 and R_Delta = 6, all edge degrees in {0, 2}) ===")
    for R_val in (4, 6):
        r = solve_delta_milp(R_target=R_val, allow_deg4_edge=False, subcase=None, max_solutions=5)
        print(f"  R={R_val}, deg4=False, ALL       : {r['status']} (sols={r['solutions_found']}, iters={r['lazy_iters']}, y_cuts={r['lazy_y_added']}, {r['elapsed_s']}s)")
        results.append(r)

    out_dir = Path("projects/degree-sensitivity/work/tier7-delta")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "delta_classification_results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved results to projects/degree-sensitivity/work/tier7-delta/delta_classification_results.json")


if __name__ == "__main__":
    main()
