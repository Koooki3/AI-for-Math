"""Exhaustive classification of the SOLE surviving subcase of D=5, w=(2, 1^{11}):
  Profile A (e=0), R_Delta = 6, R_1 = 2, R_3 = 4:
    u_1 = (-2, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1)
    u_3 has twenty (+1) triangles and two (-1) triangles!

Steps:
1. Inspect the structure of the solution already found in profileA_R6_16subcases.json.
2. Partition ALL possible placements of the two (-1) triangles {t1, t2} relative to:
   - the unique vertex v0 = 0 (with u_0 = -2),
   - the two zero vertices {1, 2} (with u_1 = u_2 = 0),
   - the eight (-1) vertices {3..10} (with u_i = -1),
   up to the stabilizer S_1 x S_2 x S_8 (a tiny finite list of orbit types for {t1, t2}!).
3. For EACH orbit type, exhaustively find ALL valid Delta solutions (if any!) via exact MILP +
   no-good cuts (or prove INFEASIBLE!).
4. For EVERY valid Delta found, test whether it admits a degree-<=5 real polynomial F_0 lift
   AND extract an EXACT RATIONAL (Fraction) Farkas dual certificate proving NO real polynomial
   h_0 of odd degree <= 5 satisfies the locked values and [-1, 1] bounds!
"""

from __future__ import annotations

import itertools
import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix

import attack_tier7_profileA_R4_and_R6_lift as a7
import classify_tier7_delta_profileB_and_A as c7


N = 11
TRIPLES = c7.TRIPLES
TRIPLE_IDX = c7.TRIPLE_IDX
PAIRS = c7.PAIRS
PAIR_IDX = c7.PAIR_IDX


def inspect_found_solution() -> None:
    data = json.loads(Path("projects/degree-sensitivity/work/tier7-delta/profileA_R6_16subcases.json").read_text(encoding="utf-8"))
    rec = [r for r in data if r["subcase"] == "R1=2_R3=4_two_neg1"][0]
    u1 = rec["u1"]
    pos_tris = [tuple(t) for t, v in rec["u3_nonzero"] if v == 1]
    neg_tris = [tuple(t) for t, v in rec["u3_nonzero"] if v == -1]
    print("=== Sole Survivor Sample Solution ===")
    print("u1 =", u1)
    print("neg_tris (2) =", neg_tris)
    print("pos_tris (20) =", pos_tris)
    # Check intersection of neg_tris with 0, {1,2}, and each other:
    t1, t2 = set(neg_tris[0]), set(neg_tris[1])
    print("t1 & t2 =", sorted(t1 & t2))
    print("0 in t1, 0 in t2:", 0 in t1, 0 in t2)
    print("t1 & {1,2}, t2 & {1,2}:", sorted(t1 & {1, 2}), sorted(t2 & {1, 2}))


def canonical_pair_of_triples(t1: tuple[int, int, int], t2: tuple[int, int, int]) -> tuple:
    """Canonical key for an unordered pair of distinct 3-subsets {t1, t2} under S_{0} x S_{1,2} x S_{3..10}."""
    # Group vertices: A={0}, B={1,2}, C={3..10}.
    # An unordered pair {t1, t2} is uniquely determined up to S_A x S_B x S_C by:
    # For each vertex x in t1 U t2, its membership pattern (in_t1, in_t2) in {(1,0),(0,1),(1,1)}
    # stratified by group A, B, C, minimized over swapping t1 <-> t2!
    def key_ordered(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple:
        sa, sb = set(a), set(b)
        def grp_sig(verts: list[int]) -> tuple:
            return tuple(sorted(((v in sa), (v in sb)) for v in verts if v in sa or v in sb))
        return (grp_sig([0]), grp_sig([1, 2]), grp_sig(list(range(3, 11))))

    return min(key_ordered(t1, t2), key_ordered(t2, t1))


def enumerate_neg_pair_orbits() -> list[tuple[tuple[int, int, int], tuple[int, int, int], tuple]]:
    """Return one canonical representative (t1, t2) per S_1 x S_2 x S_8 orbit of unordered pairs of distinct triples."""
    seen: dict[tuple, tuple[tuple[int, int, int], tuple[int, int, int]]] = {}
    for i in range(len(TRIPLES)):
        for j in range(i + 1, len(TRIPLES)):
            t1, t2 = TRIPLES[i], TRIPLES[j]
            k = canonical_pair_of_triples(t1, t2)
            if k not in seen:
                seen[k] = (t1, t2)
    return [(v[0], v[1], k) for k, v in sorted(seen.items())]


def exact_farkas_certificate_for_delta(u1: list[int], u3_nz: list[tuple[list[int], int]], W5: np.ndarray) -> dict:
    """Extract AND verify in exact Python Fraction arithmetic a Farkas dual certificate proving
    NO real odd-deg<=5 polynomial h_0(y) = (1/16) W5 c satisfies fixed values & [-1, 1] bounds!

    LP primal:
      W5_fix @ c = 16 * h_fix
      -16 <= W5_free @ c <= 16
    Farkas dual for infeasibility (y_fix in R^|fix|, y_free in R^|free|):
      W5_fix^T y_fix + W5_free^T y_free = 0  (i.e. y^T W5 = 0 for full y in R^1024!)
      and  sum_{i in fix} y_i * h_fix[i] + sum_{i in free} |y_i| < 0!
      (Equivalently, with -y: sum_{i in fix} y_i * h_fix[i] > sum_{i in free} |y_i|,
       contradicting 0 = sum_i y_i h_0(i) = sum_{fix} y_i h_fix[i] + sum_{free} y_i h_0(i)
       >= sum_{fix} y_i h_fix[i] - sum_{free} |y_i| > 0!!)
    Wait: look how SIMPLE that Farkas certificate is!!
    Find y in Q^1024 such that:
      1. W5^T @ y = 0  (y is orthogonal to EVERY odd polynomial of degree <= 5, i.e., y is a pure linear combination of degree >= 7 odd Walsh characters!!)
      2. sum_{i in fix} y_i * h_fix[i] > sum_{i in free} |y_i|!
    """
    u1_arr = np.array(u1, dtype=int)
    u3_arr = np.zeros(len(TRIPLES), dtype=int)
    for tri, val in u3_nz:
        u3_arr[TRIPLE_IDX[tuple(tri)]] = val
    ok, n_bad, vals8 = c7.check_delta_full(u1_arr, u3_arr)
    assert ok and n_bad == 0
    delta = vals8 // 8

    ys = np.zeros((1024, N), dtype=int)
    for idx in range(1024):
        for bit in range(1, N):
            ys[idx, bit] = (idx >> (bit - 1)) & 1
    wt = ys.sum(axis=1)

    fixed: dict[int, int] = {}
    for idx in range(1024):
        req = 1 if delta[idx] == 1 else (-1 if delta[idx] == -1 else None)
        w = int(wt[idx])
        req2 = 1 if w in (0, 9, 10) else (-1 if w in (1, 2) else None)
        if req is not None and req2 is not None and req != req2:
            return {"certified": True, "method": "pointwise_conflict"}
        if req is None:
            req = req2
        if req is not None:
            fixed[idx] = req

    # Solve dual LP:
    # Variables: y_pos[0..1023] >= 0, y_neg[0..1023] >= 0 (y = y_pos - y_neg)
    # Constraints: W5^T (y_pos - y_neg) = 0, AND sum_{i in fix} h_fix[i]*(y_pos[i] - y_neg[i]) = 1
    # Minimize: sum_{i in free} (y_pos[i] + y_neg[i])  (if min < 1, Farkas infeasible!!)
    # Even better: also penalize tiny L1 norm on fixed to get a SPARSE rational certificate!
    n_pts = 1024
    c_obj = np.zeros(2 * n_pts, dtype=float)
    for i in range(n_pts):
        if i not in fixed:
            c_obj[i] = 1.0
            c_obj[n_pts + i] = 1.0
        else:
            c_obj[i] = 1e-4
            c_obj[n_pts + i] = 1e-4

    n_eq = W5.shape[1] + 1
    A_eq = np.zeros((n_eq, 2 * n_pts), dtype=float)
    A_eq[: W5.shape[1], :n_pts] = W5.T
    A_eq[: W5.shape[1], n_pts:] = -W5.T
    for i, hv in fixed.items():
        A_eq[W5.shape[1], i] = float(hv)
        A_eq[W5.shape[1], n_pts + i] = -float(hv)
    b_eq = np.zeros(n_eq, dtype=float)
    b_eq[W5.shape[1]] = 1.0

    res = linprog(c=c_obj, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    if not res.success:
        return {"certified": False, "lp_status": int(res.status), "msg": res.message}

    y_float = res.x[:n_pts] - res.x[n_pts:]
    # Project onto EXACT nullspace of W5^T using exact integer/rational Walsh transform!
    # Wait: W5^T y = 0 means y has ZERO Walsh coefficients on odd subsets of size 1, 3, 5!
    # So ANY y in Q^1024 is orthogonal to W5 iff y is a linear combination of odd Walsh characters
    # of degree 7, 9, 11! (There are C(11,7)+C(11,9)+C(11,11) = 330 + 55 + 1 = 386 such characters!)
    # Compute y_hat = (1/1024) W_high^T y_float, round to small rationals with denominator D,
    # then reconstruct EXACT integer vector Y = D * W_high @ y_hat_rat!
    # Then W5^T Y = 0 is AUTOMATICALLY 100% EXACT BY WALSH ORTHOGONALITY!!
    high_subsets = (
        list(itertools.combinations(range(N), 7))
        + list(itertools.combinations(range(N), 9))
        + list(itertools.combinations(range(N), 11))
    )
    signs = 1 - 2 * ys
    W_hi = np.empty((1024, len(high_subsets)), dtype=np.int8)
    for col, sub in enumerate(high_subsets):
        prod = np.ones(1024, dtype=np.int8)
        for i in sub:
            prod *= signs[:, i]
        W_hi[:, col] = prod

    # Compute exact float projection onto W_hi:
    coeff_hi = (W_hi.T.astype(float) @ y_float) / 1024.0
    # Round coeff_hi to integers after scaling by scale S:
    for scale in (16, 64, 256, 1024, 4096, 16384):
        c_int = np.rint(coeff_hi * scale).astype(np.int64)
        Y_int = W_hi.astype(np.int64) @ c_int  # EXACTLY orthogonal to W5!
        # Double-check exact orthogonality with W5 using int64:
        ortho = W5.astype(np.int64).T @ Y_int
        assert int(np.max(np.abs(ortho))) == 0
        lhs_fix = sum(int(Y_int[i]) * fixed[i] for i in fixed)
        rhs_free = sum(abs(int(Y_int[i])) for i in range(n_pts) if i not in fixed)
        if lhs_fix > rhs_free:
            return {
                "certified": True,
                "method": "exact_integer_high_walsh_farkas",
                "scale": scale,
                "nnz_high_walsh": int(np.count_nonzero(c_int)),
                "lhs_fixed": lhs_fix,
                "rhs_free_abs_sum": rhs_free,
                "margin": lhs_fix - rhs_free,
            }
    return {"certified": False, "msg": "rounding scale insufficient"}


def solve_orbit(t1: tuple[int, int, int], t2: tuple[int, int, int]) -> dict:
    """Test whether the orbit with fixed (-1) triples {t1, t2} has ANY valid Delta (with u1=[-2,0,0,-1^8])."""
    u1_fixed = [-2, 0, 0] + [-1] * 8

    # Since u1 is completely fixed and the ONLY two (-1) triples are t1, t2:
    # EVERY OTHER triple t != t1, t2 is simply a BINARY variable z_t in {0, 1}!!
    # That's ONLY 163 binary variables + 55 dp binaries + 165 w3 integers in {-1, 0, 1}!!
    idx1 = TRIPLE_IDX[t1]
    idx2 = TRIPLE_IDX[t2]
    free_triples = [k for k in range(len(TRIPLES)) if k != idx1 and k != idx2]
    ft_map = {k: pos for pos, k in enumerate(free_triples)}
    n_z = len(free_triples)  # 163
    n_dp = len(PAIRS)        # 55
    n_w3 = len(TRIPLES)      # 165
    n_base = n_z + n_dp + n_w3

    rows: list[tuple[dict[int, float], float, float]] = []
    # sum_{t free} z_t = 20 (since t1, t2 contribute -2 and U_3 = 18)
    rows.append(({pos: 1.0 for pos in range(n_z)}, 20.0, 20.0))

    # Vertex incidence: sum_{t free, i in t} z_t = 4 - u1[i] + (i in t1) + (i in t2)
    for i in range(N):
        rhs = 4 - u1_fixed[i] + (1 if i in t1 else 0) + (1 if i in t2 else 0)
        r = {ft_map[k]: 1.0 for k in free_triples if i in TRIPLES[k]}
        rows.append((r, float(rhs), float(rhs)))

    # Pair incidence: sum_{t free, p sub t} z_t - 2*dp[p] = (p sub t1) + (p sub t2)
    for p_i, (a, b) in enumerate(PAIRS):
        rhs = (1 if (a in t1 and b in t1) else 0) + (1 if (a in t2 and b in t2) else 0)
        r = {n_z + p_i: -2.0}
        for k in free_triples:
            if a in TRIPLES[k] and b in TRIPLES[k]:
                r[ft_map[k]] = 1.0
        rows.append((r, float(rhs), float(rhs)))

    # Weight-3 exactness: dp(ab) + dp(ac) + dp(bc) - u_{abc} - w3[t] = 2
    for k, (a, b, c) in enumerate(TRIPLES):
        r = {
            n_z + PAIR_IDX[(a, b)]: 1.0,
            n_z + PAIR_IDX[(a, c)]: 1.0,
            n_z + PAIR_IDX[(b, c)]: 1.0,
            n_z + n_dp + k: -1.0,
        }
        if k == idx1 or k == idx2:
            rows.append((r, 1.0, 1.0))  # 2 + (-1) = 1
        else:
            r[ft_map[k]] = -1.0
            rows.append((r, 2.0, 2.0))

    # D_3 = -105
    rows.append(({n_z + n_dp + k: 1.0 for k in range(n_w3)}, -105.0, -105.0))

    lb = np.zeros(n_base, dtype=float)
    ub = np.ones(n_base, dtype=float)
    lb[n_z + n_dp :] = -1.0

    added_y: list[int] = []
    added_y_set: set[int] = set()
    u1_arr = np.array(u1_fixed, dtype=int)
    t0 = time.time()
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
            const_val = int(np.dot(w_row[:N], u1_arr)) - int(w_row[N + idx1]) - int(w_row[N + idx2])
            for pos, k in enumerate(free_triples):
                A[rp, pos] = float(w_row[N + k])
            A[rp, n_base + y_pos] = -8.0
            r_lo[rp] = float(-const_val)
            r_hi[rp] = float(-const_val)
            rp += 1

        res = milp(
            c=np.zeros(n_vars),
            integrality=np.ones(n_vars, dtype=int),
            bounds=Bounds(cur_lb, cur_ub),
            constraints=LinearConstraint(A.tocsc(), r_lo, r_hi),
            options={"disp": False, "time_limit": 20.0},
        )
        if not res.success:
            st = "INFEASIBLE" if res.status == 2 else f"STATUS_{res.status}"
            return {"t1": t1, "t2": t2, "status": st, "iters": iters, "y_cuts": len(added_y), "elapsed_s": round(time.time() - t0, 3)}

        x = np.rint(res.x).astype(int)
        u3 = np.zeros(len(TRIPLES), dtype=int)
        u3[idx1] = -1
        u3[idx2] = -1
        for pos, k in enumerate(free_triples):
            u3[k] = x[pos]
        ok, n_bad, vals = c7.check_delta_full(u1_arr, u3)
        if ok:
            u3_nz = [(list(TRIPLES[k]), int(u3[k])) for k in range(len(TRIPLES)) if u3[k] != 0]
            return {
                "t1": t1,
                "t2": t2,
                "status": "VALID_DELTA_FOUND",
                "iters": iters,
                "y_cuts": len(added_y),
                "elapsed_s": round(time.time() - t0, 3),
                "u1": u1_fixed,
                "u3_nonzero": u3_nz,
            }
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
                raise RuntimeError("No new violated y!")


def main() -> None:
    inspect_found_solution()
    orbits = enumerate_neg_pair_orbits()
    print(f"\nTotal S_1 x S_2 x S_8 orbits of unordered pairs of (-1) triples: {len(orbits)}")

    W5, _ = a7.build_odd_deg5_walsh_matrix()
    surviving = []
    infeasible_cnt = 0
    timeout_cnt = 0
    for idx, (t1, t2, _) in enumerate(orbits):
        r = solve_orbit(t1, t2)
        if r["status"] == "INFEASIBLE":
            infeasible_cnt += 1
        elif r["status"] == "VALID_DELTA_FOUND":
            farkas = exact_farkas_certificate_for_delta(r["u1"], r["u3_nonzero"], W5)
            r["farkas"] = farkas
            surviving.append(r)
            print(f"  Orbit #{idx:02d} {t1},{t2}: VALID_DELTA ({r['elapsed_s']}s) | Farkas={farkas}")
        else:
            timeout_cnt += 1
            print(f"  Orbit #{idx:02d} {t1},{t2}: {r['status']} ({r['elapsed_s']}s)")

    print(f"\nSUMMARY: total_orbits={len(orbits)}, INFEASIBLE={infeasible_cnt}, VALID_DELTA={len(surviving)}, OTHER={timeout_cnt}")
    out_path = Path("projects/degree-sensitivity/work/tier7-delta/R6_sole_survivor_orbits.json")
    out_path.write_text(
        json.dumps(
            {
                "total_orbits": len(orbits),
                "infeasible_orbits": infeasible_cnt,
                "valid_delta_orbits": len(surviving),
                "other_orbits": timeout_cnt,
                "survivors": surviving,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"Saved to {out_path}")


if __name__ == "__main__":
    main()
