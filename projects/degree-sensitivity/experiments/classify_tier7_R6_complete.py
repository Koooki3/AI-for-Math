"""Tier-7 Exhaustive Classification of ALL 16 Subcases of R_Delta = 6 (Profile A, e = 0, all edge degrees in {0, 2})
and Exact Rational Farkas / Lift Testing for Every Valid Delta Isomorphism Class!

Exhaustive partition of R_Delta = R_1 + R_3 = 6 with sum u_i = -10, sum u_t = 18:
  (6, 0): 3 subcases: (-3,-1^7,0^3), (-2^3,-1^4,0^4), (-2^2,+1,-1^7,0)   [all u_t in {0,1}]
  (4, 2): 4 subcases: {(+1,-2,-1^9), (-2^2,0^3,-1^6)} x {one +2, one -1}
  (2, 4): 3 subcases: (-2,0^2,-1^8) x {two +2, one +2 & one -1, two -1}
  (0, 6): 6 subcases: (0,-1^10) x {one -2, one +3, three +2, two +2 & one -1, one +2 & two -1, three -1}
Total: 16 exhaustive subcases!
"""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

import attack_tier7_profileA_R4_and_R6_lift as a7
import classify_tier7_delta_profileB_and_A as c7


N = 11
TRIPLES = c7.TRIPLES
PAIRS = c7.PAIRS
PAIR_IDX = c7.PAIR_IDX


def canonical_signature_delta(u1: np.ndarray, u3: np.ndarray) -> tuple:
    """Fast isomorphism invariant of (u1, u3) on 11 vertices (sorted vertex/edge/triangle degree profiles)."""
    # Compute pair degrees and triangle count per vertex for each value of u3
    v_sigs = []
    for i in range(N):
        pos_deg = int(sum(1 for k, t in enumerate(TRIPLES) if i in t and u3[k] > 0))
        neg_deg = int(sum(1 for k, t in enumerate(TRIPLES) if i in t and u3[k] < 0))
        big_deg = int(sum(1 for k, t in enumerate(TRIPLES) if i in t and abs(u3[k]) >= 2))
        e_deg2 = int(sum(1 for a, b in PAIRS if (a == i or b == i) and
                         sum(int(u3[c7.TRIPLE_IDX[tuple(sorted((a, b, c)))]]) for c in range(N) if c != a and c != b) == 2))
        v_sigs.append((int(u1[i]), pos_deg, neg_deg, big_deg, e_deg2))
    # Also layer histogram of Delta on all 1024 points
    _, _, vals8 = c7.check_delta_full(u1, u3)
    delta = vals8 // 8
    hist = (int(np.sum(delta == -1)), int(np.sum(delta == 0)), int(np.sum(delta == 1)))
    u3_hist = tuple(sorted((int(v), int(np.sum(u3 == v))) for v in set(u3.tolist()) if v != 0))
    return (tuple(sorted(v_sigs)), u3_hist, hist)


def run_all_16_R6_subcases() -> list[dict]:
    u1_vals = [-3, -2, -1, 0, 1]
    u3_vals = [-2, -1, 0, 1, 2, 3]
    n_u1v = len(u1_vals)
    n_u3v = len(u3_vals)
    n_x1 = N * n_u1v
    n_x3 = len(TRIPLES) * n_u3v
    n_dp = len(PAIRS)
    n_d3 = len(TRIPLES)
    n_base = n_x1 + n_x3 + n_dp + n_d3

    def idx_x1(i: int, vi: int) -> int:
        return i * n_u1v + vi

    def idx_x3(t: int, vi: int) -> int:
        return n_x1 + t * n_u3v + vi

    def idx_dp(p: int) -> int:
        return n_x1 + n_x3 + p

    def idx_w3(t: int) -> int:
        return n_x1 + n_x3 + n_dp + t

    base_rows: list[tuple[dict[int, float], float, float]] = []
    for i in range(N):
        base_rows.append(({idx_x1(i, vi): 1.0 for vi in range(n_u1v)}, 1.0, 1.0))
    for t in range(len(TRIPLES)):
        base_rows.append(({idx_x3(t, vi): 1.0 for vi in range(n_u3v)}, 1.0, 1.0))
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

    def fix_u1(vec: list[int]) -> list[tuple[dict[int, float], float, float]]:
        return [({idx_x1(i, u1_vals.index(v)): 1.0}, 1.0, 1.0) for i, v in enumerate(vec)]

    def fix_u3_counts(cnts: dict[int, int]) -> list[tuple[dict[int, float], float, float]]:
        out_r = []
        for v in (-2, -1, 2, 3):
            vi = u3_vals.index(v)
            c = cnts.get(v, 0)
            out_r.append(({idx_x3(t, vi): 1.0 for t in range(len(TRIPLES))}, float(c), float(c)))
        return out_r

    subcases = [
        # (6, 0)
        ("R1=6_R3=0_neg3", fix_u1([-3, 0, 0, 0] + [-1] * 7) + fix_u3_counts({})),
        ("R1=6_R3=0_three_neg2", fix_u1([-2, -2, -2, 0, 0, 0, 0] + [-1] * 4) + fix_u3_counts({})),
        ("R1=6_R3=0_two_neg2_pos1", fix_u1([-2, -2, 1, 0] + [-1] * 7) + fix_u3_counts({})),
        # (4, 2)
        ("R1=4_R3=2_pos1neg2_u3pos2", fix_u1([1, -2] + [-1] * 9) + fix_u3_counts({2: 1})),
        ("R1=4_R3=2_pos1neg2_u3neg1", fix_u1([1, -2] + [-1] * 9) + fix_u3_counts({-1: 1})),
        ("R1=4_R3=2_twoneg2_u3pos2", fix_u1([-2, -2, 0, 0, 0] + [-1] * 6) + fix_u3_counts({2: 1})),
        ("R1=4_R3=2_twoneg2_u3neg1", fix_u1([-2, -2, 0, 0, 0] + [-1] * 6) + fix_u3_counts({-1: 1})),
        # (2, 4)
        ("R1=2_R3=4_two_pos2", fix_u1([-2, 0, 0] + [-1] * 8) + fix_u3_counts({2: 2})),
        ("R1=2_R3=4_pos2_neg1", fix_u1([-2, 0, 0] + [-1] * 8) + fix_u3_counts({2: 1, -1: 1})),
        ("R1=2_R3=4_two_neg1", fix_u1([-2, 0, 0] + [-1] * 8) + fix_u3_counts({-1: 2})),
        # (0, 6)
        ("R1=0_R3=6_one_neg2", fix_u1([0] + [-1] * 10) + fix_u3_counts({-2: 1})),
        ("R1=0_R3=6_one_pos3", fix_u1([0] + [-1] * 10) + fix_u3_counts({3: 1})),
        ("R1=0_R3=6_three_pos2", fix_u1([0] + [-1] * 10) + fix_u3_counts({2: 3})),
        ("R1=0_R3=6_twopos2_neg1", fix_u1([0] + [-1] * 10) + fix_u3_counts({2: 2, -1: 1})),
        ("R1=0_R3=6_pos2_twoneg1", fix_u1([0] + [-1] * 10) + fix_u3_counts({2: 1, -1: 2})),
        ("R1=0_R3=6_three_neg1", fix_u1([0] + [-1] * 10) + fix_u3_counts({-1: 3})),
    ]

    W5, subsets5 = a7.build_odd_deg5_walsh_matrix()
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
                options={"disp": False, "time_limit": 45.0},
            )
            if not res.success:
                st = "INFEASIBLE" if res.status == 2 else f"STATUS_{res.status}"
                rec = {"subcase": name, "status": st, "iters": iters, "y_cuts": len(added_y), "elapsed_s": round(time.time() - t0, 3)}
                print(f"  R=6 {name:28s}: {st} (iters={iters}, y_cuts={len(added_y)}, {rec['elapsed_s']}s)")
                results.append(rec)
                break
            x = np.rint(res.x).astype(int)
            u1 = np.array([sum(v * x[idx_x1(i, vi)] for vi, v in enumerate(u1_vals)) for i in range(N)], dtype=int)
            u3 = np.array([sum(v * x[idx_x3(t, vi)] for vi, v in enumerate(u3_vals)) for t in range(len(TRIPLES))], dtype=int)
            ok, n_bad, vals = c7.check_delta_full(u1, u3)
            if ok:
                u3_nz = [(list(TRIPLES[k]), int(u3[k])) for k in range(len(TRIPLES)) if u3[k] != 0]
                lift = a7.test_delta_lift_to_F0(u1.tolist(), u3_nz, W5, subsets5)
                sig = canonical_signature_delta(u1, u3)
                rec = {
                    "subcase": name,
                    "status": "VALID_DELTA_FOUND",
                    "iters": iters,
                    "y_cuts": len(added_y),
                    "elapsed_s": round(time.time() - t0, 3),
                    "u1": u1.tolist(),
                    "u3_nonzero": u3_nz,
                    "sig_str": str(sig),
                    "lift_test": lift,
                }
                print(
                    f"  R=6 {name:28s}: VALID_DELTA_FOUND! ({rec['elapsed_s']}s) "
                    f"| lift LP={lift.get('lp_feasible')} MILP={lift.get('milp_feasible')}"
                )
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
    print("=== Exhaustive 16-Subcase Classification of R_Delta = 6 (Profile A) ===")
    res = run_all_16_R6_subcases()
    out_path = Path("projects/degree-sensitivity/work/tier7-delta/profileA_R6_16subcases.json")
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
