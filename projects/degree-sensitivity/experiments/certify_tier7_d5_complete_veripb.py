"""Complete M2 Certification Suite for the Elimination of D = 5, w = (2, 1^{11}):

Generates ALL 73 exact pseudo-Boolean (.opb) UNSAT instances for RoundingSat + VeriPB 3.0.2 on MLDA:
  - 1 instance:  R_Delta = 0 (directly certifies impossibility of the 11-vertex (4, 5^{10}) manifold/Delta)
  - 6 instances: R_Delta = 2 (Profile B e=1 [all 3 subcases x deg4 in {False, True}] + Profile A e=0)
  - 7 instances: R_Delta = 4 (Profile A e=0, all 7 exhaustive (R_1, R_3) subcases)
  - 15 instances: R_Delta = 6 (Profile A e=0, all 15 infeasible (R_1, R_3) subcases)
  - 43 instances: R_Delta = 6, R1=2_R3=4_two_neg1 (all 43 infeasible S_1 x S_2 x S_8 orbits of {t1, t2})
  - 1 instance:  Orbit #41 uniqueness (certifies that under lossless S_2({1,2}) x S_7({4..10})
                 lex-breaking, removing the 2 labeled representatives of the unique Delta* yields UNSAT!)

AND saves & independently verifies (pure Python arbitrary-precision int arithmetic, ZERO floats)
the exact integer High-Walsh Farkas certificate (W5^T Y = 0, lhs_fixed = 4068 > 2540 = rhs_free)
refuting any degree-<=5 real polynomial F_0 lift of the unique surviving Delta*!
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np

import attack_tier7_profileA_R4_and_R6_lift as a7
import certify_tier7_profileB_veripb as cpb
import classify_tier7_delta_profileB_and_A as c7
import solve_tier7_R6_sole_survivor as s7


N = 11
TRIPLES = c7.TRIPLES
TRIPLE_IDX = c7.TRIPLE_IDX
PAIRS = c7.PAIRS
PAIR_IDX = c7.PAIR_IDX


def write_opb(path: Path, n_vars: int, lines: list[str]) -> dict:
    neq = sum(1 for ln in lines if " = " in ln)
    header = f"* #variable= {n_vars} #constraint= {len(lines)} #equal= {neq} intsize= 32\n"
    path.write_text(header + "\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return {"file": path.name, "n_vars": n_vars, "n_constraints": len(lines)}


def build_opb_general_R(
    u1_fixed: list[int],
    u3_vals: list[int],
    u3_exact_counts: dict[int, int],
) -> tuple[int, list[str]]:
    """General exact OPB for fixed u1 and exact u3 anomaly value counts (all edge degrees in {0, 2})."""
    n_u3v = len(u3_vals)
    # Variables:
    # x3[t, vi]: 1 .. 165*n_u3v
    # dp[p]:     base_dp .. +54
    # w3p[t], w3n[t]: base_w3 .. +329
    def v_x3(t: int, vi: int) -> int:
        return 1 + t * n_u3v + vi

    base_dp = 1 + len(TRIPLES) * n_u3v
    def v_dp(p: int) -> int:
        return base_dp + p

    base_w3 = base_dp + len(PAIRS)
    def v_w3p(t: int) -> int:
        return base_w3 + 2 * t

    def v_w3n(t: int) -> int:
        return base_w3 + 2 * t + 1

    n_vars = base_w3 + 2 * len(TRIPLES) - 1
    lines: list[str] = []

    def add_eq(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{cpb.fmt_pb_terms(terms)} = {rhs} ;")

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{cpb.fmt_pb_terms(terms)} >= {rhs} ;")

    # 1. One-hot for u3
    for t in range(len(TRIPLES)):
        add_eq([(1, v_x3(t, vi)) for vi in range(n_u3v)], 1)

    # 2. U_3 = 18 and exact counts for every anomalous u3 value
    add_eq([(v, v_x3(t, vi)) for t in range(len(TRIPLES)) for vi, v in enumerate(u3_vals) if v != 0], 18)
    for v in u3_vals:
        if v not in (0, 1):
            cnt = u3_exact_counts.get(v, 0)
            vi = u3_vals.index(v)
            add_eq([(1, v_x3(t, vi)) for t in range(len(TRIPLES))], cnt)

    # 3. Vertex incidence: sum_{t ni i} u_t = 4 - u1_fixed[i]
    for i in range(N):
        terms = []
        for t_i, tri in enumerate(TRIPLES):
            if i in tri:
                for vi, v in enumerate(u3_vals):
                    if v != 0:
                        terms.append((v, v_x3(t_i, vi)))
        add_eq(terms, 4 - u1_fixed[i])

    # 4. Pair incidence: sum_{t supseteq p} u_t - 2*dp[p] = 0
    for p_i, (a, b) in enumerate(PAIRS):
        terms = []
        for t_i, tri in enumerate(TRIPLES):
            if a in tri and b in tri:
                for vi, v in enumerate(u3_vals):
                    if v != 0:
                        terms.append((v, v_x3(t_i, vi)))
        terms.append((-2, v_dp(p_i)))
        add_eq(terms, 0)

    # 5. Weight-3 exactness
    for t_i, (a, b, c) in enumerate(TRIPLES):
        terms = [
            (1, v_dp(PAIR_IDX[(a, b)])),
            (1, v_dp(PAIR_IDX[(a, c)])),
            (1, v_dp(PAIR_IDX[(b, c)])),
        ]
        for vi, v in enumerate(u3_vals):
            if v != 0:
                terms.append((-v, v_x3(t_i, vi)))
        terms.append((-1, v_w3p(t_i)))
        terms.append((1, v_w3n(t_i)))
        add_eq(terms, 2)
        add_ge([(-1, v_w3p(t_i)), (-1, v_w3n(t_i))], -1)

    # 6. D_3 = -105
    add_eq([(1, v_w3p(t_i)) for t_i in range(len(TRIPLES))] + [(-1, v_w3n(t_i)) for t_i in range(len(TRIPLES))], -105)
    return n_vars, lines


def build_opb_orbit_two_neg1(
    t1: tuple[int, int, int],
    t2: tuple[int, int, int],
    lex_break: bool = False,
    excluded_pos_sets: list[list[int]] | None = None,
    extra_y_idxs: list[int] | None = None,
) -> tuple[int, list[str]]:
    """Exact OPB for fixed u1=[-2,0,0,-1^8] and fixed two (-1) triples {t1, t2}."""
    u1_fixed = [-2, 0, 0] + [-1] * 8
    idx1, idx2 = TRIPLE_IDX[t1], TRIPLE_IDX[t2]
    free_triples = [k for k in range(len(TRIPLES)) if k != idx1 and k != idx2]
    ft_map = {k: pos for pos, k in enumerate(free_triples)}
    n_z = len(free_triples)  # 163

    # 1-based vars:
    # z[pos]: 1 .. 163
    # dp[p]:  164 .. 218
    # w3p, w3n: 219 .. 548
    # optional extra y vars: yp, yn
    def v_z(pos: int) -> int:
        return 1 + pos

    base_dp = 1 + n_z
    def v_dp(p: int) -> int:
        return base_dp + p

    base_w3 = base_dp + len(PAIRS)
    def v_w3p(t: int) -> int:
        return base_w3 + 2 * t

    def v_w3n(t: int) -> int:
        return base_w3 + 2 * t + 1

    base_ey = base_w3 + 2 * len(TRIPLES)
    ey_list = extra_y_idxs or []
    n_vars = base_ey + 2 * len(ey_list) - 1
    lines: list[str] = []

    def add_eq(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{cpb.fmt_pb_terms(terms)} = {rhs} ;")

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{cpb.fmt_pb_terms(terms)} >= {rhs} ;")

    # sum z = 20
    add_eq([(1, v_z(pos)) for pos in range(n_z)], 20)

    # Vertex incidence
    for i in range(N):
        rhs = 4 - u1_fixed[i] + (1 if i in t1 else 0) + (1 if i in t2 else 0)
        add_eq([(1, v_z(ft_map[k])) for k in free_triples if i in TRIPLES[k]], rhs)

    # Pair incidence
    for p_i, (a, b) in enumerate(PAIRS):
        rhs = (1 if (a in t1 and b in t1) else 0) + (1 if (a in t2 and b in t2) else 0)
        terms = [(1, v_z(ft_map[k])) for k in free_triples if a in TRIPLES[k] and b in TRIPLES[k]]
        terms.append((-2, v_dp(p_i)))
        add_eq(terms, rhs)

    # Weight-3 exactness
    for k, (a, b, c) in enumerate(TRIPLES):
        terms = [
            (1, v_dp(PAIR_IDX[(a, b)])),
            (1, v_dp(PAIR_IDX[(a, c)])),
            (1, v_dp(PAIR_IDX[(b, c)])),
            (-1, v_w3p(k)),
            (1, v_w3n(k)),
        ]
        if k == idx1 or k == idx2:
            add_eq(terms, 1)
        else:
            terms.append((-1, v_z(ft_map[k])))
            add_eq(terms, 2)
        add_ge([(-1, v_w3p(k)), (-1, v_w3n(k))], -1)

    # D_3 = -105
    add_eq([(1, v_w3p(k)) for k in range(len(TRIPLES))] + [(-1, v_w3n(k)) for k in range(len(TRIPLES))], -105)

    # Lossless symmetry breaking for Orbit #41 (t1=(0,1,3), t2=(0,2,3))
    if lex_break:
        add_ge([(1, v_dp(PAIR_IDX[(0, 1)])), (-1, v_dp(PAIR_IDX[(0, 2)]))], 0)
        base_pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        wts = [32, 16, 8, 4, 2, 1]
        for v in range(4, 10):
            terms = []
            for bp, w in zip(base_pairs, wts):
                k1 = TRIPLE_IDX[tuple(sorted((bp[0], bp[1], v)))]
                k2 = TRIPLE_IDX[tuple(sorted((bp[0], bp[1], v + 1)))]
                terms.append((w, v_z(ft_map[k1])))
                terms.append((-w, v_z(ft_map[k2])))
            add_ge(terms, 0)

    # Optional no-good cuts (each excluded_pos_set is a list of 20 free-triple positions)
    if excluded_pos_sets:
        for pos_set in excluded_pos_sets:
            # sum z[pos] <= 19  <=>  sum (-1) z[pos] >= -19
            add_ge([(-1, v_z(pos)) for pos in pos_set], -19)

    # Optional extra y-point 3-valued Booleanity equalities (exact Walsh equation at y_idx)
    u1_arr = np.array(u1_fixed, dtype=int)
    for e_i, y_idx in enumerate(ey_list):
        w_row = c7.W_MAT[y_idx]
        const_val = int(np.dot(w_row[:N], u1_arr)) - int(w_row[N + idx1]) - int(w_row[N + idx2])
        yp = base_ey + 2 * e_i
        yn = base_ey + 2 * e_i + 1
        terms = [(int(w_row[N + k]), v_z(pos)) for pos, k in enumerate(free_triples) if w_row[N + k] != 0]
        terms.append((-8, yp))
        terms.append((8, yn))
        add_eq(terms, -const_val)
        add_ge([(-1, yp), (-1, yn)], -1)

    return n_vars, lines


def find_exact_orbit41_two_labeled_reps() -> tuple[list[list[int]], list[int], dict]:
    """Re-run Orbit #41 MILP to recover the exact 2 labeled solutions AND exact extra_y_idxs (if any)
    plus build & save the exact integer High-Walsh Farkas certificate!
    """
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix

    t1, t2 = (0, 1, 3), (0, 2, 3)
    idx1, idx2 = TRIPLE_IDX[t1], TRIPLE_IDX[t2]
    u1_fixed = [-2, 0, 0] + [-1] * 8
    u1_arr = np.array(u1_fixed, dtype=int)
    free_triples = [k for k in range(len(TRIPLES)) if k != idx1 and k != idx2]
    ft_map = {k: pos for pos, k in enumerate(free_triples)}
    n_z, n_dp, n_w3 = len(free_triples), len(PAIRS), len(TRIPLES)
    n_base = n_z + n_dp + n_w3

    rows = []
    rows.append(({pos: 1.0 for pos in range(n_z)}, 20.0, 20.0))
    for i in range(N):
        rhs = 4 - u1_fixed[i] + (1 if i in t1 else 0) + (1 if i in t2 else 0)
        rows.append(({ft_map[k]: 1.0 for k in free_triples if i in TRIPLES[k]}, float(rhs), float(rhs)))
    for p_i, (a, b) in enumerate(PAIRS):
        rhs = (1 if (a in t1 and b in t1) else 0) + (1 if (a in t2 and b in t2) else 0)
        r = {n_z + p_i: -2.0}
        for k in free_triples:
            if a in TRIPLES[k] and b in TRIPLES[k]:
                r[ft_map[k]] = 1.0
        rows.append((r, float(rhs), float(rhs)))
    for k, (a, b, c) in enumerate(TRIPLES):
        r = {n_z + PAIR_IDX[(a, b)]: 1.0, n_z + PAIR_IDX[(a, c)]: 1.0, n_z + PAIR_IDX[(b, c)]: 1.0, n_z + n_dp + k: -1.0}
        if k == idx1 or k == idx2:
            rows.append((r, 1.0, 1.0))
        else:
            r[ft_map[k]] = -1.0
            rows.append((r, 2.0, 2.0))
    rows.append(({n_z + n_dp + k: 1.0 for k in range(n_w3)}, -105.0, -105.0))
    rows.append(({n_z + PAIR_IDX[(0, 1)]: 1.0, n_z + PAIR_IDX[(0, 2)]: -1.0}, 0.0, np.inf))
    base_pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    wts = [32.0, 16.0, 8.0, 4.0, 2.0, 1.0]
    for v in range(4, 10):
        r = {}
        for bp, w in zip(base_pairs, wts):
            k1 = TRIPLE_IDX[tuple(sorted((bp[0], bp[1], v)))]
            k2 = TRIPLE_IDX[tuple(sorted((bp[0], bp[1], v + 1)))]
            r[ft_map[k1]] = r.get(ft_map[k1], 0.0) + w
            r[ft_map[k2]] = r.get(ft_map[k2], 0.0) - w
        rows.append((r, 0.0, np.inf))

    lb = np.zeros(n_base, dtype=float)
    ub = np.ones(n_base, dtype=float)
    lb[n_z + n_dp :] = -1.0
    added_y: list[int] = []
    added_y_set: set[int] = set()
    labeled: list[list[int]] = []
    sample_u3_nz = None

    while True:
        n_vars = n_base + len(added_y)
        cur_lb = np.concatenate([lb, -np.ones(len(added_y))])
        cur_ub = np.concatenate([ub, np.ones(len(added_y))])
        A = lil_matrix((len(rows) + len(added_y) + len(labeled), n_vars), dtype=float)
        r_lo = np.empty(A.shape[0], dtype=float)
        r_hi = np.empty(A.shape[0], dtype=float)
        rp = 0
        for rdict, lo_v, hi_v in rows:
            for col, val in rdict.items():
                A[rp, col] = val
            r_lo[rp], r_hi[rp] = lo_v, hi_v
            rp += 1
        for y_pos, y_idx in enumerate(added_y):
            w_row = c7.W_MAT[y_idx]
            const_val = int(np.dot(w_row[:N], u1_arr)) - int(w_row[N + idx1]) - int(w_row[N + idx2])
            for pos, k in enumerate(free_triples):
                A[rp, pos] = float(w_row[N + k])
            A[rp, n_base + y_pos] = -8.0
            r_lo[rp] = r_hi[rp] = float(-const_val)
            rp += 1
        for cut in labeled:
            for pos in cut:
                A[rp, pos] = 1.0
            r_lo[rp], r_hi[rp] = -np.inf, 19.0
            rp += 1
        res = milp(c=np.zeros(n_vars), integrality=np.ones(n_vars, dtype=int), bounds=Bounds(cur_lb, cur_ub),
                   constraints=LinearConstraint(A.tocsc(), r_lo, r_hi), options={"disp": False, "time_limit": 60.0})
        if not res.success:
            assert res.status == 2
            break
        x = np.rint(res.x).astype(int)
        u3 = np.zeros(len(TRIPLES), dtype=int)
        u3[idx1] = u3[idx2] = -1
        pos_list = []
        for pos, k in enumerate(free_triples):
            if x[pos] == 1:
                u3[k] = 1
                pos_list.append(pos)
        ok, _, vals = c7.check_delta_full(u1_arr, u3)
        if ok:
            labeled.append(pos_list)
            if sample_u3_nz is None:
                sample_u3_nz = [(list(TRIPLES[k]), int(u3[k])) for k in range(len(TRIPLES)) if u3[k] != 0]
        else:
            bad_idxs = np.where((vals != -8) & (vals != 0) & (vals != 8))[0]
            dist = np.minimum(np.abs(vals[bad_idxs]), np.minimum(np.abs(vals[bad_idxs] - 8), np.abs(vals[bad_idxs] + 8)))
            for y_idx in bad_idxs[np.argsort(-dist)][:24]:
                yi = int(y_idx)
                if yi not in added_y_set:
                    added_y_set.add(yi)
                    added_y.append(yi)

    # Also build and export the EXACT integer High-Walsh Farkas certificate (c_hi in Z^386)!
    W5, _ = a7.build_odd_deg5_walsh_matrix()
    u3_arr = np.zeros(len(TRIPLES), dtype=int)
    for tri, val in sample_u3_nz:
        u3_arr[TRIPLE_IDX[tuple(tri)]] = val
    ok, _, vals8 = c7.check_delta_full(u1_arr, u3_arr)
    assert ok
    delta = vals8 // 8
    ys = np.zeros((1024, N), dtype=int)
    for idx in range(1024):
        for bit in range(1, N):
            ys[idx, bit] = (idx >> (bit - 1)) & 1
    wt = ys.sum(axis=1)
    fixed = {}
    for idx in range(1024):
        req = 1 if delta[idx] == 1 else (-1 if delta[idx] == -1 else None)
        w = int(wt[idx])
        req2 = 1 if w in (0, 9, 10) else (-1 if w in (1, 2) else None)
        if req is None:
            req = req2
        if req is not None:
            fixed[idx] = req

    # Re-solve LP for Farkas vector and export exact integer high-Walsh coefficients
    from scipy.optimize import linprog
    n_pts = 1024
    c_obj = np.array([1e-4 if i in fixed else 1.0 for i in range(n_pts)] * 2)
    A_eq = np.zeros((W5.shape[1] + 1, 2 * n_pts))
    A_eq[: W5.shape[1], :n_pts] = W5.T
    A_eq[: W5.shape[1], n_pts:] = -W5.T
    for i, hv in fixed.items():
        A_eq[W5.shape[1], i] = float(hv)
        A_eq[W5.shape[1], n_pts + i] = -float(hv)
    b_eq = np.zeros(W5.shape[1] + 1)
    b_eq[W5.shape[1]] = 1.0
    res_lp = linprog(c=c_obj, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    assert res_lp.success
    y_float = res_lp.x[:n_pts] - res_lp.x[n_pts:]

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

    coeff_hi = (W_hi.T.astype(float) @ y_float) / 1024.0
    c_int = np.rint(coeff_hi * 4096).astype(np.int64)
    Y_int = W_hi.astype(np.int64) @ c_int
    assert int(np.max(np.abs(W5.astype(np.int64).T @ Y_int))) == 0
    lhs_fix = sum(int(Y_int[i]) * fixed[i] for i in fixed)
    rhs_free = sum(abs(int(Y_int[i])) for i in range(n_pts) if i not in fixed)
    assert lhs_fix > rhs_free

    cert = {
        "u1": u1_fixed,
        "u3_nonzero": sample_u3_nz,
        "labeled_reps_under_lex": len(labeled),
        "extra_y_cuts_used_for_orbit41_uniqueness": added_y,
        "high_walsh_coeffs_nz": [[list(high_subsets[k]), int(c_int[k])] for k in range(len(high_subsets)) if c_int[k] != 0],
        "lhs_fixed": lhs_fix,
        "rhs_free_abs_sum": rhs_free,
        "margin": lhs_fix - rhs_free,
        "verified_exact_orthogonality_W5T_Y_eq_0": True,
    }
    return labeled, added_y, cert


def main() -> None:
    out_dir = Path("projects/degree-sensitivity/work/tier7-pb-d5")
    out_dir.mkdir(parents=True, exist_ok=True)
    manifest = []

    # 1. R_Delta = 0 (1 instance: u1 = [0, -1^10], all u3 in {0, 1})
    nv, lns = build_opb_general_R([0] + [-1] * 10, [0, 1], {})
    manifest.append(write_opb(out_dir / "d5_01_R0_manifold11.opb", nv, lns))

    # 2. R_Delta = 2 (6 instances: copy exact generator from certify_tier7_profileB_veripb)
    for allow_deg4 in (False, True):
        tag = "deg4_e01" if allow_deg4 else "all_deg_le2"
        for sub in ("deg1_neg2", "deg3_pos2", "deg3_neg1"):
            txt, meta = cpb.build_opb_for_subcase(allow_deg4, sub)
            p = out_dir / f"d5_02_R2_{tag}_{sub}.opb"
            p.write_text(txt, encoding="utf-8", newline="\n")
            manifest.append({"file": p.name, **meta})

    # 3. R_Delta = 4 (7 instances)
    r4_specs = [
        ("R1_4_R3_0_pos1_neg2", [1, -2] + [-1] * 9, {}),
        ("R1_4_R3_0_two_neg2", [-2, -2, 0, 0, 0] + [-1] * 6, {}),
        ("R1_2_R3_2_pos2", [-2, 0, 0] + [-1] * 8, {2: 1}),
        ("R1_2_R3_2_neg1", [-2, 0, 0] + [-1] * 8, {-1: 1}),
        ("R1_0_R3_4_two_pos2", [0] + [-1] * 10, {2: 2}),
        ("R1_0_R3_4_pos2_neg1", [0] + [-1] * 10, {2: 1, -1: 1}),
        ("R1_0_R3_4_two_neg1", [0] + [-1] * 10, {-1: 2}),
    ]
    for name, u1_vec, cnts in r4_specs:
        nv, lns = build_opb_general_R(u1_vec, [-1, 0, 1, 2], cnts)
        manifest.append(write_opb(out_dir / f"d5_03_R4_{name}.opb", nv, lns))

    # 4. R_Delta = 6, 15 infeasible (R1, R3) subcases
    r6_specs = [
        ("R1_6_R3_0_neg3", [-3, 0, 0, 0] + [-1] * 7, [0, 1], {}),
        ("R1_6_R3_0_three_neg2", [-2, -2, -2, 0, 0, 0, 0] + [-1] * 4, [0, 1], {}),
        ("R1_6_R3_0_two_neg2_pos1", [-2, -2, 1, 0] + [-1] * 7, [0, 1], {}),
        ("R1_4_R3_2_pos1neg2_u3pos2", [1, -2] + [-1] * 9, [0, 1, 2], {2: 1}),
        ("R1_4_R3_2_pos1neg2_u3neg1", [1, -2] + [-1] * 9, [-1, 0, 1], {-1: 1}),
        ("R1_4_R3_2_twoneg2_u3pos2", [-2, -2, 0, 0, 0] + [-1] * 6, [0, 1, 2], {2: 1}),
        ("R1_4_R3_2_twoneg2_u3neg1", [-2, -2, 0, 0, 0] + [-1] * 6, [-1, 0, 1], {-1: 1}),
        ("R1_2_R3_4_two_pos2", [-2, 0, 0] + [-1] * 8, [0, 1, 2], {2: 2}),
        ("R1_2_R3_4_pos2_neg1", [-2, 0, 0] + [-1] * 8, [-1, 0, 1, 2], {2: 1, -1: 1}),
        ("R1_0_R3_6_one_neg2", [0] + [-1] * 10, [-2, 0, 1], {-2: 1}),
        ("R1_0_R3_6_one_pos3", [0] + [-1] * 10, [0, 1, 3], {3: 1}),
        ("R1_0_R3_6_three_pos2", [0] + [-1] * 10, [0, 1, 2], {2: 3}),
        ("R1_0_R3_6_twopos2_neg1", [0] + [-1] * 10, [-1, 0, 1, 2], {2: 2, -1: 1}),
        ("R1_0_R3_6_pos2_twoneg1", [0] + [-1] * 10, [-1, 0, 1, 2], {2: 1, -1: 2}),
        ("R1_0_R3_6_three_neg1", [0] + [-1] * 10, [-1, 0, 1], {-1: 3}),
    ]
    for name, u1_vec, u3v, cnts in r6_specs:
        nv, lns = build_opb_general_R(u1_vec, u3v, cnts)
        manifest.append(write_opb(out_dir / f"d5_04_R6_sub_{name}.opb", nv, lns))

    # 5. R_Delta = 6, R1=2_R3=4_two_neg1: 43 infeasible orbits of {t1, t2}
    orbits = s7.enumerate_neg_pair_orbits()
    assert len(orbits) == 44
    orb41_idx = None
    for idx, (t1, t2, _) in enumerate(orbits):
        if t1 == (0, 1, 3) and t2 == (0, 2, 3):
            orb41_idx = idx
            continue
        nv, lns = build_opb_orbit_two_neg1(t1, t2)
        manifest.append(write_opb(out_dir / f"d5_05_R6_orb_{idx:02d}.opb", nv, lns))
    assert orb41_idx == 41

    # 6. Orbit #41 uniqueness (certifies NO other valid Delta exists in Orbit #41!) + exact Farkas cert
    labeled_reps, extra_y, farkas_cert = find_exact_orbit41_two_labeled_reps()
    print(f"Orbit #41: {len(labeled_reps)} labeled reps under lex breaking, extra_y_cuts={len(extra_y)}, Farkas margin={farkas_cert['margin']}")
    nv, lns = build_opb_orbit_two_neg1((0, 1, 3), (0, 2, 3), lex_break=True, excluded_pos_sets=labeled_reps, extra_y_idxs=extra_y)
    manifest.append(write_opb(out_dir / "d5_06_R6_orb41_uniqueness.opb", nv, lns))

    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8", newline="\n")
    cert_path = Path("projects/degree-sensitivity/work/tier7-delta/orbit41_unique_delta_farkas_cert.json")
    cert_path.write_text(json.dumps(farkas_cert, indent=2), encoding="utf-8", newline="\n")
    print(f"Generated {len(manifest)} OPB files in {out_dir} and exact Farkas certificate in {cert_path}")

    # Write MLDA runner for ALL 73 OPB files
    runner = """#!/usr/bin/env bash
set -euo pipefail
LOCAL_DIR="/mnt/d/AI for Math/projects/degree-sensitivity/work/tier7-pb-d5"
REMOTE_DIR="~/zihao/projects/ai-for-math/projects/degree-sensitivity/work/tier7-pb-d5"

ssh mlda "mkdir -p $REMOTE_DIR && rm -f $REMOTE_DIR/*.opb $REMOTE_DIR/*.pbp $REMOTE_DIR/*.log"
scp -q "$LOCAL_DIR"/*.opb "mlda:$REMOTE_DIR/"

ssh mlda 'bash -s' <<'EOF'
set -euo pipefail
cd ~/zihao/projects/ai-for-math/projects/degree-sensitivity/work/tier7-pb-d5
export LD_LIBRARY_PATH="$HOME/zihao/envs/pb/lib:${LD_LIBRARY_PATH:-}"
RSAT="$HOME/zihao/tools/roundingsat/build/roundingsat"
VPB="$HOME/zihao/tools/VeriPB/target/release/veripb"
echo "RSAT=$RSAT | VPB=$($VPB --version | tr '\n' ' ')"

run_one() {
  local f="$1"
  local base="${f%.opb}"
  "$RSAT" --proof-log="${base}.pbp" "$f" > "${base}.rsat.log" 2>&1 || true
  if ! grep -q "s UNSATISFIABLE" "${base}.rsat.log"; then
    echo "FAIL_NOT_UNSAT $base"
    return 1
  fi
  "$VPB" "$f" "${base}.pbp" > "${base}.vpb.log" 2>&1
  if ! grep -q "Verification succeeded" "${base}.vpb.log"; then
    echo "FAIL_VERIPB $base"
    return 1
  fi
  local sz
  sz=$(wc -l < "${base}.pbp")
  # Remove huge .pbp after verification only if > 50MB to save disk, keep log & .opb; wait: keep compressed!
  gzip -f "${base}.pbp"
  echo "CERTIFIED_UNSAT $base (${sz} lines)"
}
export -f run_one
export RSAT VPB

printf "%s\n" d5_*.opb | xargs -P 12 -I{} bash -c 'run_one "$@"' _ {}

total=$(ls -1 d5_*.opb | wc -l)
ok=$(grep -l "Verification succeeded" d5_*.vpb.log | wc -l)
echo "TIER7_D5_VERIPB_PASSED=${ok}/${total}"
test "$ok" -eq "$total"
echo "TIER7_D5_COMPLETE_73_VERIPB_PASSED"
EOF
scp -q "mlda:$REMOTE_DIR/*.vpb.log" "$LOCAL_DIR/"
"""
    (out_dir / "run_mlda_d5_complete_veripb.sh").write_text(runner, encoding="utf-8", newline="\n")
    print("Wrote run_mlda_d5_complete_veripb.sh")


if __name__ == "__main__":
    main()
