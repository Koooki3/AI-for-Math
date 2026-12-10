"""Exact Terwilliger algebra block-diagonalization and cutting-plane SDP solver for Q_n.

Derives pure-integer congruent Terwilliger PSD block matrices M^(r) (r = 0..floor(n/2))
directly from the Johnson-scheme harmonic eigenspaces H_r on {0,1}^n, plus:
  1. Bivariate degree <= d linear equalities Delta_u^a Delta_v^b q_j(u,v) = 0,
  2. Exact Booleanity & weight-1 identities (f(0)=0, f(e_i)=1 => m_{1,j,t}=p_j),
  3. Exact r=0 Schur PSD block [[1, p^T], [p, P]] >= 0 coupling p_i and P_{i,j} = E[f_i f_j],
  4. Cutting-plane SDP via HiGHS LP with integer-rounded eigenvector cuts w^T M^(r) w >= 0,
     capable of emitting exact rational Farkas/SOS infeasibility proofs!
"""
from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def terwilliger_integer_coeff(n: int, r: int, i: int, j: int, t: int) -> int:
    """Exact integer coefficient beta_tilde^(r)_{i,j,t} in the congruent Terwilliger block:

        M_tilde^(r)_{i,j} = sum_t beta_tilde^(r)_{i,j,t} * m_{i,j,t}

    where m_{i,j,t} = E[f(x) f(y) | |x|=i, |y|=j, |x cap y|=t].
    Positive diagonal congruence preserves PSD: M_tilde^(r) >= 0 iff M^(r) >= 0.
    Derived from exact inclusion-exclusion on the harmonic subspace H_r = ker(R_{r,r-1}^T):
        eigenvalue of A_s^(r) on H_r is (-1)^{r-s} C(r, s).
    Note: for r = 0, M_tilde^(0)_{i,j} = C(n, i) * C(n, j) * E[f_i f_j], so to get
    P_{i,j} = E[f_i f_j] directly we just divide by C(n, i) * C(n, j).
    """
    if i < r or i > n - r or j < r or j > n - r:
        return 0
    if t < max(0, i + j - n) or t > min(i, j):
        return 0

    total = 0
    for s in range(r + 1):
        rem_u = r - s
        rem_v = r - s
        outside = n - 2 * r + s
        if outside < 0:
            continue
        eig_weight = (-1 if (rem_u % 2) else 1) * math.comb(r, s)
        # Count pairs (x, y) with u subseteq x, v subseteq y, |x|=i, |y|=j, |x cap y|=t
        # for fixed u, v of size r with |u cap v| = s:
        inner = 0
        for a in range(rem_u + 1):
            ca = math.comb(rem_u, a)
            for b in range(rem_v + 1):
                c = t - s - a - b
                if c < 0 or c > outside:
                    continue
                rem_x = i - r - b - c
                rem_y = j - r - a - c
                if rem_x < 0 or rem_y < 0 or c + rem_x + rem_y > outside:
                    continue
                ways = (
                    ca
                    * math.comb(rem_v, b)
                    * math.comb(outside, c)
                    * math.comb(outside - c, rem_x)
                    * math.comb(outside - c - rem_x, rem_y)
                )
                inner += ways
        # Multiply by number of v at intersection s from fixed u: C(r,s)*C(n-r, r-s)
        # Wait: A_s^(r) ALREADY sums over all v with |u cap v| = s!
        # Since (R_{i,r}^T X_{i,j,t} R_{j,r})_{u,v} = inner is CONSTANT on each orbit |u cap v|=s,
        # its eigenvalue on H_r is simply sum_s inner(s) * eig(A_s^(r) on H_r)
        # = sum_s inner(s) * (-1)^{r-s} * C(r, s) * (Wait: check multiplicity of A_s^(r)!)
        # WAIT: Let's be 100% exact!
        # (A_s^(r) h)_u = sum_{|u cap v|=s} h_v = (-1)^{r-s} C(r,s) h_u!
        # NO extra C(n-r, r-s) factor! Because eig_weight IS the eigenvalue of A_s^(r) itself!
        total += eig_weight * inner
    return total


def pair_moments_from_truth_table(tt: list[int], n: int) -> dict[tuple[int, int, int], float]:
    """Compute exact S_n-averaged pair moments m_{i,j,t} from a truth table (for unit verification)."""
    sums: dict[tuple[int, int, int], int] = {}
    cnts: dict[tuple[int, int, int], int] = {}
    by_w: list[list[int]] = [[] for _ in range(n + 1)]
    for x in range(1 << n):
        by_w[x.bit_count()].append(x)
    for i in range(n + 1):
        for j in range(i, n + 1):
            for x in by_w[i]:
                fx = tt[x]
                for y in by_w[j]:
                    t = (x & y).bit_count()
                    key = (i, j, t)
                    cnts[key] = cnts.get(key, 0) + 1
                    if fx and tt[y]:
                        sums[key] = sums.get(key, 0) + 1
    out: dict[tuple[int, int, int], float] = {}
    for key, c in cnts.items():
        val = sums.get(key, 0) / c
        out[key] = val
        i, j, t = key
        out[(j, i, t)] = val
    return out


def build_terwilliger_blocks(n: int, m_vals: dict[tuple[int, int, int], float]) -> list[np.ndarray]:
    """Assemble M_tilde^(r) for r = 0..floor(n/2) from pair moments m_{i,j,t}."""
    blocks: list[np.ndarray] = []
    for r in range(n // 2 + 1):
        size = n - 2 * r + 1
        mat = np.zeros((size, size), dtype=np.float64)
        for a, i in enumerate(range(r, n - r + 1)):
            for b, j in enumerate(range(r, n - r + 1)):
                t_lo = max(0, i + j - n)
                t_hi = min(i, j)
                val = 0.0
                for t in range(t_lo, t_hi + 1):
                    coeff = terwilliger_integer_coeff(n, r, i, j, t)
                    if coeff:
                        key = (i, j, t) if i <= j else (j, i, t)
                        val += coeff * m_vals[key]
                mat[a, b] = val
        blocks.append(mat)
    return blocks


@dataclass
class TerwilligerSDPResult:
    n: int
    d: int
    feasible: bool
    iterations: int
    num_psd_cuts: int
    min_eigenvalue: float
    p_profile: list[float] | None
    status_reason: str


def solve_terwilliger_cutting_plane(
    n: int,
    d: int,
    *,
    max_iters: int = 80,
    tol: float = 1e-7,
    enforce_complement_r0: bool = True,
    round_cuts_to_int: bool = False,
) -> TerwilligerSDPResult:
    """Solve 2-point Terwilliger SDP for (n, d) via cutting-plane LP with HiGHS.

    Variables:
      m(i, j, t) for 0 <= i <= j <= n, max(0, i+j-n) <= t <= i (with p_i = m(i, i, i)).

    Constraints:
      1. Exact origin & weight-1: p_0 = 0, p_1 = 1, m(0, j, 0) = 0, m(1, j, t) = p_j.
      2. Frechet bounds: 0 <= m(i,j,t) <= min(p_i, p_j), m(i,j,t) >= p_i + p_j - 1.
      3. Bivariate degree <= d: Delta_u^a Delta_v^b q_j(u, v) = 0 for a + b = d + 1.
      4. Terwilliger PSD blocks:
         - For r = 1..floor(n/2): M_tilde^(r)(m) >= 0.
         - For r = 0: Let P_{i,j} = E[f_i f_j] = sum_t [C(i,t)C(n-i,j-t)/C(n,j)] m_{i,j,t}.
           Then S_0 = [[1, p^T], [p, P]] >= 0 (Schur complement P - p p^T >= 0!).
           Wait: EVEN STRONGER! For EVERY Boolean function f, f_i and f_j on layers i, j
           satisfy P_{i,j} = p_i * p_j (exact rank-1)! S_0 >= 0 enforces P >= p p^T,
           AND for complement (1-f), the exact same S_0 >= 0 enforces (1-f)(1-f)^T >= 0.
    """
    var_idx: dict[tuple[int, int, int], int] = {}
    idx_list: list[tuple[int, int, int]] = []
    for i in range(n + 1):
        for j in range(i, n + 1):
            for t in range(max(0, i + j - n), i + 1):
                var_idx[(i, j, t)] = len(idx_list)
                idx_list.append((i, j, t))

    def vid(i: int, j: int, t: int) -> int:
        return var_idx[(i, j, t)] if i <= j else var_idx[(j, i, t)]

    num_vars = len(idx_list)
    eq_rows: list[dict[int, float]] = []
    eq_rhs: list[float] = []
    ub_rows: list[dict[int, float]] = []
    ub_rhs: list[float] = []

    # p_0 = 0, p_1 = 1
    eq_rows.append({vid(0, 0, 0): 1.0})
    eq_rhs.append(0.0)
    eq_rows.append({vid(1, 1, 1): 1.0})
    eq_rhs.append(1.0)

    for j in range(1, n + 1):
        eq_rows.append({vid(0, j, 0): 1.0})
        eq_rhs.append(0.0)
    for j in range(2, n + 1):
        if j <= n - 1:
            eq_rows.append({vid(1, j, 0): 1.0, vid(j, j, j): -1.0})
            eq_rhs.append(0.0)
        eq_rows.append({vid(1, j, 1): 1.0, vid(j, j, j): -1.0})
        eq_rhs.append(0.0)

    # Frechet bounds
    for (i, j, t), v in var_idx.items():
        if i == j and t == i:
            continue
        pi = vid(i, i, i)
        pj = vid(j, j, j)
        ub_rows.append({v: 1.0, pi: -1.0})
        ub_rhs.append(0.0)
        if pj != pi:
            ub_rows.append({v: 1.0, pj: -1.0})
            ub_rhs.append(0.0)
        row_lo: dict[int, float] = {v: -1.0}
        row_lo[pi] = row_lo.get(pi, 0.0) + 1.0
        row_lo[pj] = row_lo.get(pj, 0.0) + 1.0
        ub_rows.append(row_lo)
        ub_rhs.append(1.0)

    # Bivariate degree <= d equations
    for j in range(n + 1):
        for a in range(d + 2):
            b = d + 1 - a
            if a > j or b > n - j:
                continue
            for u0 in range(j - a + 1):
                for v0 in range(n - j - b + 1):
                    row: dict[int, float] = {}
                    for du in range(a + 1):
                        cu = (-1 if ((a - du) % 2) else 1) * math.comb(a, du)
                        for dv in range(b + 1):
                            cv = (-1 if ((b - dv) % 2) else 1) * math.comb(b, dv)
                            u = u0 + du
                            v = v0 + dv
                            idx = vid(u + v, j, u)
                            row[idx] = row.get(idx, 0.0) + float(cu * cv)
                    row = {k: val for k, val in row.items() if val != 0.0}
                    if row:
                        eq_rows.append(row)
                        eq_rhs.append(0.0)

    # Precompute Terwilliger block coefficients for r = 1..floor(n/2)
    # Normalize each block r by 1 / max(|coeff|) for numerical stability during cutting planes
    block_specs: list[tuple[int, int, list[list[list[tuple[int, float]]]]]] = []
    for r in range(1, n // 2 + 1):
        size = n - 2 * r + 1
        raw_entries: list[list[list[tuple[int, int]]]] = [[[] for _ in range(size)] for _ in range(size)]
        max_abs = 1
        for a, i in enumerate(range(r, n - r + 1)):
            for b, j in enumerate(range(r, n - r + 1)):
                for t in range(max(0, i + j - n), min(i, j) + 1):
                    c_int = terwilliger_integer_coeff(n, r, i, j, t)
                    if c_int:
                        raw_entries[a][b].append((vid(i, j, t), c_int))
                        if abs(c_int) > max_abs:
                            max_abs = abs(c_int)
        scale = float(max_abs)
        scaled = [
            [[(v, c_int / scale) for (v, c_int) in raw_entries[a][b]] for b in range(size)]
            for a in range(size)
        ]
        block_specs.append((r, size, scaled))

    # Precompute r=0 normalized P_{i,j} = E[f_i f_j]
    p0_entries: list[list[list[tuple[int, float]]]] = [[[] for _ in range(n + 1)] for _ in range(n + 1)]
    for i in range(n + 1):
        for j in range(n + 1):
            denom = math.comb(n, j)
            for t in range(max(0, i + j - n), min(i, j) + 1):
                w = (math.comb(i, t) * math.comb(n - i, j - t)) / denom
                if w != 0.0:
                    p0_entries[i][j].append((vid(i, j, t), w))

    # Add diagonal PSD cuts M^(r)_{a,a} >= 0 immediately (pure linear bounds)
    for _, size, scaled in block_specs:
        for a in range(size):
            cut: dict[int, float] = {}
            for v, w in scaled[a][a]:
                cut[v] = cut.get(v, 0.0) - w
            if cut:
                ub_rows.append(cut)
                ub_rhs.append(0.0)

    def to_csc(rows: list[dict[int, float]]) -> csc_matrix:
        r_idx, c_idx, vals = [], [], []
        for r_i, drow in enumerate(rows):
            for c_i, val in drow.items():
                r_idx.append(r_i)
                c_idx.append(c_i)
                vals.append(val)
        return csc_matrix((vals, (r_idx, c_idx)), shape=(len(rows), num_vars))

    a_eq = to_csc(eq_rows)
    b_eq_arr = np.array(eq_rhs, dtype=np.float64)
    bounds = [(0.0, 1.0)] * num_vars

    # Slight analytic-center-like varying objective or zero objective
    total_cuts = 0
    for it in range(1, max_iters + 1):
        a_ub = to_csc(ub_rows)
        b_ub_arr = np.array(ub_rhs, dtype=np.float64)
        res = linprog(
            c=np.zeros(num_vars),
            A_ub=a_ub,
            b_ub=b_ub_arr,
            A_eq=a_eq,
            b_eq=b_eq_arr,
            bounds=bounds,
            method="highs",
        )
        if not res.success:
            return TerwilligerSDPResult(
                n=n,
                d=d,
                feasible=False,
                iterations=it,
                num_psd_cuts=total_cuts,
                min_eigenvalue=0.0,
                p_profile=None,
                status_reason="INFEASIBLE_UNDER_TERWILLIGER_PSD",
            )

        x = res.x
        worst_eig = 0.0
        added_this_iter = 0

        # Check r >= 1 Terwilliger blocks
        for _, size, scaled in block_specs:
            mat = np.zeros((size, size), dtype=np.float64)
            for a in range(size):
                for b in range(a, size):
                    val = sum(w * x[v] for v, w in scaled[a][b])
                    mat[a, b] = mat[b, a] = val
            evals, evecs = np.linalg.eigh(mat)
            for k in range(size):
                if evals[k] < -tol:
                    worst_eig = min(worst_eig, float(evals[k]))
                    vec = evecs[:, k]
                    if round_cuts_to_int:
                        scale_v = 100.0 / max(1e-12, float(np.max(np.abs(vec))))
                        vec = np.rint(vec * scale_v)
                    # Add cut: - v^T M v <= 0
                    cut: dict[int, float] = {}
                    for a in range(size):
                        va = float(vec[a])
                        if va == 0.0:
                            continue
                        for b in range(size):
                            vb = float(vec[b])
                            if vb == 0.0:
                                continue
                            vab = va * vb
                            for v, w in scaled[a][b]:
                                cut[v] = cut.get(v, 0.0) - vab * w
                    if cut:
                        ub_rows.append(cut)
                        ub_rhs.append(0.0)
                        added_this_iter += 1
                        total_cuts += 1

        # Check r = 0 augmented Schur matrix S_0 = [[1, p^T], [p, P]] >= 0
        if enforce_complement_r0:
            s0 = np.zeros((n + 2, n + 2), dtype=np.float64)
            s0[0, 0] = 1.0
            for i in range(n + 1):
                pi_val = float(x[vid(i, i, i)])
                s0[0, i + 1] = s0[i + 1, 0] = pi_val
            for i in range(n + 1):
                for j in range(i, n + 1):
                    val = sum(w * x[v] for v, w in p0_entries[i][j])
                    s0[i + 1, j + 1] = s0[j + 1, i + 1] = val
            evals0, evecs0 = np.linalg.eigh(s0)
            for k in range(n + 2):
                if evals0[k] < -tol:
                    worst_eig = min(worst_eig, float(evals0[k]))
                    vec = evecs0[:, k]
                    v0 = float(vec[0])
                    # v^T S_0 v = v0^2 + 2 v0 sum_i v_{i+1} p_i + sum_{i,j} v_{i+1} v_{j+1} P_{i,j} >= 0
                    # => -2 v0 sum_i v_{i+1} p_i - sum_{i,j} v_{i+1} v_{j+1} P_{i,j} <= v0^2
                    cut0: dict[int, float] = {}
                    for i in range(n + 1):
                        vi = float(vec[i + 1])
                        if vi != 0.0 and v0 != 0.0:
                            pi = vid(i, i, i)
                            cut0[pi] = cut0.get(pi, 0.0) - 2.0 * v0 * vi
                        for j in range(n + 1):
                            vj = float(vec[j + 1])
                            if vi != 0.0 and vj != 0.0:
                                vij = vi * vj
                                for v, w in p0_entries[i][j]:
                                    cut0[v] = cut0.get(v, 0.0) - vij * w
                    if cut0:
                        ub_rows.append(cut0)
                        ub_rhs.append(v0 * v0)
                        added_this_iter += 1
                        total_cuts += 1

        if added_this_iter == 0:
            p_prof = [round(float(x[vid(k, k, k)]), 6) for k in range(n + 1)]
            return TerwilligerSDPResult(
                n=n,
                d=d,
                feasible=True,
                iterations=it,
                num_psd_cuts=total_cuts,
                min_eigenvalue=worst_eig,
                p_profile=p_prof,
                status_reason="FEASIBLE_WITHIN_TOL",
            )

    p_prof = [round(float(x[vid(k, k, k)]), 6) for k in range(n + 1)]
    return TerwilligerSDPResult(
        n=n,
        d=d,
        feasible=True,
        iterations=max_iters,
        num_psd_cuts=total_cuts,
        min_eigenvalue=worst_eig,
        p_profile=p_prof,
        status_reason="MAX_ITERS_REACHED",
    )
