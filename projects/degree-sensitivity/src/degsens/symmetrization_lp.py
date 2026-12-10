"""Univariate symmetrization and 2-point Terwilliger-bivariate LP/MILP analyzers for B_d.

Provides:
  1. Exact univariate Minsky-Papert symmetrization feasibility & profile bounds for (n, d),
     both continuous LP and exact integer layer-count MILP (binom(n,k)*p_k in Z).
  2. Exact rational Farkas certificate extraction (fractions.Fraction) when infeasible.
  3. 2-point S_n-symmetrized pair-moment LP (m_{i,j,t} with bivariate degree <= d equations
     Delta_u^a Delta_v^b q_j(u,v) = 0, exact Booleanity, weight-1 identities, and Frechet bounds).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from mri.certificates import verify_exact_linear_dual_infeasibility


@dataclass(frozen=True)
class UnivariateFeasibility:
    n: int
    d: int
    lp_feasible: bool
    milp_feasible: bool | None
    layer_ranges: list[tuple[float, float]] | None
    farkas_certified: bool
    farkas_gap: str | None


def _forward_diff_row(n: int, order: int, start: int) -> list[int]:
    """Coefficients of Delta^{order} p(start) = sum_{j=0}^{order} (-1)^{order-j} C(order,j) p(start+j)."""
    row = [0] * (n + 1)
    for j in range(order + 1):
        sign = -1 if ((order - j) % 2 == 1) else 1
        row[start + j] = sign * math.comb(order, j)
    return row


def analyze_univariate(n: int, d: int, *, check_milp: bool = True, extract_farkas: bool = True) -> UnivariateFeasibility:
    """Analyze univariate symmetrization polytope for (n, d):
    p_0 = 0, p_1 = 1, 0 <= p_k <= 1, Delta^{d+1} p_k = 0 for k = 0..n-d-1.
    """
    num_vars = n + 1
    eq_rows: list[list[int]] = []
    eq_rhs: list[int] = []

    # p_0 = 0, p_1 = 1
    r0 = [0] * num_vars
    r0[0] = 1
    eq_rows.append(r0)
    eq_rhs.append(0)

    r1 = [0] * num_vars
    r1[1] = 1
    eq_rows.append(r1)
    eq_rhs.append(1)

    for k in range(n - d):
        eq_rows.append(_forward_diff_row(n, d + 1, k))
        eq_rhs.append(0)

    a_eq = np.array(eq_rows, dtype=np.float64)
    b_eq = np.array(eq_rhs, dtype=np.float64)
    bounds = [(0.0, 1.0)] * num_vars

    res = linprog(c=np.zeros(num_vars), A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        farkas_ok = False
        farkas_gap_str: str | None = None
        if extract_farkas:
            # Find dual Farkas ray via auxiliary LP:
            # minimize sum_j (u_j * 1 - l_j * 0) + y_eq^T b_eq  s.t. y_eq^T A_eq + u - l = 0, u,l>=0, |y|<=1
            # Wait: directly solve phase-1 LP: min t s.t. A_eq x = b_eq, -t <= x <= 1+t, t >= 0
            # Its dual multipliers directly give a Farkas certificate!
            m_eq = len(eq_rows)
            # Variables: [x_0..x_n, t], minimize t
            # Constraints: A_eq x = b_eq; x_j - t <= 1; -x_j - t <= 0
            a_eq_p1 = np.hstack([a_eq, np.zeros((m_eq, 1))])
            a_ub_p1 = np.vstack(
                [
                    np.hstack([np.eye(num_vars), -np.ones((num_vars, 1))]),
                    np.hstack([-np.eye(num_vars), -np.ones((num_vars, 1))]),
                ]
            )
            b_ub_p1 = np.concatenate([np.ones(num_vars), np.zeros(num_vars)])
            c_p1 = np.zeros(num_vars + 1)
            c_p1[-1] = 1.0
            res_p1 = linprog(
                c=c_p1,
                A_ub=a_ub_p1,
                b_ub=b_ub_p1,
                A_eq=a_eq_p1,
                b_eq=b_eq,
                bounds=[(None, None)] * num_vars + [(0.0, None)],
                method="highs",
            )
            if res_p1.success and res_p1.fun > 1e-12 and res_p1.eqlin is not None:
                # Dual multipliers for A_eq x = b_eq in HiGHS (note sign convention)
                y_raw = res_p1.eqlin.marginals
                for sign in (1, -1):
                    y_frac = [Fraction(sign * float(v)).limit_denominator(10**6) for v in y_raw]
                    a_eq_f = [[Fraction(v) for v in row] for row in eq_rows]
                    b_eq_f = [Fraction(v) for v in eq_rhs]
                    ok, _, gap = verify_exact_linear_dual_infeasibility(
                        a_eq=a_eq_f,
                        b_eq=b_eq_f,
                        a_ub=[],
                        b_ub=[],
                        y_eq=y_frac,
                        y_ub=[],
                        var_lb=[Fraction(0)] * num_vars,
                        var_ub=[Fraction(1)] * num_vars,
                    )
                    if ok:
                        farkas_ok = True
                        farkas_gap_str = str(gap)
                        break
        return UnivariateFeasibility(
            n=n,
            d=d,
            lp_feasible=False,
            milp_feasible=False,
            layer_ranges=None,
            farkas_certified=farkas_ok,
            farkas_gap=farkas_gap_str,
        )

    ranges: list[tuple[float, float]] = []
    for k in range(num_vars):
        c_min = np.zeros(num_vars)
        c_min[k] = 1.0
        r_min = linprog(c=c_min, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
        r_max = linprog(c=-c_min, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
        ranges.append((float(r_min.fun), float(-r_max.fun)))

    milp_feas: bool | None = None
    if check_milp:
        # Integer layer counts N_k = C(n,k) * p_k in {0, ..., C(n,k)}
        combs = [math.comb(n, k) for k in range(num_vars)]
        # Scaled equality: sum_j row[j] * (N_j / C(n,j)) = rhs
        # Multiply each row by lcm of C(n,j) to keep exact conditioning reasonable (float64)
        a_milp = np.zeros((len(eq_rows), num_vars), dtype=np.float64)
        for r_idx, row in enumerate(eq_rows):
            for k in range(num_vars):
                if row[k] != 0:
                    a_milp[r_idx, k] = row[k] / combs[k]
        b_milp = np.array(eq_rhs, dtype=np.float64)
        res_m = milp(
            c=np.zeros(num_vars),
            integrality=np.ones(num_vars, dtype=int),
            bounds=Bounds(np.zeros(num_vars), np.array(combs, dtype=np.float64)),
            constraints=LinearConstraint(a_milp, b_milp, b_milp),
        )
        milp_feas = bool(res_m.success)

    return UnivariateFeasibility(
        n=n,
        d=d,
        lp_feasible=True,
        milp_feasible=milp_feas,
        layer_ranges=ranges,
        farkas_certified=False,
        farkas_gap=None,
    )


def analyze_bivariate_pair_lp(n: int, d: int, *, compute_ranges: bool = False) -> dict[str, Any]:
    """2-point S_n-symmetrized pair-moment LP (linear part of Terwilliger algebra).

    Variables: m(i, j, t) for 0 <= i <= j <= n and max(0, i+j-n) <= t <= i,
    representing E[f(x) f(y) | |x|=i, |y|=j, |x cap y|=t].
    Note p_i = m(i, i, i).

    Constraints:
      1. m(0, j, 0) = 0; m(1, j, 0) = p_j (j <= n-1); m(1, j, 1) = p_j (j >= 1); p_1 = 1.
      2. Frechet bounds: 0 <= m(i,j,t) <= p_i, m(i,j,t) <= p_j, m(i,j,t) >= p_i + p_j - 1.
      3. Bivariate degree <= d on q_j(u, v) = m(u+v, j, u):
         Delta_u^a Delta_v^b q_j(u, v) = 0 for all a+b = d+1, 0 <= u <= j-a, 0 <= v <= n-j-b.
    """
    var_idx: dict[tuple[int, int, int], int] = {}
    idx_list: list[tuple[int, int, int]] = []
    for i in range(n + 1):
        for j in range(i, n + 1):
            t_lo = max(0, i + j - n)
            t_hi = i
            for t in range(t_lo, t_hi + 1):
                var_idx[(i, j, t)] = len(idx_list)
                idx_list.append((i, j, t))

    def vid(i: int, j: int, t: int) -> int:
        if i <= j:
            return var_idx[(i, j, t)]
        return var_idx[(j, i, t)]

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

    # m(0, j, 0) = 0 and m(1, j, t) = p_j
    for j in range(1, n + 1):
        eq_rows.append({vid(0, j, 0): 1.0})
        eq_rhs.append(0.0)
    for j in range(2, n + 1):
        if j <= n - 1:
            eq_rows.append({vid(1, j, 0): 1.0, vid(j, j, j): -1.0})
            eq_rhs.append(0.0)
        eq_rows.append({vid(1, j, 1): 1.0, vid(j, j, j): -1.0})
        eq_rhs.append(0.0)

    # Frechet inequalities for all (i, j, t) with i < j or t < i
    for (i, j, t), v in var_idx.items():
        if i == j and t == i:
            continue
        pi = vid(i, i, i)
        pj = vid(j, j, j)
        # m - p_i <= 0
        ub_rows.append({v: 1.0, pi: -1.0})
        ub_rhs.append(0.0)
        # m - p_j <= 0
        if pj != pi:
            ub_rows.append({v: 1.0, pj: -1.0})
            ub_rhs.append(0.0)
        # p_i + p_j - m <= 1
        row_lo: dict[int, float] = {v: -1.0}
        row_lo[pi] = row_lo.get(pi, 0.0) + 1.0
        row_lo[pj] = row_lo.get(pj, 0.0) + 1.0
        ub_rows.append(row_lo)
        ub_rhs.append(1.0)

    # Bivariate degree <= d equations: Delta_u^a Delta_v^b q_j(u, v) = 0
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

    from scipy.sparse import csc_matrix

    def to_csc(rows: list[dict[int, float]]) -> csc_matrix:
        r_idx, c_idx, vals = [], [], []
        for r, drow in enumerate(rows):
            for c, val in drow.items():
                r_idx.append(r)
                c_idx.append(c)
                vals.append(val)
        return csc_matrix((vals, (r_idx, c_idx)), shape=(len(rows), num_vars))

    a_eq = to_csc(eq_rows)
    b_eq = np.array(eq_rhs, dtype=np.float64)
    a_ub = to_csc(ub_rows)
    b_ub = np.array(ub_rhs, dtype=np.float64)
    bounds = [(0.0, 1.0)] * num_vars

    res = linprog(c=np.zeros(num_vars), A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
    out: dict[str, Any] = {
        "n": n,
        "d": d,
        "num_vars": num_vars,
        "num_eq": len(eq_rows),
        "num_ub": len(ub_rows),
        "lp_feasible": bool(res.success),
    }
    if res.success and compute_ranges:
        p_ranges: list[tuple[float, float]] = []
        for k in range(n + 1):
            c_vec = np.zeros(num_vars)
            c_vec[vid(k, k, k)] = 1.0
            r_min = linprog(c=c_vec, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
            r_max = linprog(c=-c_vec, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
            p_ranges.append((round(float(r_min.fun), 6), round(float(-r_max.fun), 6)))
        out["p_ranges"] = p_ranges
    return out
