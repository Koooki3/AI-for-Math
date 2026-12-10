"""Test full Terwilliger SDP with exact McCormick P_{i,j} = p_i p_j + harmonic degree zeroing."""
from __future__ import annotations

import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.symmetrization_lp import analyze_univariate  # noqa: E402
from degsens.terwilliger_sdp import terwilliger_integer_coeff  # noqa: E402


def solve_full_terwilliger_sdp(
    n: int,
    d: int,
    *,
    max_iters: int = 80,
    tol: float = 1e-7,
    tighten_p_rounds: int = 2,
    fix_p: list[float] | None = None,
) -> dict:
    """Full 2-point Terwilliger SDP with:
      1. Exact bivariate degree <= d equations
      2. Exact harmonic degree zeroing: M_hat^(r) = 0 for r > d, Delta_i^{d-r+1} M_hat^(r)_{i,j} = 0
      3. Exact McCormick envelope on P_{i,j} = p_i * p_j (exact equality when p_i is pinned!)
      4. Terwilliger PSD blocks M_tilde^(r) >= 0 (r = 1..floor(n/2)) and Schur S_0 >= 0.
    """
    if fix_p is not None:
        p_lo = list(fix_p)
        p_hi = list(fix_p)
    else:
        uni = analyze_univariate(n, d, check_milp=False, extract_farkas=False)
        if not uni.lp_feasible or uni.layer_ranges is None:
            return {"n": n, "d": d, "feasible": False, "reason": "UNIVARIATE_INFEASIBLE"}
        p_lo = [max(0.0, lo) for lo, _ in uni.layer_ranges]
        p_hi = [min(1.0, hi) for _, hi in uni.layer_ranges]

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

    # Precompute Terwilliger blocks r = 1..floor(n/2)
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
        # Exact harmonic degree zeroing for r > d: M^(r) == 0!
        if r > d:
            for a in range(size):
                for b in range(a, size):
                    row_z = {v: w for v, w in scaled[a][b] if w != 0.0}
                    if row_z:
                        eq_rows.append(row_z)
                        eq_rhs.append(0.0)
        else:
            block_specs.append((r, size, scaled))
            # Diagonal non-negativity M^(r)_{a,a} >= 0
            for a in range(size):
                cut_d = {v: -w for v, w in scaled[a][a] if w != 0.0}
                if cut_d:
                    ub_rows.append(cut_d)
                    ub_rhs.append(0.0)
            # Polynomial degree <= d - r on M_hat^(r)_{i,j} = M_tilde^(r)_{i,j} / (C(n-2r,i-r)*C(n-2r,j-r))
            order = d - r + 1
            if size > order:
                for b, j in enumerate(range(r, n - r + 1)):
                    cj = math.comb(n - 2 * r, j - r)
                    for a0 in range(size - order):
                        row_h: dict[int, float] = {}
                        for da in range(order + 1):
                            a = a0 + da
                            i = r + a
                            ci = math.comb(n - 2 * r, i - r)
                            sign = -1.0 if ((order - da) % 2) else 1.0
                            mult = sign * math.comb(order, da) / (ci * cj)
                            for v, w in scaled[a][b]:
                                row_h[v] = row_h.get(v, 0.0) + mult * w
                        # Normalize row for conditioning
                        max_w = max((abs(val) for val in row_h.values()), default=0.0)
                        if max_w > 1e-15:
                            eq_rows.append({k: val / max_w for k, val in row_h.items() if abs(val) > 1e-15 * max_w})
                            eq_rhs.append(0.0)

    # Precompute r=0 normalized P_{i,j} = E[f_i f_j]
    p0_entries: list[list[list[tuple[int, float]]]] = [[[] for _ in range(n + 1)] for _ in range(n + 1)]
    for i in range(n + 1):
        for j in range(n + 1):
            denom = math.comb(n, j)
            for t in range(max(0, i + j - n), min(i, j) + 1):
                w = (math.comb(i, t) * math.comb(n - i, j - t)) / denom
                if w != 0.0:
                    p0_entries[i][j].append((vid(i, j, t), w))

    def add_mccormick_rows(lo: list[float], hi: list[float]) -> tuple[list[dict[int, float]], list[float]]:
        m_ub: list[dict[int, float]] = []
        m_rhs: list[float] = []
        for i in range(2, n + 1):
            pi = vid(i, i, i)
            li, ui = lo[i], hi[i]
            # Bounds on p_i itself
            m_ub.append({pi: 1.0})
            m_rhs.append(ui + 1e-11)
            m_ub.append({pi: -1.0})
            m_rhs.append(-li + 1e-11)
            for j in range(i, n + 1):
                pj = vid(j, j, j)
                lj, uj = lo[j], hi[j]
                # P_{i,j} = sum w * m
                # Upper 1: P_{i,j} - lj*p_i - ui*p_j <= -ui*lj
                r1: dict[int, float] = {v: w for v, w in p0_entries[i][j]}
                r1[pi] = r1.get(pi, 0.0) - lj
                r1[pj] = r1.get(pj, 0.0) - ui
                m_ub.append(r1)
                m_rhs.append(-ui * lj + 1e-11)
                if i != j:
                    # Upper 2: P_{i,j} - uj*p_i - li*p_j <= -li*uj
                    r2: dict[int, float] = {v: w for v, w in p0_entries[i][j]}
                    r2[pi] = r2.get(pi, 0.0) - uj
                    r2[pj] = r2.get(pj, 0.0) - li
                    m_ub.append(r2)
                    m_rhs.append(-li * uj + 1e-11)
                # Lower 1: -P_{i,j} + lj*p_i + li*p_j <= li*lj
                r3: dict[int, float] = {v: -w for v, w in p0_entries[i][j]}
                r3[pi] = r3.get(pi, 0.0) + lj
                r3[pj] = r3.get(pj, 0.0) + li
                m_ub.append(r3)
                m_rhs.append(li * lj + 1e-11)
                # Lower 2: -P_{i,j} + uj*p_i + ui*p_j <= ui*uj
                r4: dict[int, float] = {v: -w for v, w in p0_entries[i][j]}
                r4[pi] = r4.get(pi, 0.0) + uj
                r4[pj] = r4.get(pj, 0.0) + ui
                m_ub.append(r4)
                m_rhs.append(ui * uj + 1e-11)
        return m_ub, m_rhs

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

    total_cuts = 0
    for rnd in range(tighten_p_rounds):
        m_ub, m_rhs = add_mccormick_rows(p_lo, p_hi)
        cur_ub_rows = ub_rows + m_ub
        cur_ub_rhs = ub_rhs + m_rhs

        for it in range(1, max_iters + 1):
            a_ub = to_csc(cur_ub_rows)
            b_ub_arr = np.array(cur_ub_rhs, dtype=np.float64)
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
                return {
                    "n": n,
                    "d": d,
                    "feasible": False,
                    "round": rnd + 1,
                    "iter": it,
                    "cuts": total_cuts,
                    "reason": "INFEASIBLE_FULL_TERWILLIGER_SDP",
                }
            x = res.x
            worst_eig = 0.0
            added = 0

            # PSD cuts on M^(r) (1 <= r <= d)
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
                            cur_ub_rows.append(cut)
                            cur_ub_rhs.append(0.0)
                            added += 1
                            total_cuts += 1

            # Schur S_0 >= 0
            s0 = np.zeros((n + 2, n + 2), dtype=np.float64)
            s0[0, 0] = 1.0
            for i in range(n + 1):
                s0[0, i + 1] = s0[i + 1, 0] = float(x[vid(i, i, i)])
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
                        cur_ub_rows.append(cut0)
                        cur_ub_rhs.append(v0 * v0)
                        added += 1
                        total_cuts += 1

            if added == 0:
                break

        # Tighten p_lo, p_hi bounds (OBBT: optimization-based bound tightening!)
        if rnd + 1 < tighten_p_rounds and fix_p is None:
            a_ub = to_csc(cur_ub_rows)
            b_ub_arr = np.array(cur_ub_rhs, dtype=np.float64)
            new_lo = list(p_lo)
            new_hi = list(p_hi)
            for k in range(2, n + 1):
                c_vec = np.zeros(num_vars)
                c_vec[vid(k, k, k)] = 1.0
                r_min = linprog(c=c_vec, A_ub=a_ub, b_ub=b_ub_arr, A_eq=a_eq, b_eq=b_eq_arr, bounds=bounds, method="highs")
                r_max = linprog(c=-c_vec, A_ub=a_ub, b_ub=b_ub_arr, A_eq=a_eq, b_eq=b_eq_arr, bounds=bounds, method="highs")
                if not r_min.success or not r_max.success:
                    return {
                        "n": n,
                        "d": d,
                        "feasible": False,
                        "round": rnd + 1,
                        "cuts": total_cuts,
                        "reason": "INFEASIBLE_DURING_OBBT",
                    }
                new_lo[k] = max(p_lo[k], float(r_min.fun))
                new_hi[k] = min(p_hi[k], float(-r_max.fun))
            p_lo, p_hi = new_lo, new_hi

    return {
        "n": n,
        "d": d,
        "feasible": True,
        "cuts": total_cuts,
        "worst_eig": worst_eig,
        "p_ranges": [(round(a, 5), round(b, 5)) for a, b in zip(p_lo, p_hi, strict=True)],
        "p_sample": [round(float(x[vid(k, k, k)]), 5) for k in range(n + 1)],
        "reason": "FEASIBLE",
    }


def main() -> None:
    for n, d in ((6, 3), (9, 4), (10, 4), (13, 5), (14, 5), (15, 5), (20, 6), (21, 6)):
        r = solve_full_terwilliger_sdp(n, d, max_iters=60, tighten_p_rounds=2)
        print(f"(n={n:2d}, d={d}): feasible={str(r['feasible']):5s} cuts={r.get('cuts',0):4d} reason={r['reason']}", flush=True)
        if r["feasible"]:
            print("   p_ranges:", r["p_ranges"], flush=True)


if __name__ == "__main__":
    main()
