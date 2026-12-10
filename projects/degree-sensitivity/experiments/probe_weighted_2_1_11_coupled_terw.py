"""Coupled (F_0, F_1) 11-Variable Terwilliger LP for `w = (2, 1^11), D = 5` (unique remaining
non-trivial weighted-composition candidate for `(14, 5)`!).

A Boolean function F(x_1, y) on {0,1} x {0,1}^11 has weighted degree <= 5 under w=(2, 1^11)
and full sensitivity at 0 (F(0)=0, F(e_i)=1 for all i=1..12) iff:
  F_0(y) = F(0, y) : {0,1}^11 -> {0,1}, deg(F_0) <= 5, F_0(0)=0, F_0(e_j)=1 (j=1..11),
  F_1(y) = F(1, y) : {0,1}^11 -> {0,1}, deg(F_1) <= 5, F_1(0)=1,
  deg(F_1 - F_0) <= 3!!

Note: Wait! When substituting g_1 = NAE_3 (s=3, d=2, g_1(0)=0, g_1(e_a)=1) into x_1, we only
need F(0, 0)=0, F(1, 0)=1, F(0, e_j)=1 (j=1..11)! So F_0(0)=0, F_0(e_j)=1, F_1(0)=1 are
the EXACT necessary & sufficient sensitivity constraints at 0!

Because deg(F_1 - F_0) <= 3:
  1. On univariate layer averages p_0(k), p_1(k):
       p_0(k) = sum_{r=0}^5 u0_r C(k, r)
       p_1(k) - p_0(k) = sum_{r=0}^3 du_r C(k, r)   (so u1_4 = u0_4, u1_5 = u0_5!)
  2. On bivariate pair correlations h^{(00)}, h^{(11)}, h^{(01)}, h^{(10)} on {0,1}^11:
       For EVERY j in 0..11 and EVERY r + s in {4, 5}:
         c10[j, r, s] == c00[j, r, s]   AND   c11[j, r, s] == c01[j, r, s]!!
       (BOTH degree-4 AND degree-5 terms cancel in F_1 - F_0!!)
  3. PLUS exact symmetry h00_j(t, i-t) = h00_i(t, j-t), h11_j(t, i-t) = h11_i(t, j-t),
     h01_j(t, i-t) = h10_i(t, j-t),
  4. PLUS all Frechet / 3-variable triangle inequalities!

Let's check if this LP is INFEASIBLE (complete no-go!) or FEASIBLE (exact bounds on S0, S1)!
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph" / "weighted_2_1_11_coupled_lp.json"


def build_and_solve_w2_1_11(j_slices: list[int] | None = None, extra_eqs=None) -> dict:
    n = 11
    d = 5
    d_diff = 3
    if j_slices is None:
        j_slices = list(range(1, 11))

    # Univariate variables:
    # u0[r] for r=0..5, u1[r] for r=0..3 (and u1[4]=u0[4], u1[5]=u0[5]!)
    u_idx: dict[tuple[str, int], int] = {}
    nxt = 0
    for r in range(d + 1):
        u_idx[("0", r)] = nxt
        nxt += 1
    for r in range(d_diff + 1):
        u_idx[("1", r)] = nxt
        nxt += 1
    for r in range(d_diff + 1, d + 1):
        u_idx[("1", r)] = u_idx[("0", r)]

    # Bivariate variables:
    # For r + s > 3 (i.e. r+s in {4, 5}): c10 == c00 and c11 == c01!
    c_idx: dict[tuple[str, int, int, int], int] = {}
    for j in j_slices:
        for r in range(d + 1):
            for s in range(d + 1 - r):
                if r + s > d_diff:
                    ia = nxt
                    nxt += 1
                    ib = nxt
                    nxt += 1
                    c_idx[("00", j, r, s)] = ia
                    c_idx[("10", j, r, s)] = ia
                    c_idx[("01", j, r, s)] = ib
                    c_idx[("11", j, r, s)] = ib
                else:
                    for fam in ("00", "11", "01", "10"):
                        c_idx[(fam, j, r, s)] = nxt
                        nxt += 1
    nvars = nxt

    def eval_p(which: str, k: int) -> dict[int, float]:
        out: dict[int, float] = {}
        for r in range(min(d, k) + 1):
            v = math.comb(k, r)
            if v:
                col = u_idx[(which, r)]
                out[col] = out.get(col, 0.0) + float(v)
        return out

    def eval_h(fam: str, j: int, a: int, b: int) -> dict[int, float]:
        out: dict[int, float] = {}
        for r in range(min(d, j, a) + 1):
            ca = math.comb(a, r)
            if not ca:
                continue
            for s in range(min(d - r, n - j, b) + 1):
                cb = math.comb(b, s)
                if cb:
                    col = c_idx[(fam, j, r, s)]
                    out[col] = out.get(col, 0.0) + float(ca * cb)
        return out

    def lin_comb(*terms: tuple[dict[int, float], float]) -> dict[int, float]:
        out: dict[int, float] = {}
        for d_in, sc in terms:
            for col, v in d_in.items():
                nv = out.get(col, 0.0) + sc * v
                if abs(nv) < 1e-15:
                    out.pop(col, None)
                else:
                    out[col] = nv
        return out

    eq_rows, eq_cols, eq_vals, b_eq = [], [], [], []
    ub_rows, ub_cols, ub_vals, b_ub = [], [], [], []
    neq = 0
    nub = 0

    def add_eq(rd: dict[int, float], rhs: float):
        nonlocal neq
        mx = max((abs(v) for v in rd.values()), default=1.0)
        if mx == 0:
            return
        for col, v in rd.items():
            eq_rows.append(neq)
            eq_cols.append(col)
            eq_vals.append(v / mx)
        b_eq.append(rhs / mx)
        neq += 1

    def add_ub(rd: dict[int, float], rhs: float):
        nonlocal nub
        mx = max((abs(v) for v in rd.values()), default=1.0)
        if mx == 0:
            return
        for col, v in rd.items():
            ub_rows.append(nub)
            ub_cols.append(col)
            ub_vals.append(v / mx)
        b_ub.append(rhs / mx)
        nub += 1

    # Boundary values: F0(0)=0, F0(e_j)=1, F1(0)=1
    add_eq(eval_p("0", 0), 0.0)
    add_eq(eval_p("0", 1), 1.0)
    add_eq(eval_p("1", 0), 1.0)

    # Box bounds 0 <= p0(k), p1(k) <= 1
    for k in range(n + 1):
        for w in ("0", "1"):
            pk = eval_p(w, k)
            add_ub(pk, 1.0)
            add_ub(lin_comb((pk, -1.0)), 0.0)

    # Slice equalities & inequalities
    for j in j_slices:
        p0j = eval_p("0", j)
        p1j = eval_p("1", j)
        # Diagonal: h00(j,j,0) = p0(j), h11(j,j,0) = p1(j)
        add_eq(lin_comb((eval_h("00", j, j, 0), 1.0), (p0j, -1.0)), 0.0)
        add_eq(lin_comb((eval_h("11", j, j, 0), 1.0), (p1j, -1.0)), 0.0)
        # F0(0)=0 => h00(j,0,0)=0, h01(j,0,0)=0
        add_eq(eval_h("00", j, 0, 0), 0.0)
        add_eq(eval_h("01", j, 0, 0), 0.0)
        # F1(0)=1 => h11(j,0,0)=p1(j), h10(j,0,0)=p0(j)
        add_eq(lin_comb((eval_h("11", j, 0, 0), 1.0), (p1j, -1.0)), 0.0)
        add_eq(lin_comb((eval_h("10", j, 0, 0), 1.0), (p0j, -1.0)), 0.0)
        # F0(e_i)=1 => h00(j,1,0)=p0(j), h00(j,0,1)=p0(j), h01(j,1,0)=p1(j), h01(j,0,1)=p1(j)
        if j >= 1:
            add_eq(lin_comb((eval_h("00", j, 1, 0), 1.0), (p0j, -1.0)), 0.0)
            add_eq(lin_comb((eval_h("01", j, 1, 0), 1.0), (p1j, -1.0)), 0.0)
        if j + 1 <= n:
            add_eq(lin_comb((eval_h("00", j, 0, 1), 1.0), (p0j, -1.0)), 0.0)
            add_eq(lin_comb((eval_h("01", j, 0, 1), 1.0), (p1j, -1.0)), 0.0)

        # Box / Frechet on all (a, b)
        for a in range(j + 1):
            for b in range(n - j + 1):
                i = a + b
                for fam, wa, wb in (("00", "0", "0"), ("11", "1", "1"), ("01", "0", "1"), ("10", "1", "0")):
                    h = eval_h(fam, j, a, b)
                    pai = eval_p(wa, i)
                    pbj = eval_p(wb, j)
                    add_ub(lin_comb((h, -1.0)), 0.0)  # h >= 0
                    add_ub(lin_comb((h, 1.0), (pai, -1.0)), 0.0)  # h <= pa(i)
                    add_ub(lin_comb((h, 1.0), (pbj, -1.0)), 0.0)  # h <= pb(j)
                    add_ub(lin_comb((pai, 1.0), (pbj, 1.0), (h, -1.0)), 1.0)  # pa(i)+pb(j)-h <= 1

    # Cross-slice symmetry
    for idx_a, i in enumerate(j_slices):
        for idx_b in range(idx_a, len(j_slices)):
            j = j_slices[idx_b]
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                if i < j:
                    for fam in ("00", "11"):
                        add_eq(lin_comb((eval_h(fam, j, t, i - t), 1.0), (eval_h(fam, i, t, j - t), -1.0)), 0.0)
                add_eq(lin_comb((eval_h("01", j, t, i - t), 1.0), (eval_h("10", i, t, j - t), -1.0)), 0.0)
                if i < j:
                    add_eq(lin_comb((eval_h("01", i, t, j - t), 1.0), (eval_h("10", j, t, i - t), -1.0)), 0.0)

    # 3-var triangle inequalities coupling (F1 - F0) to overlap h01(i, i, 0)!
    for j in j_slices:
        for i in j_slices:
            diag_i = eval_h("01", i, i, 0)
            p0i = eval_p("0", i)
            p1i = eval_p("1", i)
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                h00 = eval_h("00", j, t, i - t)
                h10 = eval_h("10", j, t, i - t)
                h01 = eval_h("01", j, t, i - t)
                h11 = eval_h("11", j, t, i - t)
                add_ub(lin_comb((h00, 1.0), (h10, -1.0), (diag_i, 1.0), (p0i, -1.0)), 0.0)
                add_ub(lin_comb((h10, 1.0), (h00, -1.0), (diag_i, 1.0), (p1i, -1.0)), 0.0)
                add_ub(lin_comb((h01, 1.0), (h11, -1.0), (diag_i, 1.0), (p0i, -1.0)), 0.0)
                add_ub(lin_comb((h11, 1.0), (h01, -1.0), (diag_i, 1.0), (p1i, -1.0)), 0.0)

    if extra_eqs:
        for rd, rhs in extra_eqs(eval_p, eval_h):
            add_eq(rd, rhs)

    A_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(neq, nvars))
    A_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(nub, nvars))
    res = linprog(
        c=np.zeros(nvars),
        A_ub=A_ub,
        b_ub=np.array(b_ub, dtype=np.float64),
        A_eq=A_eq,
        b_eq=np.array(b_eq, dtype=np.float64),
        bounds=(None, None),
        method="highs",
    )
    out = {
        "feasible": bool(res.success),
        "status": int(res.status),
        "nvars": nvars,
        "neq": neq,
        "nub": nub,
    }
    if res.success:
        x = res.x
        p0_vals = [sum(v * x[c] for c, v in eval_p("0", k).items()) for k in range(n + 1)]
        p1_vals = [sum(v * x[c] for c, v in eval_p("1", k).items()) for k in range(n + 1)]
        out["sample_S0"] = [round(p0_vals[k] * math.comb(n, k), 3) for k in range(n + 1)]
        out["sample_S1"] = [round(p1_vals[k] * math.comb(n, k), 3) for k in range(n + 1)]
        # Also get tight min/max on S0[2], S1[1], S0[11], S1[11]!
        bounds_info = {}
        for name, which, k in [("S0_2", "0", 2), ("S1_1", "1", 1), ("S0_11", "0", 11), ("S1_11", "1", 11)]:
            pk = eval_p(which, k)
            c_vec = np.zeros(nvars)
            for col, v in pk.items():
                c_vec[col] = v
            rmin = linprog(c=c_vec, A_ub=A_ub, b_ub=np.array(b_ub), A_eq=A_eq, b_eq=np.array(b_eq), bounds=(None, None), method="highs")
            rmax = linprog(c=-c_vec, A_ub=A_ub, b_ub=np.array(b_ub), A_eq=A_eq, b_eq=np.array(b_eq), bounds=(None, None), method="highs")
            comb_nk = math.comb(n, k)
            bounds_info[name] = [
                round(float(rmin.fun) * comb_nk, 4) if rmin.success else None,
                round(float(-rmax.fun) * comb_nk, 4) if rmax.success else None,
            ]
        out["bounds"] = bounds_info
    return out


def main() -> int:
    t0 = time.perf_counter()
    res = build_and_solve_w2_1_11()
    res["elapsed_sec"] = round(time.perf_counter() - t0, 3)
    print(json.dumps(res, indent=2), flush=True)
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(res, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
