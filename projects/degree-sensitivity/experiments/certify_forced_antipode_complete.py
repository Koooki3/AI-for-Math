"""Complete M2 Exact Rational + Integer-PSD Certification of the Forced Antipode Theorem on (14, 5).

Theorem (Forced Antipode for (14, 5)):
  Every Boolean function f: {0, 1}^14 -> {0, 1} with deg_R(f) <= 5, f(0) = 0, and f(e_i) = 1
  for all i in [14] MUST satisfy f(1^{14}) = 1.

This script certifies ALL THREE linear/PSD steps in EXACT zero-float `fractions.Fraction` arithmetic:
  Step 1A: From p(14) = 0 on J=[2,3,4], exact Farkas proves p(2) > 90/91  => S_2 = 91 (p(2) = 1).
  Step 1B: From p(14) = 0 on J=[2,3,4], exact Farkas proves p(13) < 1/14  => S_13 = 0 (p(13) = 0).
  Step 2A: From p(2)=1, p(13)=0, p(14)=0, exact Farkas proves p(3) > 223/364 => S_3 >= 224.
  Step 2B: From p(2)=1, p(13)=0, p(14)=0, exact Farkas proves p(3) < 225/364 => S_3 <= 224.
           Hence S_3 = 224 (p(3) = 8/13) and all 15 layer sums are uniquely fixed (S_4 = 231).
  Step 3:  With exact integer PSD vectors w_t in Z^{15-2k_t} (so w_t^T B_tilde^(k_t) w_t >= 0 is a
           proved SOS inequality), exact Farkas proves:
             m(3, 3, 2) - m(3, 4, 3) < 6161 / 48048,
           forcing:
             sum_{|P|=2} (d_P - 7)(d_P - 8) + 3 * sum_{|Q|=4} (2 f(Q) - q_Q + 2)^2
             = 48048 * (m(3,3,2) - m(3,4,3)) - 6160 < 1,
           hence BOTH integer sums vanish identically -> every 13-vertex link graph G_v is
           triangle-free, induced-2K_2-free, with all degrees in {4, 5}, contradicting our
           Lean-4-verified theorem `no_trifree_2k2free_13_deg45`!
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import (  # noqa: E402
    BinomialTerwilligerModel,
    build_binomial_terwilliger,
    build_terwilliger_btilde_matrix,
)


def exact_rational_btilde_cut(
    model: BinomialTerwilligerModel, k: int, w_int: list[int]
) -> tuple[dict[int, Fraction], Fraction]:
    """Compute EXACT integer/rational linear form for -w^T B_tilde^(k) w <= 0 using integer vector w_int."""
    n = model.n
    m_dim = n - 2 * k
    size = m_dim + 1
    assert len(w_int) == size

    def get_m_exact(i: int, j: int, t: int) -> tuple[dict[int, int], int]:
        if i == 0 or j == 0:
            return ({}, 0)
        if i == 1:
            pv, pc = model.p_form[j]
            return ({col: int(round(v)) for col, v in pv.items()}, int(round(pc)))
        if j == 1:
            pv, pc = model.p_form[i]
            return ({col: int(round(v)) for col, v in pv.items()}, int(round(pc)))
        if i == n and j == n:
            pv, pc = model.p_form[n]
            return ({col: int(round(v)) for col, v in pv.items()}, int(round(pc)))
        hv, hc = model.h_form[(j, t, i - t)] if (j, t, i - t) in model.h_form else model.h_form[(i, t, j - t)]
        return ({col: int(round(v)) for col, v in hv.items()}, int(round(hc)))

    vec: dict[int, int] = {}
    const = 0
    for r in range(size):
        wr = w_int[r]
        if wr == 0:
            continue
        for c_i in range(size):
            wc = w_int[c_i]
            if wc == 0:
                continue
            wrc = wr * wc
            b_lo = max(0, r + c_i - m_dim)
            b_hi = min(r, c_i)
            for b in range(b_lo, b_hi + 1):
                pc = math.comb(m_dim, b) * math.comb(m_dim - b, r - b) * math.comb(m_dim - r, c_i - b)
                for a in range(k + 1):
                    sgn = 1 if ((k - a) & 1) == 0 else -1
                    mult = -wrc * pc * sgn * math.comb(k, a)
                    mv, mc = get_m_exact(k + r, k + c_i, a + b)
                    for col, v in mv.items():
                        vec[col] = vec.get(col, 0) + mult * v
                    const += mult * mc

    vec_clean = {col: Fraction(v) for col, v in vec.items() if v != 0}
    return vec_clean, Fraction(const)


def exact_lp_lower_bound_cert(
    model: BinomialTerwilligerModel,
    target_vec: dict[int, Fraction],
    target_const: Fraction,
    strict_lb: Fraction,
    extra_ub_exact: list[tuple[dict[int, Fraction], Fraction]] | None = None,
    fixed_p_exact: dict[int, Fraction] | None = None,
) -> dict:
    """Solve LP in float, then solve exact dual basis over Q and independently verify in pure Fraction!

    Note: `extra_ub_exact` contains pairs (row_vec, rhs_frac) encoding row_vec^T x <= rhs_frac.
    """
    nvars = model.nvars
    # Build float matrices (replacing any fixed_p rhs with exact Fraction converted to float)
    c_f = np.zeros(nvars, dtype=np.float64)
    for col, qv in target_vec.items():
        c_f[col] = float(qv)

    a_ub_f = model.a_ub
    b_ub_f = model.b_ub
    if extra_ub_exact:
        er, ec, ev, eb = [], [], [], []
        for r_id, (rv, rb) in enumerate(extra_ub_exact):
            mx = max((abs(float(v)) for v in rv.values()), default=1.0)
            for col, qv in rv.items():
                er.append(r_id)
                ec.append(col)
                ev.append(float(qv) / mx)
            eb.append(float(rb) / mx)
        a_ub_f = vstack([a_ub_f, csc_matrix((ev, (er, ec)), shape=(len(eb), nvars))], format="csc")
        b_ub_f = np.concatenate([b_ub_f, np.array(eb, dtype=np.float64)])

    res = linprog(
        c=c_f,
        A_ub=a_ub_f,
        b_ub=b_ub_f,
        A_eq=model.a_eq,
        b_eq=model.b_eq,
        bounds=(None, None),
        method="highs",
    )
    if not res.success:
        return {"ok": False, "reason": f"LP failed status={res.status}"}

    primal_val = float(target_const) + float(res.fun)
    if primal_val <= float(strict_lb):
        return {"ok": False, "reason": f"primal {primal_val} <= {float(strict_lb)}"}

    # Gather exact Fraction rows for all active equality & inequality constraints
    y_eq_raw = res.eqlin.marginals
    y_ub_raw = res.ineqlin.marginals
    act_eq = [i for i, v in enumerate(y_eq_raw) if abs(v) > 1e-11]
    act_ub = [i for i, v in enumerate(y_ub_raw) if v < -1e-11]

    a_eq_csr = model.a_eq.tocsr()
    a_ub_orig_csr = model.a_ub.tocsr()
    n_orig_ub = model.a_ub.shape[0]

    # Reconstruct exact b_eq (handling fixed_p fractions like 8/13!)
    b_eq_exact: list[Fraction] = []
    # Note: in build_binomial_terwilliger, fixed_p rows are the LAST len(fixed_p) rows of a_eq!
    n_eq_total = model.a_eq.shape[0]
    n_fixed = len(fixed_p_exact) if fixed_p_exact else 0
    fixed_keys = list(fixed_p_exact.keys()) if fixed_p_exact else []
    for i in range(n_eq_total):
        if i >= n_eq_total - n_fixed:
            k_fix = fixed_keys[i - (n_eq_total - n_fixed)]
            # rhs = fixed_p[k_fix] - k_fix (since p(k) = k + sum C(k,r) u_r)
            b_eq_exact.append(fixed_p_exact[k_fix] - Fraction(k_fix))
        else:
            b_eq_exact.append(Fraction(int(round(float(model.b_eq[i])))))

    # Collect exact rows (dict[int, Fraction], rhs: Fraction, is_ub: bool, float_row: np.ndarray)
    cand_rows: list[tuple[dict[int, Fraction], Fraction, bool, np.ndarray]] = []
    for i in act_eq:
        row_arr = a_eq_csr.getrow(i).toarray().ravel()
        r_dict = {col: Fraction(int(round(row_arr[col]))) for col in np.nonzero(row_arr)[0]}
        cand_rows.append((r_dict, b_eq_exact[i], False, row_arr))
    for i in act_ub:
        if i < n_orig_ub:
            row_arr = a_ub_orig_csr.getrow(i).toarray().ravel()
            r_dict = {col: Fraction(-int(round(row_arr[col]))) for col in np.nonzero(row_arr)[0]}
            rhs_q = Fraction(-int(round(float(model.b_ub[i]))))
            cand_rows.append((r_dict, rhs_q, True, -row_arr))
        else:
            ex_idx = i - n_orig_ub
            rv, rb = extra_ub_exact[ex_idx]
            r_dict = {col: -qv for col, qv in rv.items()}
            row_arr = np.zeros(nvars, dtype=np.float64)
            for col, qv in r_dict.items():
                row_arr[col] = float(qv)
            # Normalize float row only for QR pivoting
            mx = max(1.0, float(np.max(np.abs(row_arr))))
            cand_rows.append((r_dict, -rb, True, row_arr / mx))

    # Pick linearly independent basis of active rows via pivoted QR
    mat_f = np.array([cr[3] for cr in cand_rows], dtype=np.float64)
    _, R_qr, piv = qr(mat_f.T, pivoting=True)
    diag = np.abs(np.diag(R_qr))
    rank = int(np.sum(diag > 1e-10 * (diag[0] if len(diag) else 1.0)))
    chosen = list(piv[:rank])

    # Solve exact rational system M^T y = c_target over Q using sympy!
    def to_sp(q: Fraction) -> sp.Rational:
        return sp.Rational(q.numerator, q.denominator)

    mt_entries = {}
    for ci, orig_i in enumerate(chosen):
        for col, qv in cand_rows[orig_i][0].items():
            mt_entries[(col, ci)] = to_sp(qv)
    mt_sp = sp.SparseMatrix(nvars, len(chosen), mt_entries)
    rhs_sp = sp.Matrix(nvars, 1, lambda r, _: to_sp(target_vec.get(r, Fraction(0))))

    sol, params = mt_sp.gauss_jordan_solve(rhs_sp)
    if params:
        sol = sol.subs({p: 0 for p in params})

    # Independent ZERO-FLOAT verification in pure Python `fractions.Fraction`!
    y_exact: list[Fraction] = []
    recon = [Fraction(0)] * nvars
    proven_lb = target_const
    for ci, orig_i in enumerate(chosen):
        val_sp = sol[ci, 0]
        yf = Fraction(int(val_sp.p), int(val_sp.q))
        r_dict, rhs_q, is_ub, _ = cand_rows[orig_i]
        if is_ub and yf < 0:
            return {"ok": False, "reason": f"negative dual multiplier {yf} on inequality {orig_i}"}
        y_exact.append(yf)
        for col, qv in r_dict.items():
            recon[col] += yf * qv
        proven_lb += yf * rhs_q

    for col in range(nvars):
        if recon[col] != target_vec.get(col, Fraction(0)):
            return {"ok": False, "reason": f"dual residual mismatch at var {col}"}

    return {
        "ok": bool(proven_lb > strict_lb),
        "proven_lb_str": str(proven_lb),
        "proven_lb_float": float(proven_lb),
        "strict_lb_str": str(strict_lb),
        "gap_str": str(proven_lb - strict_lb),
        "nnz_multipliers": sum(1 for y in y_exact if y != 0),
        "num_psd_cuts_used": sum(1 for ci, oi in enumerate(chosen) if cand_rows[oi][2] and y_exact[ci] != 0 and oi >= len(act_eq) + sum(1 for idx in act_ub if idx < n_orig_ub)),
    }


def main() -> int:
    t0 = time.perf_counter()
    report: dict = {}

    # --- Steps 1A & 1B: p(14) = 0 on J = [2, 3, 4] ---
    m1 = build_binomial_terwilliger(14, 5, j_slices=[2, 3, 4], fixed_p={14: 0.0})
    c1a = exact_lp_lower_bound_cert(
        m1,
        {col: Fraction(int(round(v))) for col, v in m1.p_form[2][0].items()},
        Fraction(int(round(m1.p_form[2][1]))),
        Fraction(90, 91),
        fixed_p_exact={14: Fraction(0)},
    )
    print(f"Step 1A (p(14)=0 => p(2) > 90/91 => S_2=91):  ok={c1a['ok']} lb={c1a.get('proven_lb_str')} nnz={c1a.get('nnz_multipliers')}")
    c1b = exact_lp_lower_bound_cert(
        m1,
        {col: Fraction(-int(round(v))) for col, v in m1.p_form[13][0].items()},
        Fraction(-int(round(m1.p_form[13][1]))),
        Fraction(-1, 14),
        fixed_p_exact={14: Fraction(0)},
    )
    print(f"Step 1B (p(14)=0 => p(13) < 1/14 => S_13=0):  ok={c1b['ok']} lb={c1b.get('proven_lb_str')} nnz={c1b.get('nnz_multipliers')}")
    report["step1a_S2_eq_91"] = c1a
    report["step1b_S13_eq_0"] = c1b

    # --- Steps 2A & 2B: p(2)=1, p(13)=0, p(14)=0 => S_3 = 224 (p(3) = 8/13) ---
    # Find smallest J where S_3 is pinned strictly inside (223, 225)
    m2 = build_binomial_terwilliger(14, 5, j_slices=[2, 3, 4, 5, 6, 7], fixed_p={2: 1.0, 13: 0.0, 14: 0.0})
    c2a = exact_lp_lower_bound_cert(
        m2,
        {col: Fraction(int(round(v))) for col, v in m2.p_form[3][0].items()},
        Fraction(int(round(m2.p_form[3][1]))),
        Fraction(223, 364),
        fixed_p_exact={2: Fraction(1), 13: Fraction(0), 14: Fraction(0)},
    )
    c2b = exact_lp_lower_bound_cert(
        m2,
        {col: Fraction(-int(round(v))) for col, v in m2.p_form[3][0].items()},
        Fraction(-int(round(m2.p_form[3][1]))),
        Fraction(-225, 364),
        fixed_p_exact={2: Fraction(1), 13: Fraction(0), 14: Fraction(0)},
    )
    print(f"Step 2A (=> p(3) > 223/364 => S_3>=224):      ok={c2a['ok']} lb={c2a.get('proven_lb_str')} nnz={c2a.get('nnz_multipliers')}")
    print(f"Step 2B (=> -p(3) > -225/364 => S_3<=224):    ok={c2b['ok']} lb={c2b.get('proven_lb_str')} nnz={c2b.get('nnz_multipliers')}")
    report["step2a_S3_ge_224"] = c2a
    report["step2b_S3_le_224"] = c2b

    # --- Step 3: Exact Integer-Vector PSD + Rational Farkas proving m(3,3,2) - m(3,4,3) < 6161/48048 ---
    # Target: minimize (m(3,4,3) - m(3,3,2)) > -6161/48048!
    m3 = build_binomial_terwilliger(
        14, 5, j_slices=list(range(2, 14)), fixed_p={2: 1.0, 3: 8.0 / 13.0, 13: 0.0, 14: 0.0}
    )
    v332, c332 = m3.h_form[(3, 2, 1)]
    v343, c343 = m3.h_form[(3, 3, 1)]
    # Objective: m(3,4,3) - m(3,3,2)
    obj_q: dict[int, Fraction] = {}
    for col, val in v343.items():
        obj_q[col] = obj_q.get(col, Fraction(0)) + Fraction(int(round(val)))
    for col, val in v332.items():
        obj_q[col] = obj_q.get(col, Fraction(0)) - Fraction(int(round(val)))
    obj_q = {col: qv for col, qv in obj_q.items() if qv != 0}
    obj_c = Fraction(int(round(c343 - c332)))

    # Collect 8 small-integer PSD cuts by iteratively finding worst eigenvector and rounding to small ints!
    c_f = np.zeros(m3.nvars)
    for col, qv in obj_q.items():
        c_f[col] = float(qv)
    psd_specs: list[tuple[int, list[int]]] = []
    extra_ub_exact: list[tuple[dict[int, Fraction], Fraction]] = []
    extra_ub_float: list[tuple[dict[int, float], float]] = []

    for it in range(12):
        if extra_ub_float:
            er, ec, ev, eb = [], [], [], []
            for r_id, (vv, bb) in enumerate(extra_ub_float):
                for col, val in vv.items():
                    er.append(r_id)
                    ec.append(col)
                    ev.append(val)
                eb.append(bb)
            aub = vstack([m3.a_ub, csc_matrix((ev, (er, ec)), shape=(len(eb), m3.nvars))], format="csc")
            bub = np.concatenate([m3.b_ub, np.array(eb)])
        else:
            aub, bub = m3.a_ub, m3.b_ub
        res = linprog(c_f, A_ub=aub, b_ub=bub, A_eq=m3.a_eq, b_eq=m3.b_eq, bounds=(None, None), method="highs")
        assert res.success
        cur_max_diff = -(float(obj_c) + float(res.fun))
        print(f"  PSD cut iter {it:2d}: max(m332 - m343) = {cur_max_diff:.8f}  (target < {6161/48048:.8f})")
        if cur_max_diff < 6161.0 / 48048.0 - 1e-6:
            break
        best_e, best_k, best_w = 0.0, -1, None
        for k in range(6):
            blk = build_terwilliger_btilde_matrix(m3, res.x, k)
            sc = max(1.0, float(np.max(np.abs(blk))))
            evals, evecs = np.linalg.eigh(blk / sc)
            if evals[0] < best_e:
                best_e, best_k, best_w = float(evals[0]), k, evecs[:, 0]
        # Round eigenvector to small integers (max abs <= 200)!
        mx_w = float(np.max(np.abs(best_w)))
        w_int = [int(round(float(x) / mx_w * 200.0)) for x in best_w]
        psd_specs.append((best_k, w_int))
        cv_q, cc_q = exact_rational_btilde_cut(m3, best_k, w_int)
        # -w^T B w <= 0  <=>  cv_q^T x + cc_q <= 0  <=>  cv_q^T x <= -cc_q
        extra_ub_exact.append((cv_q, -cc_q))
        mx_row = max((abs(float(v)) for v in cv_q.values()), default=1.0)
        extra_ub_float.append(({col: float(v) / mx_row for col, v in cv_q.items()}, float(-cc_q) / mx_row))

    c3 = exact_lp_lower_bound_cert(
        m3,
        obj_q,
        obj_c,
        Fraction(-6161, 48048),
        extra_ub_exact=extra_ub_exact,
        fixed_p_exact={2: Fraction(1), 3: Fraction(8, 13), 13: Fraction(0), 14: Fraction(0)},
    )
    print(
        f"Step 3  (=> m(3,3,2)-m(3,4,3) < 6161/48048):  ok={c3['ok']} "
        f"ub={-Fraction(c3['proven_lb_str']) if c3['ok'] else 'FAIL'} "
        f"({-c3.get('proven_lb_float', 0):.8f} < {6161/48048:.8f}) "
        f"nnz={c3.get('nnz_multipliers')} integer_psd_vectors={len(psd_specs)}"
    )
    report["step3_rigidity_psd"] = {
        **c3,
        "integer_psd_vectors": [{"k": k, "w_int": w} for k, w in psd_specs],
    }
    report["all_steps_m2_exact_certified"] = bool(c1a["ok"] and c1b["ok"] and c2a["ok"] and c2b["ok"] and c3["ok"])
    report["elapsed_sec"] = time.perf_counter() - t0

    out_path = Path(__file__).resolve().parents[1] / "outputs" / "forced-antipode-14-5-m2-certificate.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nALL_STEPS_M2_CERTIFIED = {report['all_steps_m2_exact_certified']} (in {report['elapsed_sec']:.2f}s)")
    print(f"Saved certificate summary to {out_path}")
    return 0 if report["all_steps_m2_exact_certified"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
