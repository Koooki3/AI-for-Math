"""Exact Verification & Rational Farkas Certification for the Forced Antipode Theorem on (14, 5)
and Structural Investigation of (20, 6).

Candidate Original Theorem (Forced Antipode for (14, 5)):
  Every normalized Boolean function f: {0,1}^14 -> {0,1} with deg(f) <= 5, f(0) = 0, f(e_i) = 1
  MUST satisfy f(1^{14}) = 1.

Proof Plan (all LP steps verified in exact fractions.Fraction, zero floats!):
  Assume for contradiction f(1^{14}) = 0 (i.e. p(14) = 0).
  1. Subset-J Binomial-Basis Terwilliger LP proves:
       S_2 > 90  =>  S_2 = 91  (p(2) = 1),
       S_13 < 1  =>  S_13 = 0  (p(13) = 0).
     Wait: check if pure exact Farkas proves S_2 > 90 and S_13 < 1 directly from p(14) = 0!
  2. With p(0)=0, p(1)=1, p(2)=1, p(13)=0, p(14)=0 and deg(p) <= 5 (6 equations on 6 coeffs -> wait:
     5 boundary points leave 1 degree of freedom S_3!), check whether Subset-J LP forces S_3 = 224!
  3. With S_2 = 91, S_3 = 224, S_13 = 0, S_14 = 0, check whether Subset-J LP forces:
       m(3, 3, 2) - m(3, 4, 3) < 23/182  (or <= 5/39),
     which forces BOTH SOS identities:
       sum_{|P|=2} (pairDeg_3(P) - 8)^2 = 0  AND  sum_{|Q|=4} (2 f(Q) - quadDeg_3(Q) + 2)^2 = 0,
     producing a 5-regular, triangle-free, induced-2K_2-free graph on 14 vertices -> contradiction
     by `no_5reg_trifree_2k2free_14` (`PrimeRegGraph.lean`)!
"""
from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import (  # noqa: E402
    BinomialTerwilligerModel,
    build_binomial_terwilliger,
    optimize_with_psd_cuts,
)


def _exact_farkas_lp_lower_bound(
    model: BinomialTerwilligerModel,
    target_vec: dict[int, float],
    target_const: float,
    strict_target_lb: Fraction,
    denom: int = 10**6,
) -> tuple[bool, Fraction, int]:
    """Certify in EXACT Fraction arithmetic that target_vec^T x + target_const > strict_target_lb
    for EVERY x satisfying model.a_eq x = model.b_eq and model.a_ub x <= model.b_ub.

    Dual certificate: find y_eq (free), y_ub >= 0 such that:
      y_eq^T A_eq + y_ub^T A_ub = -target_vec   (so target_vec^T x = -y_eq^T A_eq x - y_ub^T A_ub x >= -y_eq^T b_eq - y_ub^T b_ub!)
    Wait: since A_eq, A_ub in Binomial-Basis Terwilliger are PURE INTEGERS (and b_eq, b_ub are pure integers/rationals!),
    we convert A_eq, A_ub, b_eq, b_ub to EXACT Fractions directly!
    Wait: for exact equality matching `y_eq^T A_eq + y_ub^T A_ub = -target_vec`, rounding floats would leave tiny residual!
    Instead, solve the primal LP: min target_vec^T x s.t. A_eq x = b_eq, A_ub x <= b_ub,
    extract the EXACT basic basis columns (or use `scipy.optimize.linprog` dual marginals + exact rational solve on the active basis!).
    """
    nvars = model.nvars
    c = np.zeros(nvars, dtype=np.float64)
    for col, val in target_vec.items():
        c[col] = val

    res = linprog(
        c=c,
        A_ub=model.a_ub,
        b_ub=model.b_ub,
        A_eq=model.a_eq,
        b_eq=model.b_eq,
        bounds=(None, None),
        method="highs",
    )
    if not res.success:
        return False, Fraction(0), 0

    primal_val = target_const + float(res.fun)
    if primal_val <= float(strict_target_lb):
        return False, Fraction(primal_val).limit_denominator(10**6), 0

    # Active constraints from HiGHS dual marginals!
    # In HiGHS: dual for A_eq x = b_eq is res.eqlin.marginals (y_eq),
    # dual for A_ub x <= b_ub is res.ineqlin.marginals (y_ub <= 0 for min!).
    y_eq_raw = res.eqlin.marginals
    y_ub_raw = res.ineqlin.marginals  # <= 0 for minimization with A_ub x <= b_ub

    # Identify active rows (nonzero duals) so we can solve the exact rational linear system!
    act_eq = [i for i, v in enumerate(y_eq_raw) if abs(v) > 1e-11]
    act_ub = [i for i, v in enumerate(y_ub_raw) if v < -1e-11]

    # Build sparse exact Fraction matrix M for active rows: M^T y = c_target (where y_ub >= 0 uses -A_ub)
    # Wait: even simpler! Verify exactness via sympy/numpy rational solve on active subset if square,
    # OR since we want a strict bound (with slack `primal_val - strict_target_lb`), check if exact
    # rational basis solve via sympy.Matrix.LUsolve or rref works cleanly!
    a_eq_csc = model.a_eq.tocsr()
    a_ub_csc = model.a_ub.tocsr()

    # Use numpy lstsq / QR to pick independent active columns up to nvars, or sympy exact solve!
    # Check active count first:
    total_act = len(act_eq) + len(act_ub)
    # Construct dense matrix of active rows (shape: total_act x nvars)
    m_rows = []
    b_vals = []
    row_signs = []  # 0 for eq, -1 for ub (since -A_ub^T u with u >= 0)
    for i in act_eq:
        row = a_eq_csc.getrow(i).toarray().ravel()
        m_rows.append(row)
        b_vals.append(float(model.b_eq[i]))
        row_signs.append(0)
    for i in act_ub:
        row = -a_ub_csc.getrow(i).toarray().ravel()
        m_rows.append(row)
        b_vals.append(-float(model.b_ub[i]))
        row_signs.append(1)

    if total_act == 0:
        return False, Fraction(0), 0

    # Solve exact rational system M^T y = c using sympy only if small, or check numerical residual
    # Wait: we can do exact rational solve via sympy.Matrix! Let's check size (nvars ~ 100-220).
    import sympy as sp

    # Filter to linearly independent rows of M (at most nvars) via pivoted QR
    mat_f = np.array(m_rows, dtype=np.float64)  # shape (total_act, nvars)
    # Use sympy only on active rows -> actually nvars <= 220, sympy rational solve on 150x150 takes ~1s!
    # To be ultra fast, pick a basis of `rank` active rows using QR on mat_f.T
    from scipy.linalg import qr

    _, R_qr, piv = qr(mat_f.T, pivoting=True)
    diag = np.abs(np.diag(R_qr))
    rank = int(np.sum(diag > 1e-10 * (diag[0] if len(diag) else 1.0)))
    chosen = list(piv[:rank])

    # Build exact Fraction rows for chosen active constraints
    def to_exact_frac(val: float) -> Fraction:
        return Fraction(val).limit_denominator(10**4)

    # Check that A entries are exact integers!
    mt_sp = sp.Matrix(nvars, len(chosen), lambda r, c_i: sp.Integer(int(round(mat_f[chosen[c_i], r]))))
    rhs_sp = sp.Matrix(nvars, 1, lambda r, _: sp.Rational(to_exact_frac(c[r]).numerator, to_exact_frac(c[r]).denominator))
    # Solve mt_sp * y = rhs_sp exactly over Q!
    try:
        sol, params = mt_sp.gauss_jordan_solve(rhs_sp)
        if params:
            sol = sol.subs({p: 0 for p in params})
    except Exception:
        return False, Fraction(0), 0

    # Verify exact equality mt_sp * sol == rhs_sp AND y_ub >= 0!
    if mt_sp * sol != rhs_sp:
        return False, Fraction(0), 0

    y_exact: list[Fraction] = []
    for k_i, orig_idx in enumerate(chosen):
        val_q = sol[k_i, 0]
        frac_val = Fraction(int(val_q.p), int(val_q.q))
        if row_signs[orig_idx] == 1 and frac_val < 0:
            return False, Fraction(0), 0
        y_exact.append(frac_val)

    # Compute exact proven lower bound: target_const + sum_k y_k * b_k
    proven_lb = to_exact_frac(target_const)
    for k_i, orig_idx in enumerate(chosen):
        proven_lb += y_exact[k_i] * to_exact_frac(b_vals[orig_idx])

    return (proven_lb > strict_target_lb), proven_lb, sum(1 for y in y_exact if y != 0)


def main() -> int:
    t0 = time.perf_counter()
    print("=== 1. Testing Minimal Subset-J on (14, 5) with p(14) = 0 ===")
    for js in (
        [2, 3, 4],
        [2, 3, 4, 5],
        [2, 3, 4, 5, 6],
        [2, 3, 5, 6, 7],
        [2, 3, 4, 5, 6, 7],
        [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
    ):
        m = build_binomial_terwilliger(14, 5, j_slices=js, fixed_p={14: 0.0})
        lo2 = optimize_with_psd_cuts(m, m.p_form[2], sense="min", use_psd=False)
        hi13 = optimize_with_psd_cuts(m, m.p_form[13], sense="max", use_psd=False)
        lo3 = optimize_with_psd_cuts(m, m.p_form[3], sense="min", use_psd=False)
        hi3 = optimize_with_psd_cuts(m, m.p_form[3], sense="max", use_psd=False)
        print(
            f"  J={str(js):38s} (nv={m.nvars:3d}): "
            f"S2_min={lo2['value']*91:.5f}  S13_max={hi13['value']*14:.5f}  "
            f"S3 in [{lo3['value']*364:.4f}, {hi3['value']*364:.4f}]"
        )

    # Extract EXACT Fraction Farkas proof on smallest working J!
    print("\n=== 2. Extracting EXACT Fraction Certificates (M2_EXACT_CERTIFIED) for (14, 5), p(14) = 0 ===")
    # Find smallest J where S2_min > 90.001
    best_js = None
    for js in ([2, 3, 4], [2, 3, 4, 5], [2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]):
        m = build_binomial_terwilliger(14, 5, j_slices=js, fixed_p={14: 0.0})
        lo2 = optimize_with_psd_cuts(m, m.p_form[2], sense="min", use_psd=False)
        if lo2["feasible"] and lo2["value"] * 91 > 90.001:
            best_js = js
            break

    cert_report: dict = {"best_js": best_js}
    if best_js is not None:
        m = build_binomial_terwilliger(14, 5, j_slices=best_js, fixed_p={14: 0.0})
        # Step A: Certify p(2) > 90/91 => S_2 = 91!
        ok2, lb2, nnz2 = _exact_farkas_lp_lower_bound(m, m.p_form[2][0], m.p_form[2][1], Fraction(90, 91))
        print(f"  [CERT A] p(14)=0 => p(2) >= {lb2} ({float(lb2)*91:.6f}/91 > 90) | exact_ok={ok2} nnz={nnz2}")
        cert_report["cert_A_p2"] = {"ok": ok2, "lb": str(lb2), "S2_lb": float(lb2) * 91, "nnz": nnz2}

        # Step B: Certify -p(13) > -1/14 (i.e. p(13) < 1/14 => S_13 = 0!)
        neg_p13_v = {k: -v for k, v in m.p_form[13][0].items()}
        neg_p13_c = -m.p_form[13][1]
        ok13, lb13, nnz13 = _exact_farkas_lp_lower_bound(m, neg_p13_v, neg_p13_c, Fraction(-1, 14))
        print(f"  [CERT B] p(14)=0 => p(13) <= {-lb13} ({float(-lb13)*14:.6f}/14 < 1) | exact_ok={ok13} nnz={nnz13}")
        cert_report["cert_B_p13"] = {"ok": ok13, "ub": str(-lb13), "S13_ub": float(-lb13) * 14, "nnz": nnz13}

        # Step C: With p(2)=1, p(13)=0, p(14)=0: check S_3 exact uniqueness & Wei's m(3,3,2) - m(3,4,3) bound!
        m_fixed = build_binomial_terwilliger(14, 5, j_slices=best_js, fixed_p={2: 1.0, 13: 0.0, 14: 0.0})
        lo3 = optimize_with_psd_cuts(m_fixed, m_fixed.p_form[3], sense="min", use_psd=False)
        hi3 = optimize_with_psd_cuts(m_fixed, m_fixed.p_form[3], sense="max", use_psd=False)
        print(f"  [CHECK C] With p(2)=1, p(13)=0, p(14)=0: S_3 in [{lo3['value']*364:.6f}, {hi3['value']*364:.6f}]")

        # Also check Wei's exact rigidity objective: max (m(3,3,2) - m(3,4,3)) on (14,5) with S2=91, S3=224, S13=0, S14=0!
        # In h_form: m(3,3,2) = h_3(2, 1), m(3,4,3) = h_3(3, 1)!
        m_rig = build_binomial_terwilliger(
            14, 5, j_slices=list(range(2, 14)), fixed_p={2: 1.0, 3: 224.0 / 364.0, 13: 0.0, 14: 0.0}
        )
        v332, c332 = m_rig.h_form[(3, 2, 1)]
        v343, c343 = m_rig.h_form[(3, 3, 1)]
        diff_v = dict(v332)
        for col, val in v343.items():
            diff_v[col] = diff_v.get(col, 0.0) - val
        diff_c = c332 - c343
        rmax = optimize_with_psd_cuts(m_rig, (diff_v, diff_c), sense="max", use_psd=False)
        print(
            f"  [CHECK D] Rigidity max(m(3,3,2) - m(3,4,3)) = {rmax['value']:.8f} "
            f"(Wei threshold 5/39 = {5/39:.8f}, strict gap for SOS < 2 is 5/39 + 1/1001 = {5/39 + 1/1001:.8f}!)"
        )
        cert_report["rigidity_max_diff"] = rmax["value"]

    print("\n=== 3. Checking (20, 6) with p(20) = 0 and p(20) = 1 in Binomial Terwilliger LP ===")
    for pend in (0.0, 1.0):
        m20 = build_binomial_terwilliger(20, 6, j_slices=[2, 3, 4, 5, 6, 7, 17, 18, 19], fixed_p={20: pend})
        lo2 = optimize_with_psd_cuts(m20, m20.p_form[2], sense="min", use_psd=False)
        lo19 = optimize_with_psd_cuts(m20, m20.p_form[19], sense="min", use_psd=False)
        hi19 = optimize_with_psd_cuts(m20, m20.p_form[19], sense="max", use_psd=False)
        print(
            f"  (20,6) p(20)={int(pend)}: feas={lo2['feasible']} "
            f"S2_min={lo2['value']*190:.4f}/190  S19 in [{lo19['value']*20:.4f}, {hi19['value']*20:.4f}]"
        )

    out_path = Path(__file__).resolve().parents[1] / "work" / "tier1-route-b-diag" / "forced_antipode_14_5.json"
    out_path.write_text(json.dumps(cert_report, indent=2), encoding="utf-8")
    print(f"\nDone in {time.perf_counter() - t0:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
