"""Tier-8 regression tests:
  1. Exact Python-Fraction & arbitrary-precision int verification of D=6 w=(3,1^{13}) Duals #1-#2
     and complement-graph triangle bound (tau(G_bar) >= 13 => 64 <= E_Delta < 64).
  2. Exact integer verification of D=12 w=(3^6,2^7) cleared bi-graded duals (dualD12NoF0 & dualD12NoF1).
  3. Pure-Python arbitrary-precision int verification (zero int64 overflow) of Orbit #41 High-Walsh Farkas.
  4. All 26 exported Lean 4 theorems 3-kernel verified (con-ron 21,851 decls + nanoda + Lean 4.35).
  5. Track B master D=8 w=(2^8,1^5) exact rational duals (S_2(F_0)>=26, S_{1,1}>=34) & Track A S_2=90
     7-manifold butterfly LP evidence + revised Paper A & Paper B PDFs and errata fixes.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

PROJ_ROOT = Path(__file__).resolve().parents[1]


def _kraw_sum(n: int, a: int, k: int) -> int:
    s = 0
    for r in range(min(a, k) + 1):
        if k - r <= n - a:
            s += ((-1) ** r) * math.comb(a, r) * math.comb(n - a, k - r)
    return s


def test_tier8_d6_3_1_13_cleared_duals_and_triangle_bound() -> None:
    """Independently verify both cleared integer duals and triangle inequality for D=6, w=(3,1^{13})."""
    # Dual #1: orthogonal to all 11 blocks (3a + b <= 6)
    W1 = {
        (0, 0): -7392, (0, 1): 1232, (0, 2): -105, (0, 6): -1, (0, 10): 7, (0, 13): -720,
        (1, 0): 5775, (1, 1): -720, (1, 4): 7, (1, 8): -1, (1, 12): -105, (1, 13): 1232,
    }
    for a in range(2):
        for b in range(7):
            if 3 * a + b <= 6:
                val = sum(
                    w * ((-1) ** (a * bit)) * _kraw_sum(13, b, ell)
                    for (bit, ell), w in W1.items()
                )
                assert val == 0, f"W1 orthogonality failed at {(a, b)}: {val}"

    # Verify Dual #1 implies 105 * L(1, 12) <= 329 => L(1, 12) <= 3 => sum F1(1-e_j) >= 5
    fixed1 = {(0, 0): 1, (1, 0): -1, (0, 1): -13}
    rhs1 = 0
    for (bit, ell), w in W1.items():
        if (bit, ell) == (1, 12):
            continue
        elif (bit, ell) in fixed1:
            rhs1 += w * fixed1[(bit, ell)]
        else:
            rhs1 += abs(w) * math.comb(13, ell)
    assert rhs1 == 329
    assert rhs1 // 105 == 3  # L(1,12) <= 3 => sum F1(1-e_j) = (13 - L(1,12))/2 >= 5

    # Dual #2 (evenized): orthogonal to all 6 even-parity blocks (3a + b <= 6, a + b even)
    W2 = {
        (0, 0): -5544, (0, 1): 1050, (0, 2): -105, (0, 5): -1, (0, 10): 21,
        (1, 0): 4725, (1, 1): -720,
    }
    for a in range(2):
        for b in range(7):
            if 3 * a + b <= 6 and (a + b) % 2 == 0:
                val = sum(
                    w * ((-1) ** (a * bit)) * _kraw_sum(13, b, ell)
                    for (bit, ell), w in W2.items()
                )
                assert val == 0, f"W2 orthogonality failed at {(a, b)}: {val}"

    rhs2 = 0
    for (bit, ell), w in W2.items():
        if (bit, ell) == (1, 1):
            continue
        elif (bit, ell) in fixed1:
            rhs2 += w * fixed1[(bit, ell)]
        else:
            rhs2 += abs(w) * math.comb(13, ell)
    assert rhs2 == -8436
    assert 720 * (-11) > rhs2  # L(1,1) <= -12, and L(1,1) is odd => L(1,1) = -13

    # Complement-graph triangle arithmetic: 45 <= m <= 78 => 39*tau >= 4*m^2 - 169*m >= 495 => tau >= 13
    for m in range(45, 79):
        val = 4 * m * m - 169 * m
        assert val >= 495
        tau_lb = (val + 38) // 39
        assert tau_lb >= 13
    assert 36 + 2 + 2 * 13 == 64 and 128 * 64 == 8192 > 8191


def test_tier8_d12_3_6_2_7_cleared_integer_duals() -> None:
    """Verify exact orthogonality and strict margins of both cleared D=12, w=(3^6, 2^7) duals."""
    cert_path = PROJ_ROOT / "work" / "tier8-audit" / "tier8_lean_certs.json"
    assert cert_path.exists()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    d12 = data["d12_3x6_2x7"]
    fixed = {(0, 0): 1, (1, 0): -6, (0, 1): -7}

    for key, target_sign in [("rule_out_F1_eq_0", 1), ("rule_out_F1_eq_1", -1)]:
        rec = d12[key]
        weights = {tuple(int(x) for x in k.split("_")): int(v) for k, v in rec["weights"].items()}
        for a in range(5):
            for b in range(7):
                if 3 * a + 2 * b <= 12:
                    val = sum(
                        w * _kraw_sum(6, a, k) * _kraw_sum(7, b, ell)
                        for (k, ell), w in weights.items()
                    )
                    assert val == 0, f"{key} orth failed at {(a, b)}: {val}"
        # Compute upper bound on -(w[6,7] * L(6,7)) = sum_{rest} w[k,l] L[k,l]
        lhs = -weights[(6, 7)] * target_sign
        rhs = 0
        for (k, ell), w in weights.items():
            if (k, ell) == (6, 7):
                continue
            elif (k, ell) in fixed:
                rhs += w * fixed[(k, ell)]
            else:
                rhs += abs(w) * math.comb(6, k) * math.comb(7, ell)
        assert lhs > rhs, f"{key} failed strict contradiction: {lhs} <= {rhs}"


def test_tier8_p0_audit_and_orbit41_pure_python_int() -> None:
    """Verify Tier-8 P0 audit JSON including pure-Python arbitrary-precision int Orbit #41 check."""
    audit_path = PROJ_ROOT / "work" / "tier8-audit" / "tier8_p0_audit.json"
    assert audit_path.exists()
    data = json.loads(audit_path.read_text(encoding="utf-8"))
    o41 = data["orbit41_int_audit"]
    assert o41["verified_pure_python_int"] is True
    assert o41["fixed_half_count"] == 582
    assert o41["free_half_count"] == 442
    assert o41["lhs_half"] == 4068 and o41["rhs_half"] == 2540 and o41["margin_half"] == 1528
    assert o41["max_fwht_intermediate"] == 53248


def test_tier8_26_theorems_3kernel_lean_verified() -> None:
    """Verify comparator.json exports all 26 theorems with standard axioms only,
    and verify the Tier-8 26-theorem 3-kernel Lean 4 verification log on MLDA."""
    comp_path = PROJ_ROOT / "lean-m4" / "comparator.json"
    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    assert len(comp["theorem_names"]) >= 26
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    for thm in (
        "DegreeSensitivity.weighted_evenization_general",
        "DegreeSensitivity.weighted_d6_no_3_1_13_poly",
        "DegreeSensitivity.weighted_d12_no_3_6_2_7_poly",
    ):
        assert thm in comp["theorem_names"]

    log_path = PROJ_ROOT / "work" / "tier8-lean" / "mlda_3kernel_tier8.log"
    assert log_path.exists()
    txt = log_path.read_text(encoding="utf-8", errors="replace")
    assert "TIER8_3KERNEL_ALL_26_PASSED" in txt
    assert "Your solution is okay!" in txt
    assert "con-ron kernel accepts the solution" in txt
    assert "nanoda kernel accepts the solution" in txt
    assert "Lean default kernel accepts the solution" in txt
    for thm in (
        "weighted_evenization_general",
        "weighted_d6_no_3_1_13_poly",
        "weighted_d12_no_3_6_2_7_poly",
    ):
        assert thm in txt


def test_tier8_trackAB_experiments_and_papers() -> None:
    """Verify Track B D=8 exact rational duals, Track A 7-manifold LP diagnostic, and Paper A/B errata & PDFs."""
    d8_path = PROJ_ROOT / "work" / "tier8-d8" / "tier8_d8_2x8_1x5_analysis.json"
    assert d8_path.exists()
    d8 = json.loads(d8_path.read_text(encoding="utf-8"))
    assert d8["exact_duals"]["H20_le_neg6_7"]["exact_orth_errors"] == 0
    assert d8["exact_duals"]["H20_le_neg6_7"]["exact_H_ub"] == "-6/7"
    assert d8["exact_duals"]["H11_le_neg2_3"]["exact_orth_errors"] == 0
    assert d8["exact_duals"]["H11_le_neg2_3"]["exact_H_ub"] == "-2/3"

    ta_path = PROJ_ROOT / "work" / "tier8-trackA" / "tier8_s90_45orbits_high_walsh_lp.json"
    assert ta_path.exists()
    ta = json.loads(ta_path.read_text(encoding="utf-8"))
    assert ta["total_orbits_tested"] == 7
    assert ta["n_refuted_R_gt_16"] == 0

    # Paper B NAE3 sign erratum fixed, Section 6 & Appendix B present, table updated
    pb_tex = (PROJ_ROOT / "paper-B" / "main.tex").read_text(encoding="utf-8")
    assert r"- \tfrac{1}{2}\Delta(y) + \tfrac{1}{2}\Delta(y)\bigl(\chi_{\{1,2\}} + \chi_{\{1,3\}} + \chi_{\{2,3\}}\bigr)" in pb_tex
    assert r"\label{thm:nogo-3-1-13}" in pb_tex
    assert r"\label{app:d5-repro}" in pb_tex

    pb_tab = (PROJ_ROOT / "paper-B" / "generated_landscape_table.tex").read_text(encoding="utf-8")
    assert r"$D=6,\; w=(3^1, 1^{13})$" in pb_tab and r"\tau(\overline{G})\ge 13" in pb_tab
    assert r"$D=12,\; w=(3^6, 2^7)$" in pb_tab

    # Paper A updated (>=26 exported theorems) and Remark on S_2=90 linear relaxation gap
    pa_tex = (PROJ_ROOT / "paper-A" / "main.tex").read_text(encoding="utf-8")
    assert (
        "exported theorems across both companion papers" in pa_tex
        or "exported theorems across our companion Lean~4 suite" in pa_tex
    )
    assert r"\label{rem:s90-gap}" in pa_tex

    pa_pdf = PROJ_ROOT / "paper-A" / "main.pdf"
    pb_pdf = PROJ_ROOT / "paper-B" / "main.pdf"
    assert pa_pdf.exists() and pa_pdf.stat().st_size > 100_000
    assert pb_pdf.exists() and pb_pdf.stat().st_size > 150_000
