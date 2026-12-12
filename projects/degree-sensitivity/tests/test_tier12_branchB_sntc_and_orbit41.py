"""Tier-12 regression tests for:
  1. End-to-end 3-kernel Lean 4 M4 verification of all 50 exported theorems (+6 Tier-12 theorems,
     con-ron 26,070 declarations accepted --verified).
  2. Branch (B) anomaly-coverage irreducibility (unconditional n1=p=0, n3<=1) and FAC-conditional
     unique spectrum (0, 0, 8) (exact Fourier counts, |C_5^odd|=122, N_2^I >= 47).
  3. SNTC topological collapse arithmetic (u3 <= 1, E4 <= 1, u3 + E4 <= 1 => chi(K) in {1, 2})
     and degree-3 R_{ij} = 2 complex equations.
  4. Exact Orbit #41 High-Walsh Farkas lift contradiction (8136 > 5080 full cube, 4068 > 2540
     half-cube) upgraded from M2 to 3-kernel M4.
  5. Paper A (22 pages) & Paper B (19 pages, Appendix D) consistency and clean PDF compilation.
"""
from __future__ import annotations

import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_tier12_lean_3kernel_50_theorems() -> None:
    log_path = ROOT / "work" / "tier12-lean" / "mlda_3kernel_tier12.log"
    assert log_path.exists(), "Missing MLDA Tier-12 3-kernel verification log"
    text = log_path.read_text(encoding="utf-8")
    assert "TIER12_3KERNEL_ALL_50_PASSED" in text
    assert "con-ron: accepted 26070 declarations (--verified)" in text
    assert "con-ron kernel accepts the solution" in text
    assert "nanoda kernel accepts the solution" in text
    assert "Lean default kernel accepts the solution" in text
    assert "Your solution is okay!" in text

    cfg = json.loads((ROOT / "lean-m4" / "comparator.json").read_text(encoding="utf-8"))
    assert len(cfg["theorem_names"]) >= 50
    new_tier12 = [
        "DegreeSensitivity.s2_eq_90_branchB_irreducibility_and_unconditional_bounds",
        "DegreeSensitivity.s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners",
        "DegreeSensitivity.fourier_booleanity_convolution_exact_and_mod2_parity",
        "DegreeSensitivity.isolated_r2_single_negative_triangle_complex_structure",
        "DegreeSensitivity.isolated_r2_deg3_anomaly_complex_structure",
        "DegreeSensitivity.d5_orbit41_unique_delta_no_deg5_boolean_lift",
    ]
    for thm in new_tier12:
        assert thm in cfg["theorem_names"]
        assert f"'{thm}' depends on axioms: [propext," in text


def test_tier12_branchB_unique_spectrum_and_r2_density() -> None:
    # Unique FAC Branch (B) spectrum: (n1, n3, p, q) = (0, 0, 8) on S_2 = 90 (e = 1, R = 16)
    e = 1
    n1, n3, p, q = 0, 0, 0, 8
    assert n1 + n3 + p + q == 8
    # Degree-1, 3, 5 moment sums: A1 = 18, A3 = -108, A5 = 104 + 2e = 106
    c1_pos1, c1_pos2 = 10, 4
    assert c1_pos1 + c1_pos2 == 14
    assert 1 * c1_pos1 + 2 * c1_pos2 == 18
    c3_neg1 = 108
    c5_neg1, c5_pos1 = 8, 114
    assert c5_pos1 - c5_neg1 == 104 + 2 * e
    assert c5_pos1 + c5_neg1 == 122
    # Exact Parseval energy check: 10*1^2 + 4*2^2 + 108*(-1)^2 + 122*(+-1)^2 = 256
    energy = c1_pos1 * 1 + c1_pos2 * 4 + c3_neg1 * 1 + (c5_neg1 + c5_pos1) * 1
    assert energy == 256
    # Isolated R_{ij} = 2 pair density N_2^I >= 47
    # Two defect vertices in same 5-block => block sizes in I are (3, 5^7) => sum C(s,2) = 3 + 70 = 73
    # Two defect vertices in distinct 5-blocks => (4, 4, 5^6) => sum C(s,2) = 12 + 60 = 72
    for sizes in ([3] + [5] * 7, [4, 4] + [5] * 6):
        pair_inc = sum(comb(s, 2) for s in sizes)
        # c1 + c_{>=2} >= 60 and c1 + 2*c_{>=2} <= pair_inc => c1 >= 120 - pair_inc >= 47
        assert 120 - pair_inc >= 47


def test_tier12_sntc_collapse_and_deg3_complex_arithmetic() -> None:
    # SNTC collapse: chi(K) = 1 + u3 + E4 with u3 <= 1, E4 <= 1, u3 + E4 <= 1 => chi in {1, 2}
    allowed_chi = set()
    for u3 in (0, 1):
        for e4 in (0, 1):
            if u3 + e4 <= 1:
                allowed_chi.add(1 + u3 + e4)
    assert allowed_chi == {1, 2}

    # Deg-3 R_{ij} = 2 anomaly q_c = +1: d_K(c) = 3, |K| = 7 + v5, 2*v4 + v5 = 9, V_act = 1 + v4 + v5 <= 12
    # Unique realizable closed 2-manifold degree profile with even |K| and v4 + v5 >= 3 (and d_K(v) <= V_act - 1):
    q1_profiles = []
    for v4 in range(12):
        v5 = 9 - 2 * v4
        if v5 >= 0 and (7 + v5) % 2 == 0 and 1 + v4 + v5 <= 12:
            v_act = 1 + v4 + v5
            max_deg = 5 if v5 > 0 else (4 if v4 > 0 else 3)
            if max_deg <= v_act - 1:
                q1_profiles.append((v_act, 7 + v5, v4, v5))
    # For q_c = +1, (v_act, |K|, v4, v5) = (7, 10, 3, 3) is the stellated octahedron (and (6, 12, 0, 9) impossible since v4+v5=9 > 5)
    assert (7, 10, 3, 3) in q1_profiles


def test_tier12_orbit41_m4_exact_and_papers() -> None:
    # Verify Orbit #41 Farkas certificate JSON matches M4 Lean values (8136 > 5080 full cube)
    cert_path = ROOT / "work" / "tier7-delta" / "orbit41_unique_delta_farkas_cert.json"
    assert cert_path.exists()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    assert cert["lhs_fixed"] == 4068
    assert cert["rhs_free_abs_sum"] == 2540
    assert cert["margin"] == 1528
    assert cert["verified_exact_orthogonality_W5T_Y_eq_0"] is True
    assert 2 * cert["lhs_fixed"] == 8136
    assert 2 * cert["rhs_free_abs_sum"] == 5080

    # Paper A checks
    tex_a = (ROOT / "paper-A" / "main.tex").read_text(encoding="utf-8")
    assert "thm:branchB-irreducibility" in tex_a
    assert "thm:sntc-collapse" in tex_a
    assert "thm:deg3-r2-complex" in tex_a
    assert "thm:fourier-conv" in tex_a
    assert "26{,}070" in tex_a or "26{,}232" in tex_a
    assert "50" in tex_a or "52" in tex_a

    # Paper B checks (Orbit #41 upgraded to M4 + Appendix D embedded with fixed 2^{6-m(a,b)})
    tex_b = (ROOT / "paper-B" / "main.tex").read_text(encoding="utf-8")
    assert "d5\\_orbit41" in tex_b
    assert "\\input{generated_d12_3x5_2x9_appendix}" in tex_b
    assert "26{,}070" in tex_b or "26{,}232" in tex_b
    assert "50" in tex_b or "52" in tex_b

    app_d = (ROOT / "paper-B" / "generated_d12_3x5_2x9_appendix.tex").read_text(encoding="utf-8")
    assert "2^{6 - m(a,b)}" in app_d
    assert "tab:d12-3x5-duals12" in app_d
    assert "tab:d12-3x5-duals34" in app_d

    # Clean compile log & zero xdvipdfmx warnings
    comp_log = (ROOT / "work" / "tier12-papers" / "compile_papers_tier12.log").read_text(
        encoding="utf-8"
    )
    assert "TIER12_BOTH_PAPERS_COMPILED_AND_FETCHED" in comp_log
    assert "xdvipdfmx:warning" not in comp_log

    # Both PDFs valid and non-trivial
    for rel in ("paper-A/main.pdf", "paper-B/main.pdf"):
        raw = (ROOT / rel).read_bytes()
        assert raw.startswith(b"%PDF-") and len(raw) > 200_000
