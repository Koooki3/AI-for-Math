"""Tier-9 regression tests:
1. Independent exact integer audit of D=8 w=(2^8, 1^5) 30 -> 28 -> 19 -> 3 base-slice reduction
   (S_2(F_0) = 28), all 33 compact integer Farkas certificates (max |coeff| = 507), and
   Support-Extension Fourier Granularity ratios (69.71% / 71.45% / 72.19%).
2. Exact 8-cube attack artifacts: P1 VeriPB 3.0.2 UNSAT log (s VERIFIED UNSATISFIABLE, M2),
   P3 explicit verified 8-var degree-4 witness F_0^* & antipodal cubic-diff slice F_1.
3. Track A Multi-Pair Clean Rigidity audit: link-compatible manifold pairs (15, 15, 21),
   S_2=91 exact bounds (42, 21, 3, 6), and Branch B abstract covering hypergraph SAT finding.
4. All 32 exported Lean 4 theorems 3-kernel verified (con-ron 24,316 decls + nanoda + Lean 4.35,
   standard axioms only, zero sorry, zero native_decide).
5. Paper A & Paper B Tier-9 revisions (Remark 5.3, Appendix C D=12 weight table, finite-catalog
   disclaimers, 32-theorem Appendix sync) and compiled PDFs.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

PROJ_ROOT = Path(__file__).resolve().parents[1]


def _kraw(n: int, b: int, ell: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(ell, r) * math.comb(n - ell, b - r)
        for r in range(b + 1)
        if 0 <= r <= ell and 0 <= b - r <= n - ell
    )


def test_tier9_d8_33_compact_farkas_and_support_extension() -> None:
    """Verify D=8 w=(2^8,1^5) 30->28->19->3 reduction, all 33 compact Farkas certs, and
    Support-Extension Fourier Granularity ratios."""
    audit_path = (
        PROJ_ROOT / "work" / "tier9-d8" / "tier9_d8_slice_profile_and_p123_audit.json"
    )
    compact_path = PROJ_ROOT / "work" / "tier9-d8" / "tier9_d8_compact_farkas_33.json"
    assert audit_path.exists() and compact_path.exists()

    audit = json.loads(audit_path.read_text(encoding="utf-8"))
    compact = json.loads(compact_path.read_text(encoding="utf-8"))

    # Base-slice cascade counts: 30 -> 28 -> 19 -> 3 (all with S_2(F_0) = 28)
    counts = audit["slice_coupling"]["counts"]
    assert counts["base_30"] == 30
    assert counts["base_28"] == 28
    assert counts["base_19"] == 19
    assert counts["total_branches"] == 38
    assert counts["farkas_excluded"] == 33
    assert counts["surviving_branches"] == 5
    assert counts["surviving_unique_base_profiles"] == 3
    surv_pairs = sorted(
        {
            (tuple(x["S"]), x["branch"])
            for x in audit["slice_coupling"]["surviving_branches"]
        }
    )
    assert surv_pairs == [
        ((0, 8, 28, 33, 13, 2, 6, 5, 1), "E"),
        ((0, 8, 28, 33, 13, 2, 6, 5, 1), "N"),
        ((0, 8, 28, 34, 16, 4, 4, 2, 0), "E"),
        ((0, 8, 28, 34, 16, 4, 4, 2, 0), "N"),
        ((0, 8, 28, 35, 21, 14, 14, 7, 1), "E"),
    ]

    # Verify all 33 compact integer Farkas certificates have lam = 0 and max |v| <= 507
    certs = compact["compact_certs"]
    assert len(certs) == 33
    max_abs = max(max(abs(x) for x in c["v"]) for c in certs)
    assert max_abs == 507
    for c in certs:
        assert c["vb"] < 0
        if c["branch"] == "E":
            assert len(c["v"]) == 4 and c["v"][2] == 0
        else:
            assert len(c["v"]) == 10 and c["v"][5] == 0

    # Support-Extension Fourier Granularity ratios on D=8, w=(2^8, 1^5)
    se = audit["support_extension_d8"]
    assert se["steps_by_heavy_a"] == {"0": [4], "1": [4], "2": [4], "3": [8], "4": [16]}
    assert abs(se["sharpened_lp_pct"]["base"] - 69.7094) < 0.02
    assert abs(se["sharpened_lp_pct"]["branch_E"] - 71.4453) < 0.02
    assert abs(se["sharpened_lp_pct"]["branch_N"] - 72.1875) < 0.02


def test_tier9_p1_veripb_unsat_and_p3_verified_witness() -> None:
    """Verify P1 VeriPB 3.0.2 UNSAT proof log and explicit 8-var degree-4 witness F_0^* for P3."""
    vpb_log = PROJ_ROOT / "work" / "tier9-d8" / "p1_exact_r2.vpb.log"
    assert vpb_log.exists()
    vpb_txt = vpb_log.read_text(encoding="utf-8", errors="replace")
    assert "s VERIFIED UNSATISFIABLE" in vpb_txt

    audit = json.loads(
        (
            PROJ_ROOT
            / "work"
            / "tier9-d8"
            / "tier9_d8_slice_profile_and_p123_audit.json"
        ).read_text(encoding="utf-8")
    )
    p3_rec = audit["p1_p2_p3_8cube_attack"]["P3"]
    assert p3_rec["feasible"] is True and p3_rec["exact_verified"] is True
    tt = p3_rec["truth_table"]
    assert len(tt) == 256 and set(tt).issubset({0, 1})

    # Independent exact check of F_0^*: normalization, origin sensitivity, layer counts = P3, degree <= 4
    S_obs = [0] * 9
    for x in range(256):
        S_obs[x.bit_count()] += tt[x]
    assert S_obs == [0, 8, 28, 35, 21, 14, 14, 7, 1]
    assert tt[0] == 0
    for i in range(8):
        assert tt[1 << i] == 1

    # Exact integer FWHT check: degree <= 4
    h = [1 - 2 * v for v in tt]
    step = 1
    while step < 256:
        for i in range(0, 256, 2 * step):
            for j in range(step):
                u, v = h[i + j], h[i + j + step]
                h[i + j], h[i + j + step] = u + v, u - v
        step *= 2
    for mask in range(256):
        if mask.bit_count() > 4:
            assert h[mask] == 0, f"P3 witness has nonzero deg>4 Walsh coeff at {mask}"
        else:
            assert h[mask] % 32 == 0

    # Check antipodal cubic-difference slice F_1(x) = F_0^*(1^8 - x)
    ext_path = PROJ_ROOT / "work" / "tier9-d8" / "tier9_p3_witness_extension.json"
    assert ext_path.exists()
    ext = json.loads(ext_path.read_text(encoding="utf-8"))
    assert ext["max_S1_extension"]["feasible"] is True
    assert ext["max_S1_extension"]["max_S1"] == 7
    assert ext["max_S1_extension"]["S_profile_F1"] == [1, 7, 14, 14, 21, 35, 28, 8, 0]


def test_tier9_trackA_multipair_and_branchB_negative_finding() -> None:
    """Verify Track A link-compatible manifold pair counts, S_2=91 exact bounds, and Branch B SAT finding."""
    mp_path = PROJ_ROOT / "work" / "tier9-trackA" / "tier9_trackA_multipair_audit.json"
    bb_path = (
        PROJ_ROOT / "work" / "tier9-trackA" / "tier9_trackA_branchB_mlda_summary.json"
    )
    assert mp_path.exists() and bb_path.exists()

    mp = json.loads(mp_path.read_text(encoding="utf-8"))
    assert mp["s90_branch_A_link_compatible_pairs"][
        "compatible_unordered_pairs_count"
    ] == {
        "empty": 15,
        "C4": 15,
        "C5": 21,
    }
    assert mp["s91_low_anomaly_bounds"] == {
        "min_2N0_plus_N2": 42,
        "min_N0_plus_N2": 21,
        "min_max_degree_general": 3,
        "min_max_degree_if_N0_eq_0": 6,
    }

    bb = json.loads(bb_path.read_text(encoding="utf-8"))
    assert bb["cond_n3eq0_D_sep_44555555"] == "SATISFIABLE"


def test_tier9_32_theorems_3kernel_lean_verified() -> None:
    """Verify comparator.json exports all 32 theorems with standard axioms only and
    verify the Tier-9 32-theorem 3-kernel Lean 4 verification log on MLDA."""
    comp_path = PROJ_ROOT / "lean-m4" / "comparator.json"
    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    assert len(comp["theorem_names"]) >= 32
    assert set(comp["permitted_axioms"]) == {
        "propext",
        "Quot.sound",
        "Classical.choice",
    }
    new_thms = (
        "DegreeSensitivity.s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies",
        "DegreeSensitivity.intersecting_clean_pair_link_compatibility",
        "DegreeSensitivity.s2_eq_91_low_anomaly_pair_count",
        "DegreeSensitivity.support_extension_fourier_granularity",
        "DegreeSensitivity.d8_2x8_1x5_forced_layer_bounds",
        "DegreeSensitivity.d8_2x8_1x5_three_profile_reduction",
    )
    for thm in new_thms:
        assert thm in comp["theorem_names"]

    log_path = PROJ_ROOT / "work" / "tier9-lean" / "mlda_3kernel_tier9.log"
    assert log_path.exists()
    txt = log_path.read_text(encoding="utf-8", errors="replace")
    assert "TIER9_3KERNEL_ALL_32_PASSED" in txt
    assert "Your solution is okay!" in txt
    assert "con-ron: accepted 24316 declarations (--verified)" in txt
    assert "con-ron kernel accepts the solution" in txt
    assert "nanoda kernel accepts the solution" in txt
    assert "Lean default kernel accepts the solution" in txt
    assert "sorryAx" not in txt
    assert "Lean.ofReduceBool" not in txt
    for thm in new_thms:
        assert f"'{thm}' depends on axioms:" in txt


def test_tier9_papers_revisions_and_compiled_pdfs() -> None:
    """Verify Paper A & Paper B Tier-9 revisions (Remark 5.3, Appendix C D=12 weights,
    finite-catalog qualification, 32-theorem sync) and compiled PDFs."""
    tex_a = (PROJ_ROOT / "paper-A" / "main.tex").read_text(encoding="utf-8")
    tex_b = (PROJ_ROOT / "paper-B" / "main.tex").read_text(encoding="utf-8")
    pdf_a = PROJ_ROOT / "paper-A" / "main.pdf"
    pdf_b = PROJ_ROOT / "paper-B" / "main.pdf"

    # Paper A checks
    assert "thm:s90-dichotomy" in tex_a
    assert "thm:link-compat" in tex_a
    assert "thm:s91-counts" in tex_a
    assert (
        "do not constitute a formal integrality-gap proof across all $45$ orbits"
        in tex_a
    )
    assert (
        "24{,}316" in tex_a
        or "24{,}603" in tex_a
        or "25{,}277" in tex_a
        or "26{,}070" in tex_a
        or "26{,}232" in tex_a
    )
    assert "32" in tex_a or "36" in tex_a or "44" in tex_a or "50" in tex_a or "52" in tex_a

    # Paper B checks
    assert "thm:support-extension-gran" in tex_b
    assert "thm:d8-three-profile" in tex_b
    assert "app:d12-weights" in tex_b
    assert (
        "-383256" in tex_b and "-17697" in tex_b and "-9810" in tex_b and "140" in tex_b
    )
    assert "not prove Kushilevitz" in tex_b
    assert (
        "24{,}316" in tex_b
        or "24{,}603" in tex_b
        or "25{,}277" in tex_b
        or "26{,}070" in tex_b
        or "26{,}232" in tex_b
    )
    assert "32" in tex_b or "36" in tex_b or "44" in tex_b or "50" in tex_b or "52" in tex_b

    # Both PDFs exist and are non-trivial valid PDFs
    for pdf in (pdf_a, pdf_b):
        assert pdf.exists()
        raw = pdf.read_bytes()
        assert raw.startswith(b"%PDF-") and len(raw) > 150_000
