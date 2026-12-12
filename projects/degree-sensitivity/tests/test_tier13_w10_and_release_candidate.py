"""Tier-13 regression tests for:
  1. End-to-end 3-kernel Lean 4 M4 verification of all 52 exported theorems (+2 Tier-13 theorems,
     con-ron 26,232 declarations accepted --verified).
  2. Branch (B) + FAC Weight-10 Convolution Capacity Obstruction arithmetic (m_U <= 4, sharpened
     U cap D != empty => m_U <= 3, sum m_U = 1008, sum C(r_v, 2) >= 38, sum C(m_U, 2) >= 240,
     n_4 <= 36 => n_0 >= 117, and preserved negative RoundingSat SAT finding).
  3. Full unconditional S_2 = 91 (N_0 = 0) anomaly-budget inequality
     5p + 7n_3 + 10n_1 + 20h_5 + 27h_3 + 30h_1 <= 49 => p <= 9, n_3 <= 7, n_1 <= 4, h <= 2.
  4. Paper A (26 pages, P0/P1 proof completions, Contribution Matrix, Tier-13 Theorems) and
     Paper B (20 pages, Contribution Matrix, M4-Core scope, C37 vs FrontierMath) clean PDFs.
  5. Sanitized local dual-config Palomar release candidate (31 Paper A + 21 Paper B = 52 theorems)
     and dual-config 3-kernel verification log.
"""

from __future__ import annotations

import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_tier13_lean_3kernel_52_theorems() -> None:
    log_path = ROOT / "work" / "tier13-lean" / "mlda_3kernel_tier13.log"
    assert log_path.exists(), "Missing MLDA Tier-13 3-kernel verification log"
    text = log_path.read_text(encoding="utf-8")
    assert "TIER13_3KERNEL_ALL_52_PASSED" in text
    assert "con-ron: accepted 26232 declarations (--verified)" in text
    assert "con-ron kernel accepts the solution" in text
    assert "nanoda kernel accepts the solution" in text
    assert "Lean default kernel accepts the solution" in text
    assert "Your solution is okay!" in text

    cfg = json.loads((ROOT / "lean-m4" / "comparator.json").read_text(encoding="utf-8"))
    assert len(cfg["theorem_names"]) == 52
    new_tier13 = [
        "DegreeSensitivity.s2_eq_90_branchB_fac_weight10_capacity_obstruction",
        "DegreeSensitivity.s2_eq_91_no_clean_pair_full_anomaly_bounds",
    ]
    for thm in new_tier13:
        assert thm in cfg["theorem_names"]
        assert f"'{thm}' depends on axioms: [propext," in text


def test_tier13_w10_capacity_sharpening_and_negative_sat_probe() -> None:
    # Exact binomial tangent C(4+r, 4) >= 10r - 5 on r in {0..4}
    for r in range(5):
        assert comb(4 + r, 4) >= 10 * r - 5

    # Exact degree tangent C(r, 2) >= 2r - 3 => sum C(r_v, 2) >= 2*40 - 3*14 = 38
    for r in range(15):
        assert comb(r, 2) >= 2 * r - 3
    assert 2 * 40 - 3 * 14 == 38
    assert 10 * 38 - 5 * 28 == 240

    # Original Tier-13 sharpening: U cap D != empty => m_U <= 3 => U4 subset C(I, 10)
    # At most 7 blocks in I (by FAC), each in C(7, 5) = 21 10-sets of I => 4*n4 <= 147 => n4 <= 36
    assert comb(7, 5) == 21
    n4_max = (21 * 7) // 4
    assert n4_max == 36
    # Exact inequality on m in {0..4}: 3*1[m=0] + 3*1[m=4] >= 3 - 3m + 2*C(m, 2)
    for m in range(5):
        lhs = 3 * int(m == 0) + 3 * int(m == 4)
        rhs = 3 - 3 * m + 2 * comb(m, 2)
        assert lhs >= rhs
    # Summing over U10 (1001 sets): 3*n0 + 3*n4 >= 3*1001 - 3*1008 + 2*240 = 459 => n0 >= 153 - 36 = 117
    rhs_sum = 3 * 1001 - 3 * 1008 + 2 * 240
    assert rhs_sum == 459
    assert rhs_sum // 3 - n4_max == 117

    # Probe JSON and negative RoundingSat SAT preservation
    probe = json.loads(
        (ROOT / "work" / "tier13-branchB" / "tier13_branchB_w10_probe.json").read_text(
            encoding="utf-8"
        )
    )
    assert probe["arithmetic_audit"]["min_sum_C_rv_2"] == 38
    assert probe["arithmetic_audit"]["min_zero_mU_10sets"] == 113
    assert probe["arithmetic_audit"]["m_U_upper_bound"] == 4

    sat_out = (ROOT / "work" / "tier13-branchB" / "tier13_branchB_w10_full.out").read_text(
        encoding="utf-8", errors="ignore"
    )
    assert "s SATISFIABLE" in sat_out


def test_tier13_s91_full_anomaly_budget_bounds() -> None:
    # Check exact per-category deficits relative to 10*r_T:
    # (weight, pairs, min_r, min_deficit)
    cats = [
        (2, 10, 2, 0),   # deg 5, z = -1, r = 2
        (1, 10, 2, 10),  # deg 5, z = +2, r = 2  (p)
        (2, 3, 2, 14),   # deg 3, r = 2          (n3)
        (2, 0, 2, 20),   # deg 1, r = 2          (n1)
        (2, 10, 6, 40),  # deg 5, r >= 6         (h5)
        (2, 3, 6, 54),   # deg 3, r >= 6         (h3)
        (2, 0, 6, 60),   # deg 1, r >= 6         (h1)
    ]
    for w, pairs, min_r, deficit in cats:
        assert 10 * min_r - w * pairs == deficit
    # 182 <= 280 - (10p + 14n3 + 20n1 + 40h5 + 54h3 + 60h1) => divide by 2 => <= 49
    assert (280 - 182) // 2 == 49
    assert 49 // 5 == 9   # p <= 9
    assert 49 // 7 == 7   # n3 <= 7
    assert 49 // 10 == 4  # n1 <= 4
    assert 49 // 20 == 2  # h1 + h3 + h5 <= 2

    audit = json.loads(
        (ROOT / "work" / "tier13-trackA" / "tier13_branchA_and_s91_audit.json").read_text(
            encoding="utf-8"
        )
    )
    assert audit["branchA_51_pairs"]["total_link_compatible_type_pairs"] == 51
    assert audit["branchA_51_pairs"]["count_with_forced_extra_overlap"] == 32
    assert audit["s91_n0_eq_0"]["unconditional_caps_N0_eq_0"] == {
        "p_le": 9,
        "n3_le": 7,
        "n1_le": 4,
        "total_higher_slack_le": 2,
    }


def test_tier13_papers_revisions_and_clean_compile() -> None:
    tex_a = (ROOT / "paper-A" / "main.tex").read_text(encoding="utf-8")
    assert "tab:paperA-contrib" in tex_a
    assert "thm:branchB-w10" in tex_a
    assert "thm:s91-full-bounds" in tex_a
    assert "minimal" in tex_a and "stellated octahedron" in tex_a
    assert "Proof sketch" not in tex_a
    assert "26{,}232" in tex_a
    assert "work/tier" not in tex_a

    tex_b = (ROOT / "paper-B" / "main.tex").read_text(encoding="utf-8")
    assert "tab:paperB-contrib" in tex_b
    assert "pure-\\texttt{M4} core" in tex_b
    assert "1 < n \\le 100" in tex_b
    assert "26{,}232" in tex_b
    assert "work/tier" not in tex_b
    assert "Tier-5" not in tex_b

    bib_a = (ROOT / "paper-A" / "references.bib").read_text(encoding="utf-8")
    assert "@article{bogaerts2023veripb," in bib_a

    comp_log = (ROOT / "work" / "tier13-papers" / "compile_papers_tier13.log").read_text(
        encoding="utf-8"
    )
    assert "TIER13_BOTH_PAPERS_COMPILED_AND_FETCHED" in comp_log
    assert "xdvipdfmx:warning" not in comp_log

    for rel in ("paper-A/main.pdf", "paper-B/main.pdf"):
        raw = (ROOT / rel).read_bytes()
        assert raw.startswith(b"%PDF-") and len(raw) > 200_000


def test_tier13_publication_docs_and_dual_config_3kernel_preflight() -> None:
    pub_doc = (ROOT / "docs" / "publication-readiness.md").read_text(encoding="utf-8")
    for gate in ("**G0**", "**G4**", "**G5**", "**G6**", "**G7**", "**G8**"):
        assert gate in pub_doc

    # Local mathlib4 candidates present (zero external PRs)
    ml_dir = ROOT / "work" / "mathlib-candidates"
    assert (ml_dir / "README.md").exists()
    assert (ml_dir / "MobiusLayerIdentityCandidate.lean").exists()
    assert (ml_dir / "ConstantWeightAffineCandidate.lean").exists()

    # Dual-config 3-kernel release-candidate verification log
    rc_log = ROOT / "work" / "tier13-release" / "mlda_release_dual_config_3kernel.log"
    assert rc_log.exists(), "Missing dual-config release-candidate 3-kernel log"
    rc_txt = rc_log.read_text(encoding="utf-8")
    assert '"passed": true' in rc_txt
    assert rc_txt.count("Your solution is okay!") >= 2
    assert "RELEASE_CANDIDATE_DUAL_CONFIG_3KERNEL_ALL_PASSED" in rc_txt
