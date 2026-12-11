"""Unit tests for Tier-6 Weighted Fourier Granularity (`D=6, w=(2^3, 1^10)`),
General Budget-Tree Separation, Corrected Universal Weighted Euler Identity,
Local Parseval Energy, 7-Manifold Euler Range & 45 S_2=90 Orbits, Paper-to-Lean Errata,
and 19-Theorem 3-Kernel Lean 4 Verification."""

from __future__ import annotations

import json
import sys
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1] / "experiments"
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import attack_tier6_trackA_and_trackB as t6_ab  # noqa: E402
import audit_tier6_manifolds_euler as t6_man  # noqa: E402
import audit_tier6_weighted_granular as t6_gran  # noqa: E402

PROJ_ROOT = Path(__file__).resolve().parents[1]


def test_weighted_granular_d6_2_3_1_10_exact_certificate() -> None:
    """Verify exact rational & integer-cleared (`M=1296` / `432`) Weighted Granular Parseval-Farkas
    contradiction `1024 >= 1408 - 306 = 1102` for D=6, w=(2^3, 1^10)."""
    res = t6_gran.verify_d6_2_3_1_10_exact()
    assert res["verified"] is True
    assert res["L_H_lower_bound"] == 1408
    assert res["const_cost"] == 306
    assert res["parseval_lower_bound"] == 1102
    assert res["parseval_upper_bound"] == 1024
    assert res["gap"] == 78
    assert len(res["blocks"]) == 16


def test_4component_walsh_booleanity_all_16_truth_tables() -> None:
    """Verify 4-component Walsh Booleanity quadratic identities and 2/8/6 partition."""
    res = t6_ab.verify_4component_walsh_booleanity()
    assert res["total_truth_tables"] == 16
    assert res["all_quadratic_identities_hold"] is True
    assert res["counts"] == {"|D|=1": 2, "|D|=1/2": 8, "D=0": 6}


def test_exhaustive_7_closed_2manifolds_and_euler_range() -> None:
    """Verify exact classification of all 7 closed 2-manifolds (chi=2, links in {C4,C5}, v<=12)
    and that all 7 satisfy -1 <= chi(K[S]) <= 3 for every subset S."""
    manifolds = t6_man.enumerate_all_closed_2manifolds_deg45()
    assert len(manifolds) == 7
    v_counts = sorted(m["v"] for m in manifolds)
    assert v_counts == [6, 7, 8, 9, 10, 12, 12]
    assert all(m["chi"] == 2 for m in manifolds)
    assert all(m["euler_check"]["passes_euler_bound"] for m in manifolds)
    # J51 (v=9), J17 (v=10), and Icosahedron (connected v=12) attain [-1, 3]
    extremal = [m["id"] for m in manifolds if m["euler_check"]["min_chi"] == -1 and m["euler_check"]["max_chi"] == 3]
    assert set(extremal) == {"S2_v9_1", "S2_v10_1", "S2_v12_1"}


def test_kasami_tokura_codim_r_minus_2_in_lean_and_paperA() -> None:
    """Ensure Lean 4 KasamiTokuraRM.lean AND Paper A both state exact codimension `r - 2`."""
    kt_lean = (PROJ_ROOT / "lean-m4" / "DegreeSensitivity" / "KasamiTokuraRM.lean").read_text(encoding="utf-8")
    assert "HasAffSupp (k := r - 2) h" in kt_lean

    paper_a = (PROJ_ROOT / "paper-A" / "main.tex").read_text(encoding="utf-8")
    assert r"\codim(H) = r - 2" in paper_a
    # Also verify defect-edge correction term is present in Paper A Universal Weighted Euler Identity
    assert r"\varepsilon_{ik} + \varepsilon_{jk}" in paper_a
    # Verify AI-assisted disclosure (no false human peer-review claim)
    assert "AI-assisted" in paper_a


def test_split_papers_compiled_and_correspondence_present() -> None:
    """Verify Paper A, Paper B PDFs, ARR-2026 competitive audit, and paper-to-Lean correspondence exist."""
    for rel in (
        "paper-A/main.tex",
        "paper-A/main.pdf",
        "paper-B/main.tex",
        "paper-B/main.pdf",
        "docs/05-competitive-audit-arr2026.md",
        "docs/paper-to-lean-correspondence.md",
    ):
        p = PROJ_ROOT / rel
        assert p.exists(), f"Missing Tier-6 deliverable: {rel}"
        assert p.stat().st_size > 1000


def test_lean4_19_theorem_comparator_and_3kernel_log() -> None:
    """Verify comparator.json exports all 19 unconditional Lean 4 theorems with standard axioms only,
    and check the Tier-6 3-kernel verification transcript when present."""
    comp_path = PROJ_ROOT / "lean-m4" / "comparator.json"
    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    expected = {
        "DegreeSensitivity.layer2_ge_85_deg5_dim14",
        "DegreeSensitivity.forced_antipode_deg5_dim14",
        "DegreeSensitivity.antipodal_defect_sum_le_two_deg5_dim14",
        "DegreeSensitivity.layer2_ge_89_deg5_dim14",
        "DegreeSensitivity.self_dual_reduction_of_layer13_le_one_deg5_dim14",
        "DegreeSensitivity.layer2_eq_89_forces_self_dual_deg5_dim14",
        "DegreeSensitivity.layer13_le_one_deg5_dim14",
        "DegreeSensitivity.full_self_dual_reduction_deg5_dim14",
        "DegreeSensitivity.recursive_d8_rational_exponent_cert",
        "DegreeSensitivity.heterogeneous_recurrence_growth",
        "DegreeSensitivity.weighted_d8_no_2_9_1_poly",
        "DegreeSensitivity.covering_12_5_2_ge_9",
        "DegreeSensitivity.s2_eq_90_exists_isolated_clean_pair",
        "DegreeSensitivity.s2_eq_91_exists_low_anomaly_pair",
        "DegreeSensitivity.clean_pair_euler_derivative_identity",
        "DegreeSensitivity.general_heterogeneous_recursive_separation",
        "DegreeSensitivity.weighted_d6_no_2_3_1_10_poly",
        "DegreeSensitivity.local_parseval_energy_identity",
        "DegreeSensitivity.universal_weighted_euler_derivative_identity",
    }
    assert expected.issubset(set(comp["theorem_names"]))
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}

    log_path = PROJ_ROOT / "work" / "tier6-lean" / "mlda_3kernel_tier6.log"
    if log_path.exists():
        txt = log_path.read_text(encoding="utf-8", errors="replace")
        for thm in (
            "DegreeSensitivity.general_heterogeneous_recursive_separation",
            "DegreeSensitivity.weighted_d6_no_2_3_1_10_poly",
            "DegreeSensitivity.local_parseval_energy_identity",
            "DegreeSensitivity.universal_weighted_euler_derivative_identity",
        ):
            assert thm in txt
        assert "con-ron kernel accepts the solution" in txt
        assert "nanoda kernel accepts the solution" in txt
        assert "Lean default kernel accepts the solution" in txt
        assert "Your solution is okay!" in txt
        assert "TIER6_3KERNEL_ALL_19_PASSED" in txt
