"""Unit tests for Tier-5 Clean Pair Rigidity, S_2=90 K_2 Anomaly-Covering, Universal Weighted Euler Identity,
and Track B Weighted Composition No-Go & Recursive Breakthrough Certificates."""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1] / "experiments"
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import audit_tier5_trackB_exact_milp_scan as t5_milp  # noqa: E402
import audit_tier5_trackB_live_and_s91_perturbation as t5_pert  # noqa: E402
import certify_tier4_sphere_links as link7  # noqa: E402
import certify_tier5_s90_k2_clean_coord as k2_cert  # noqa: E402


def test_trackB_rational_breakthrough_certificate_exact() -> None:
    """Verify exact integer/rational breakthrough certificate for rho^3 - 9 rho - 2 = 0."""
    assert 6**41 < 3**67
    assert (2**67) * (200**41) < 621**41
    r = Fraction(621, 200)
    assert r**3 - 9 * r - 2 == Fraction(-76939, 8000000) < 0


def test_trackB_d12_3_6_2_7_exact_rational_farkas() -> None:
    """Verify exact rational Farkas certificates proving D=12, w=(3^6, 2^7) is impossible (0 < 4093/5899 <= F(1^13) <= 53/70 < 1)."""
    certs = t5_milp.exact_farkas_d12_3_6_2_7()
    lb = Fraction(certs["kill_antipode_eq_0"]["exact_bound"])
    ub = -Fraction(certs["kill_antipode_eq_1"]["exact_bound"])
    assert lb == Fraction(4093, 5899)
    assert ub == Fraction(53, 70)
    assert Fraction(0) < lb < ub < Fraction(1)


def test_s2_90_k2_exact_orbit_counts_56() -> None:
    """Verify exact K_2 clean-coordinate orbit counts: 45 Case A (isolated) + 11 Case B (defect endpoint) = 56."""
    links = link7.enumerate_all_7_links()
    orbs_a = k2_cert.exact_k2_caseA_orbits(links)
    orbs_b = k2_cert.exact_k2_caseB_orbits(links)
    assert len(orbs_a) == 45
    assert len(orbs_b) == 11
    by_a: dict[str, int] = {}
    for o in orbs_a:
        by_a[o["link_name"]] = by_a.get(o["link_name"], 0) + 1
    by_b: dict[str, int] = {}
    for o in orbs_b:
        by_b[o["link_name"]] = by_b.get(o["link_name"], 0) + 1
    assert by_a == {
        "S2_sp00_v6": 4,
        "S2_sp01_v7": 7,
        "S2_sp02_v8": 10,
        "S2_sp03_v9": 9,
        "S2_sp04_v10": 10,
        "S2_sp05_v12": 3,
        "K6_u_K6": 2,
    }
    assert by_b == {
        "S2_sp00_v6": 1,
        "S2_sp01_v7": 2,
        "S2_sp02_v8": 2,
        "S2_sp03_v9": 2,
        "S2_sp04_v10": 2,
        "S2_sp05_v12": 1,
        "K6_u_K6": 1,
    }


def test_s91_single_anomaly_and_universal_euler_identity() -> None:
    """Verify Type 3A/3B exact cancellation and Universal Weighted Euler Characteristic Derivative Identity."""
    res = t5_pert.analyze_s91_single_anomaly_pair()
    assert res["Type_3A_q_plus1"]["chi_K"] == 2
    assert res["Type_3A_q_plus1"]["example_chi_range"] == [0, 2]
    assert res["Type_3B_q_minus2"]["chi_K"] == 2
    assert res["Type_3B_q_minus2"]["example_chi_range"] == [-1, 3]
    assert res["Type_5B_exact_classification"]["forced_deg_K_odd_on_t_star"] == 3
    assert res["Type_5B_exact_classification"]["forced_chi_K_odd"] == 3


def test_lean4_15_theorem_comparator_exact_surface() -> None:
    """Verify comparator.json advertises all 15 unconditional Tier-5 Lean 4 theorems with standard axioms only."""
    comp_path = Path(__file__).resolve().parents[1] / "lean-m4" / "comparator.json"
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
    }
    assert expected.issubset(set(comp["theorem_names"]))
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}


def test_tier5_3kernel_log_and_s90_veripb_manifests() -> None:
    """Verify the recorded Tier-5 3-kernel Lean log (15 theorems) and 56/56 K_2 VeriPB manifests."""
    work_root = Path(__file__).resolve().parents[1] / "work"
    log_path = work_root / "tier5-lean" / "mlda_3kernel_tier5.log"
    if log_path.exists():
        txt = log_path.read_text(encoding="utf-8", errors="replace")
        for thm in (
            "DegreeSensitivity.recursive_d8_rational_exponent_cert",
            "DegreeSensitivity.heterogeneous_recurrence_growth",
            "DegreeSensitivity.weighted_d8_no_2_9_1_poly",
            "DegreeSensitivity.covering_12_5_2_ge_9",
            "DegreeSensitivity.s2_eq_90_exists_isolated_clean_pair",
            "DegreeSensitivity.s2_eq_91_exists_low_anomaly_pair",
            "DegreeSensitivity.clean_pair_euler_derivative_identity",
        ):
            assert thm in txt
        assert "con-ron kernel accepts the solution" in txt
        assert "nanoda kernel accepts the solution" in txt
        assert "Lean default kernel accepts the solution" in txt
        assert "Your solution is okay!" in txt
        assert "TIER5_3KERNEL_ALL_15_PASSED" in txt

    m_base = work_root / "tier5-s90-k2-clean-coord" / "mlda_k2_veripb_manifest.txt"
    m_wt5 = work_root / "tier5-s90-k2-caseB-wt5" / "mlda_k2B_wt5_veripb_manifest.txt"
    if m_base.exists() and m_wt5.exists():
        base_lines = [ln.strip() for ln in m_base.read_text(encoding="utf-8").splitlines() if ln.strip()]
        wt5_lines = [ln.strip() for ln in m_wt5.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert len(base_lines) == 56
        verified_base = [ln for ln in base_lines if " VERIFIED_UNSAT " in ln and "opb_sha256=" in ln and "pbp_sha256=" in ln]
        assert len(verified_base) == 54
        assert len(wt5_lines) == 2
        assert all(" VERIFIED_UNSAT " in ln and "opb_sha256=" in ln and "pbp_sha256=" in ln for ln in wt5_lines)
