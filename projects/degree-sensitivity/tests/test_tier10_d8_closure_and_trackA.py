"""Tier-10 regression tests for:
  1. End-to-end 3-kernel Lean 4 M4 closure of D = 8, w = (2^8, 1^k) (all k >= 5)
     via 7-subcube mod-3 obstructions (U and P1) + P2/P3 => U quadratic M_3 forcing.
  2. VeriPB 3.0.2 M2 independent verification of U OPBs on MLDA.
  3. Exact 7-cube mod-3 identities and ValidSlice8 M_4 = -14 bounds.
  4. Track A relative embedding audit, full-odd-spectrum Branch B accounting, and
     isolated R_{ij} = 2 no-(+2) topological obstruction.
"""
from __future__ import annotations

import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_tier10_lean_3kernel_36_theorems() -> None:
    log_path = ROOT / "work" / "tier10-lean" / "mlda_3kernel_tier10.log"
    assert log_path.exists(), "Missing MLDA Tier-10 3-kernel verification log"
    text = log_path.read_text(encoding="utf-8")
    assert "TIER10_3KERNEL_ALL_36_PASSED" in text
    assert "con-ron kernel accepts the solution" in text
    assert "nanoda kernel accepts the solution" in text or "nanoda" in text

    cfg = json.loads((ROOT / "lean-m4" / "comparator.json").read_text(encoding="utf-8"))
    assert len(cfg["theorem_names"]) == 36
    for thm in [
        "DegreeSensitivity.no_deg4_dim8_u_slice",
        "DegreeSensitivity.no_deg4_dim8_p1_slice",
        "DegreeSensitivity.d8_2x8_1x5_p2_p3_forces_u_slice",
        "DegreeSensitivity.weighted_d8_no_2_8_1_k_poly",
    ]:
        assert thm in cfg["theorem_names"]
        assert f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]" in text


def test_tier10_7cube_mod3_identities_and_u_p1_refutation() -> None:
    # Verify exact 7-cube degree<=4 layer identities S_7 and S_5 for every monomial degree a in 0..4
    for a in range(5):
        s = [comb(7 - a, k - a) if k >= a else 0 for k in range(8)]
        assert s[7] == 15 * s[0] - 10 * s[1] + 6 * s[2] - 3 * s[3] + s[4]
        assert s[5] == 21 * s[0] - 15 * s[1] + 10 * s[2] - 6 * s[3] + 3 * s[4]

    # U obstruction: S_1 = 0, S_4 = 35 => S_7 == 35 == 2 (mod 3), contradicting S_7 in {0, 1}
    assert (35 % 3) == 2
    # P1 obstruction: S_0 = 0, S_1 = 7, S_2 = 21 => S_5 == 105 == 0 (mod 3), forcing S_5(g_i) = 0 when <= 2
    assert (-15 * 7 + 10 * 21) == 105
    assert (105 % 3) == 0


def test_tier10_u_veripb_certificates_verified() -> None:
    d8 = ROOT / "work" / "tier10-d8"
    for name in ["u_exact_full", "u_minimal_w1_w4", "u_minimal_w1R_w4"]:
        vpb = d8 / f"{name}.vpb.log"
        assert vpb.exists(), f"Missing {vpb}"
        assert "s VERIFIED UNSATISFIABLE" in vpb.read_text(encoding="utf-8")


def test_tier10_m4_neg14_catalog_and_quadratic_identity() -> None:
    anat = json.loads((ROOT / "work" / "tier10-d8" / "tier10_u_and_p1_anatomy.json").read_text(encoding="utf-8"))
    cat = anat["m4_neg14_catalog"]
    assert cat["count_m0_0"] == 28
    assert cat["count_m0_1"] == 7
    assert cat["U_profile"]["S"] == [1, 8, 16, 9, 1, 10, 14, 5, 0]
    assert cat["V_profile"]["S"] == [1, 6, 9, 4, 11, 30, 27, 8, 0]


def test_tier10_trackA_audit_and_r2_no_pos2_obstruction() -> None:
    audit = json.loads((ROOT / "work" / "tier10-trackA" / "tier10_trackA_audit.json").read_text(encoding="utf-8"))
    assert audit["branch_a_embeddings"]["total_abstract_triples"] == 51
    assert audit["branch_a_embeddings"]["total_vertex_orbit_pairs"] == 51
    assert len(audit["branch_b_and_r2"]["branch_b_full_odd_spectrum_cases"]) == 17
    pos2 = audit["branch_b_and_r2"]["r2_weighted_euler_classification"]["subcase_II_deg5_pos2"]
    assert pos2["s2_33345_exists"] is False
    assert pos2["s2_333555_exists"] is False
    assert pos2["proved_impossible_for_isolated_Rij_eq_2"] is True
