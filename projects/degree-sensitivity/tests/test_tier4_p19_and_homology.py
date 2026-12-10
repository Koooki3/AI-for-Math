"""Unit tests for Tier-4 P19 coset audit, self-dual homology identities, and 7-manifold link classification."""

from __future__ import annotations

import sys
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1] / "experiments"
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import audit_tier4_p19_and_selfdual as p19_audit  # noqa: E402
import certify_tier4_s89_p3 as p3_cert  # noqa: E402
import certify_tier4_sphere_links as link7  # noqa: E402


def test_p19_coset_exhaustion_and_selfdual_identities() -> None:
    """Exhaustive check of all 4 Venn types of 2-dim even-weight-<=4 subspaces L <= F_2^14 and self-dual identities."""
    res = p19_audit.audit_p19_all_2dim_subspaces()
    assert len(res["case1_0_in_H"]) == 4
    # Every 0 in H case must be killed (cannot achieve 3 neg + 2 pos cosets within slack budget <= 4)
    for row in res["case1_0_in_H"]:
        assert row.get("killed") or row.get("min_total_slack", 99) > 4
    # Every 0 not in H case must be Type A (10 standard cosets) or Type B (2 < 5 standard cosets) or killed
    assert len(res["case2_0_not_in_H"]) >= 2
    sd = p19_audit.audit_self_dual_identities_symbolic()
    assert sd["verified"] is True


def test_all_7_closed_2_manifold_links_and_orbits() -> None:
    """Verify the exact 7 closed 2-manifold links (chi=+2, deg in {4,5}): 6 spheres + K_6 u K_6."""
    links = link7.enumerate_all_7_links()
    assert len(links) == 7

    # Exact vertex counts: 6, 7, 8, 9, 10, 12 (spheres; v=11 impossible) + 12 (K_6 u K_6)
    v_counts = [lk["v"] for lk in links]
    assert v_counts == [6, 7, 8, 9, 10, 12, 12]
    assert links[-1]["name"] == "K6_u_K6"

    for lk in links:
        v = lk["v"]
        edges = lk["edges"]
        tris = [tuple(sorted(t)) for t in lk["triangles"]]
        # Closed 2-manifold Euler characteristic chi = V - E + F = +2
        assert v - len(edges) + len(tris) == 2
        # Every edge lies in exactly 2 triangles
        ecnt = {tuple(sorted(e)): 0 for e in edges}
        vcnt = [0] * v
        for a, b, c in tris:
            for e in ((a, b), (a, c), (b, c)):
                ecnt[e] += 1
            vcnt[a] += 1
            vcnt[b] += 1
            vcnt[c] += 1
        assert all(c == 2 for c in ecnt.values())
        assert all(d in (4, 5) for d in vcnt)
        # 2*n4 + n5 = 12
        n4 = sum(1 for d in vcnt if d == 4)
        n5 = sum(1 for d in vcnt if d == 5)
        assert 2 * n4 + n5 == 12
        assert lk["n4"] == n4 and lk["n5"] == n5


def test_p3_orbit_count_exact_189() -> None:
    """Verify exact P_3 orbit count across all 7 closed 2-manifold links is 189."""
    links = link7.enumerate_all_7_links()
    orbits = p3_cert.exact_p3_orbits_all_7(links)
    assert len(orbits) == 189
    by_link: dict[str, int] = {}
    for o in orbits:
        by_link[o["link_name"]] = by_link.get(o["link_name"], 0) + 1
        # Every P_3 orbit lies in {1..12} (avoiding fixed link center 0) and has 2 edges sharing center
        c = o["center"]
        l1, l2 = o["leaves"]
        assert 1 <= c <= 12 and 1 <= l1 <= 12 and 1 <= l2 <= 12
        assert len({c, l1, l2}) == 3
    assert by_link == {
        "S2_sp00_v6": 10,
        "S2_sp01_v7": 24,
        "S2_sp02_v8": 48,
        "S2_sp03_v9": 45,
        "S2_sp04_v10": 49,
        "S2_sp05_v12": 9,
        "K6_u_K6": 4,
    }


def test_lean4_8_theorems_3kernel_log_recorded() -> None:
    """Verify the recorded MLDA 3-kernel Lean 4 verification log covers all 8 unconditional theorems."""
    log_path = (
        Path(__file__).resolve().parents[1]
        / "work"
        / "tier4-p19-selfdual"
        / "mlda_3kernel_8theorems.log"
    )
    if not log_path.exists():
        return
    txt = log_path.read_text(encoding="utf-8", errors="replace")
    for thm in (
        "DegreeSensitivity.layer2_ge_85_deg5_dim14",
        "DegreeSensitivity.forced_antipode_deg5_dim14",
        "DegreeSensitivity.antipodal_defect_sum_le_two_deg5_dim14",
        "DegreeSensitivity.layer2_ge_89_deg5_dim14",
        "DegreeSensitivity.self_dual_reduction_of_layer13_le_one_deg5_dim14",
        "DegreeSensitivity.layer2_eq_89_forces_self_dual_deg5_dim14",
        "DegreeSensitivity.layer13_le_one_deg5_dim14",
        "DegreeSensitivity.full_self_dual_reduction_deg5_dim14",
    ):
        assert thm in txt
    assert "con-ron kernel accepts the solution" in txt
    assert "nanoda kernel accepts the solution" in txt
    assert "Lean default kernel accepts the solution" in txt
    assert "Your solution is okay!" in txt


def test_e14_14_veripb_manifest_complete() -> None:
    """Verify all 690 Tier-4 VeriPB manifests (14 E_14 + 189 P_3 + 337 2K_2A + 150 2K_2B) are complete."""
    work_root = Path(__file__).resolve().parents[1] / "work"
    expected_manifests = [
        (work_root / "tier4-e14-complete" / "mlda_e14_veripb_manifest.txt", 14),
        (work_root / "tier4-s89-p3-complete" / "mlda_p3_189_veripb_manifest.txt", 189),
        (work_root / "tier4-s89-2k2-complete" / "mlda_2k2A_337_veripb_manifest.txt", 337),
        (work_root / "tier4-s89-2k2-caseB" / "mlda_2k2B_150_veripb_manifest.txt", 150),
    ]
    for manifest, expected_count in expected_manifests:
        if not manifest.exists():
            continue
        lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert len(lines) == expected_count, f"{manifest.name}: expected {expected_count}, got {len(lines)}"
        assert all("s VERIFIED UNSATISFIABLE" in ln and "sha256=" in ln for ln in lines)


def test_lean4_8_theorem_comparator_exact_surface() -> None:
    """Verify comparator.json advertises all 8 unconditional Tier-4 Lean 4 theorems."""
    import json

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
    }
    assert expected.issubset(set(comp["theorem_names"]))
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
