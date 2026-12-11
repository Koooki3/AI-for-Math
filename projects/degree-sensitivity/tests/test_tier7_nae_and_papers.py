"""Tier-7 regression tests: NAE3 lifting, exact D=5 w=(2,1^11) hybrid exclusion
(74 VeriPB proofs + exact integer High-Walsh Farkas certificate), 23-theorem 3-kernel Lean 4
verification, and auto-generated Paper A / Paper B tables & PDFs.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import numpy as np

PROJ_ROOT = Path(__file__).resolve().parents[1]


def _popcount_parity(mask: int) -> int:
    return -1 if (mask.bit_count() & 1) else 1


def test_nae3_walsh_identity_and_two_profile_reduction() -> None:
    """Verify exact NAE3 Walsh identity and Tier-7 7->2 coupled profile reduction."""
    for x0, x1, x2 in itertools.product((0, 1), repeat=3):
        g = int((x0 or x1 or x2) and not (x0 and x1 and x2))
        s0, s1, s2 = 1 - 2 * x0, 1 - 2 * x1, 1 - 2 * x2
        assert 2 * (1 - 2 * g) == -1 + s0 * s1 + s0 * s2 + s1 * s2

    audit_path = PROJ_ROOT / "work" / "tier7-audit" / "tier7_nae_lifting_audit.json"
    assert audit_path.exists()
    data = json.loads(audit_path.read_text(encoding="utf-8"))
    summary = data["coupled_profiles_summary"]
    assert summary["pre_self_dual_count"] == 7
    assert summary["self_dual_count"] == 2
    for prof in summary["self_dual_profiles"]:
        assert prof["D"] == [1, 0, -28, -105, -162, -84, 84, 162, 105, 28, 0, -1]
        assert prof["U_delta"] == [0, -10, 0, 18]
    assert data["no_11_vertex_manifold"]["solutions_found"] == 0
    assert data["no_11_vertex_manifold"]["verified_impossible"] is True


def test_orbit41_unique_delta_high_walsh_farkas_exact_integer() -> None:
    """Independently verify the exact integer High-Walsh Farkas certificate refuting the unique Orbit #41 Delta*."""
    cert_path = PROJ_ROOT / "work" / "tier7-delta" / "orbit41_unique_delta_farkas_cert.json"
    assert cert_path.exists()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    u1 = cert["u1"]
    u3_nz = cert["u3_nonzero"]
    assert len(u1) == 11
    assert sum(u1) == -10
    assert sum(v for _, v in u3_nz) == 18
    r1 = sum(v * (v + 1) for v in u1)
    r3 = sum(v * (v - 1) for _, v in u3_nz)
    assert r1 == 2 and r3 == 4 and r1 + r3 == 6

    # Reconstruct Delta* on all 2^11 = 2048 inputs in exact integer arithmetic
    N = 1 << 11
    ys = np.arange(N, dtype=np.int64)
    delta8 = np.zeros(N, dtype=np.int64)
    for j, val in enumerate(u1):
        if val != 0:
            sign = np.where((ys >> j) & 1, -1, 1)
            delta8 += val * sign
    for triple, val in u3_nz:
        mask = (1 << triple[0]) | (1 << triple[1]) | (1 << triple[2])
        bits = np.bitwise_and(ys, mask)
        # popcount parity via xor of the 3 selected bits
        p = ((bits >> triple[0]) & 1) ^ ((bits >> triple[1]) & 1) ^ ((bits >> triple[2]) & 1)
        sign = np.where(p, -1, 1)
        delta8 += val * sign

    assert np.all(delta8 % 8 == 0)
    delta = delta8 // 8
    assert set(np.unique(delta).tolist()) == {-1, 0, 1}
    assert delta[0] == 1
    for j in range(11):
        assert delta[1 << j] == 0
    assert np.all(delta[::-1] == -delta)

    # Reconstruct Y = W_hi @ c_hi in pure exact integer arithmetic
    Y = np.zeros(N, dtype=np.int64)
    for S, c in cert["high_walsh_coeffs_nz"]:
        assert len(S) in (7, 9, 11)
        p = np.zeros(N, dtype=np.int64)
        for j in S:
            p ^= (ys >> j) & 1
        sign = np.where(p, -1, 1)
        Y += int(c) * sign

    # Check exact orthogonality to ALL 638 odd degree <= 5 Walsh characters (and even ones too, since Y is odd!)
    # Using Fast Walsh-Hadamard Transform in exact int64
    wht = Y.copy()
    h = 1
    while h < N:
        for i in range(0, N, h * 2):
            a = wht[i : i + h].copy()
            b = wht[i + h : i + 2 * h].copy()
            wht[i : i + h] = a + b
            wht[i + h : i + 2 * h] = a - b
        h *= 2
    for mask in range(N):
        if mask.bit_count() <= 5:
            assert int(wht[mask]) == 0

    # Verify exact Farkas contradiction on the y_0 = 0 half-cube (1024 antipodal pairs,
    # since both Y and h_{F_0} are odd under y -> 1 - y, so full 2048-cube values are exact 2x):
    # On Profile A (e = 0, empty defect graph S_2(F_0) = 55, self-dual):
    # - Delta*(y) = +1 => F_0(y) = 0 => h_{F_0}(y) = +1
    # - Delta*(y) = -1 => F_0(y) = 1 => h_{F_0}(y) = -1
    # - |y| in {0, 9, 10, 11} => F_0(y) = 0 (at 0, 9, 10) / 1 (at 11) => h_{F_0}(y) = +1 for |y| in {0, 9, 10}
    # - |y| in {1, 2} => F_0(y) = 1 => h_{F_0}(y) = -1
    fixed_h_half: dict[int, int] = {}
    for y in range(N):
        if (y & 1) != 0:
            continue  # half-cube y_0 = 0 (exact 1024 antipodal representatives)
        w = y.bit_count()
        req = 1 if delta[y] == 1 else (-1 if delta[y] == -1 else None)
        req2 = 1 if w in (0, 9, 10) else (-1 if w in (1, 2) else None)
        assert not (req is not None and req2 is not None and req != req2)
        val = req if req is not None else req2
        if val is not None:
            fixed_h_half[y] = val

    lhs_fixed = sum(int(Y[y]) * hval for y, hval in fixed_h_half.items())
    rhs_free = sum(abs(int(Y[y])) for y in range(N) if (y & 1) == 0 and y not in fixed_h_half)
    assert abs(lhs_fixed) == cert["lhs_fixed"] == 4068
    assert rhs_free == cert["rhs_free_abs_sum"] == 2540
    assert abs(lhs_fixed) - rhs_free == cert["margin"] == 1528
    # Full 2048-cube values are exact 2x by oddness of Y and h_{F_0}:
    assert 2 * abs(lhs_fixed) == 8136 > 5080 == 2 * rhs_free


def test_tier7_d5_74_veripb_certificates_passed() -> None:
    """Verify all 74 VeriPB 3.0.2 UNSAT proof logs for D=5 w=(2,1^11) are present and verified."""
    pb_dir = PROJ_ROOT / "work" / "tier7-pb-d5"
    summary_log = pb_dir / "mlda_d5_complete_veripb.log"
    assert summary_log.exists()
    txt = summary_log.read_text(encoding="utf-8")
    assert "TIER7_D5_VERIPB_PASSED=74/74" in txt
    assert "TIER7_D5_COMPLETE_74_VERIPB_PASSED" in txt

    vpb_logs = sorted(pb_dir.glob("*.vpb.log"))
    # All 74 distinct certified instances (excluding superseded monolithic three_neg1 if absent)
    verified = [p for p in vpb_logs if "s VERIFIED UNSATISFIABLE" in p.read_text(encoding="utf-8")]
    assert len(verified) == 74


def test_tier7_23_theorems_3kernel_lean_verified() -> None:
    """Verify comparator.json exports all 23 theorems with standard axioms only,
    and verify the Tier-7 23-theorem 3-kernel Lean 4 verification log on MLDA."""
    comp_path = PROJ_ROOT / "lean-m4" / "comparator.json"
    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    assert len(comp["theorem_names"]) == 23
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    for thm in (
        "DegreeSensitivity.constant_weight_affine_subspace_dim_le",
        "DegreeSensitivity.weighted_self_dualization_general",
        "DegreeSensitivity.nae_lifting_forced_endpoints",
        "DegreeSensitivity.nae_triple_replication_spectral_rigidity",
    ):
        assert thm in comp["theorem_names"]

    log_path = PROJ_ROOT / "work" / "tier7-lean" / "mlda_3kernel_tier7.log"
    assert log_path.exists()
    txt = log_path.read_text(encoding="utf-8", errors="replace")
    assert "TIER7_3KERNEL_ALL_23_PASSED" in txt
    assert "Your solution is okay!" in txt
    assert "con-ron kernel accepts the solution" in txt
    assert "nanoda kernel accepts the solution" in txt
    assert "Lean default kernel accepts the solution" in txt
    for thm in [
        "constant_weight_affine_subspace_dim_le",
        "weighted_self_dualization_general",
        "nae_lifting_forced_endpoints",
        "nae_triple_replication_spectral_rigidity",
    ]:
        assert thm in txt


def test_paper_generated_tables_and_compiled_pdfs() -> None:
    """Verify exact auto-generated tables and compiled Paper A / Paper B PDFs."""
    manifest_path = PROJ_ROOT / "work" / "tier7-audit" / "generated_tables_manifest.json"
    assert manifest_path.exists()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    exps = manifest["paperB_landscape"]["exact_exponents"]
    kush = math.log(6) / math.log(3)

    # Exact exponent assertions against Tier-6 review fixes
    assert abs(exps["D5_2_1x11"] - 1.645410) < 1e-5
    assert abs(exps["D6_3_1x13"] - 1.646320) < 1e-5
    assert abs(exps["D6_2x3_1x10"] - 1.656627) < 1e-5
    assert abs(exps["D8_2x8_1x5"] - 1.632469) < 1e-5
    assert abs(exps["D8_2x8_1x6"] - 1.654174) < 1e-5
    assert exps["D8_2x9_1x1"] < kush < exps["D8_2x9_1x2"]
    assert exps["D12_3x9_1x1"] < kush < exps["D12_3x9_1x4"]

    pa_app = (PROJ_ROOT / "paper-A" / "generated_manifolds_appendix.tex").read_text(encoding="utf-8")
    assert "Octahedron" in pa_app and "Icosahedron" in pa_app
    pb_tab = (PROJ_ROOT / "paper-B" / "generated_landscape_table.tex").read_text(encoding="utf-8")
    assert "1.645410" in pb_tab and "$74$ VeriPB" in pb_tab

    pa_pdf = PROJ_ROOT / "paper-A" / "main.pdf"
    pb_pdf = PROJ_ROOT / "paper-B" / "main.pdf"
    assert pa_pdf.exists() and pa_pdf.stat().st_size > 100_000
    assert pb_pdf.exists() and pb_pdf.stat().st_size > 100_000
