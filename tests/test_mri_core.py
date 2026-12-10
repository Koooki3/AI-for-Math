"""Unit tests for MRI core verification, governance, autoresearch ledger, and Lean gate."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path

from mri.autoresearch_loop import AutoresearchLedger
from mri.certificates import (
    beats_kushilevitz_exact,
    inverse_mobius_int,
    mobius_transform_int,
    verify_boolean_witness,
    verify_exact_linear_dual_infeasibility,
)
from mri.governance import write_frozen_protocol
from mri.lean_gate import audit_lean_directory


def _kushilevitz_6_3_truth_table() -> list[int]:
    """Classic Kushilevitz (n=6, deg=3, s=6) hemi-icosahedron Boolean function."""
    # Exact multilinear polynomial over R:
    # f(x1..x6) = sum_i x_i - sum_{i<j} x_i x_j + sum_{10 hemi-icosahedral triangles} x_i x_j x_k
    # The 10 triangles form a 2-(6, 3, 2) biplane / hemi-icosahedron:
    # each pair of the 6 vertices lies in exactly 2 triangles, each vertex in 5 triangles.
    triangles = [
        (0, 1, 2),
        (0, 2, 3),
        (0, 3, 4),
        (0, 4, 5),
        (0, 5, 1),
        (1, 2, 4),
        (2, 3, 5),
        (3, 4, 1),
        (4, 5, 2),
        (5, 1, 3),
    ]
    coeffs = [0] * (1 << 6)
    for i in range(6):
        coeffs[1 << i] = 1
    for i in range(6):
        for j in range(i + 1, 6):
            coeffs[(1 << i) | (1 << j)] = -1
    for a, b, c in triangles:
        coeffs[(1 << a) | (1 << b) | (1 << c)] = 1
    return inverse_mobius_int(coeffs, 6)


def test_kushilevitz_exact_verification() -> None:
    tt = _kushilevitz_6_3_truth_table()
    verdict = verify_boolean_witness(tt, 6, claimed_max_degree=3)
    assert verdict.valid, verdict.reason
    assert verdict.degree == 3
    assert verdict.sensitivity_origin == 6
    assert verdict.max_sensitivity == 6
    assert verdict.beats_kushilevitz is False
    # Round-trip exact Mobius transform
    coeffs = mobius_transform_int(tt, 6)
    assert inverse_mobius_int(coeffs, 6) == tt


def test_beats_kushilevitz_exact_boundaries() -> None:
    assert beats_kushilevitz_exact(6, 3) is False
    assert beats_kushilevitz_exact(36, 9) is False
    assert beats_kushilevitz_exact(9, 4) is False
    assert beats_kushilevitz_exact(13, 5) is False
    assert beats_kushilevitz_exact(14, 5) is True
    assert beats_kushilevitz_exact(18, 6) is False
    assert beats_kushilevitz_exact(19, 6) is True
    assert beats_kushilevitz_exact(24, 7) is True
    assert beats_kushilevitz_exact(30, 8) is True
    assert beats_kushilevitz_exact(37, 9) is True


def test_exact_farkas_verifier() -> None:
    # System: x0 + x1 = 3 with 0 <= x0, x1 <= 1 -> strictly infeasible
    ok, _, gap = verify_exact_linear_dual_infeasibility(
        a_eq=[[Fraction(1), Fraction(1)]],
        b_eq=[Fraction(3)],
        a_ub=[],
        b_ub=[],
        y_eq=[Fraction(-1)],
        y_ub=[],
        var_lb=[Fraction(0), Fraction(0)],
        var_ub=[Fraction(1), Fraction(1)],
    )
    assert ok is True
    assert gap == Fraction(1)


def test_autoresearch_ledger_and_protocol(tmp_path: Path) -> None:
    ledger = AutoresearchLedger(tmp_path / "work")
    rec = ledger.append(
        commit="abc1234",
        metric_value=13.0,
        memory_gb=0.1,
        status="keep",
        description="baseline witness",
        wall_seconds=0.5,
        verifier_sha256="deadbeef",
        trust_tier="L1_EXACT_ARITHMETIC_CERTIFIED",
    )
    assert rec.status == "keep"
    lines = (tmp_path / "work" / "results.tsv").read_text(encoding="utf-8").splitlines()
    assert len(lines) == 2
    assert lines[1].startswith("abc1234\t13.000000\t0.100\tkeep\tbaseline witness")

    digest = write_frozen_protocol(tmp_path / "protocol.json", {"task": "B5"})
    assert len(digest) == 64


def test_lean_gate_catches_sorry(tmp_path: Path) -> None:
    (tmp_path / "Bad.lean").write_text("theorem t : True := by sorry\n", encoding="utf-8")
    res = audit_lean_directory(tmp_path)
    assert res.static_clean is False
    assert any("sorry" in f for f in res.findings)
