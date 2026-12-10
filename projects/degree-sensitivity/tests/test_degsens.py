"""Independent verification test suite for Project A (DegreeSensitivity)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.symmetrization_lp import analyze_univariate  # noqa: E402
from degsens.terwilliger_sdp import (  # noqa: E402
    build_terwilliger_blocks,
    pair_moments_from_truth_table,
    terwilliger_integer_coeff,
)
from degsens.witnesses import (  # noqa: E402
    verify_all_baselines,
    witness_6_3_kushilevitz,
    witness_9_4,
)
from mri.lean_gate import audit_lean_directory  # noqa: E402


def test_all_exact_witness_baselines() -> None:
    res = verify_all_baselines()
    assert res["w_3_2"].degree == 2 and res["w_3_2"].max_sensitivity == 3
    assert res["w_6_3_kushilevitz"].degree == 3 and res["w_6_3_kushilevitz"].max_sensitivity == 6
    assert res["w_9_4"].degree == 4 and res["w_9_4"].max_sensitivity == 9


def test_exact_univariate_farkas_bounds() -> None:
    for d, first_infeas in ((2, 4), (3, 7), (4, 11), (5, 16), (6, 22)):
        u = analyze_univariate(first_infeas, d, check_milp=False, extract_farkas=True)
        assert u.lp_feasible is False
        assert u.farkas_certified is True, f"Expected exact rational Farkas certificate for (n={first_infeas}, d={d})"


def test_terwilliger_psd_and_harmonic_degree_zeroing_on_real_witnesses() -> None:
    for n, d, tt in (witness_6_3_kushilevitz(), witness_9_4()):
        m = pair_moments_from_truth_table(tt, n)
        for r, blk in enumerate(build_terwilliger_blocks(n, m)):
            eigs = np.linalg.eigvalsh(blk)
            assert float(eigs[0]) >= -1e-11, f"Non-PSD Terwilliger block r={r} on ({n},{d}): {eigs[0]}"
        for r in range(1, n // 2 + 1):
            size = n - 2 * r + 1
            mhat = np.zeros((size, size))
            for a, i in enumerate(range(r, n - r + 1)):
                ci = math.comb(n - 2 * r, i - r)
                for b, j in enumerate(range(r, n - r + 1)):
                    cj = math.comb(n - 2 * r, j - r)
                    s = sum(
                        terwilliger_integer_coeff(n, r, i, j, t) * m[(i, j, t)]
                        for t in range(max(0, i + j - n), min(i, j) + 1)
                    )
                    mhat[a, b] = s / (ci * cj)
            if r > d:
                assert float(np.max(np.abs(mhat))) < 1e-12
            else:
                order = d - r + 1
                if size > order:
                    for b in range(size):
                        diffs = np.diff(mhat[:, b], n=order)
                        assert float(np.max(np.abs(diffs))) < 1e-11


def test_b4_exact_elementary_obstruction() -> None:
    # Verify exact arithmetic in our 8-line proof of B_4 = 9 (killing (10,4)):
    # |H| = C(10,3) * 5/12 = 50; pair degree lambda_2 = 3*50 / C(10,2) = 10/3 not in Z;
    # link edges e = 3*50 / 10 = 15 on 9 vertices; min sum d_u^2 = 6*3^2 + 3*4^2 = 102;
    # Mantel link count |H| = 10*e - sum d_u^2 <= 150 - 102 = 48 < 50.
    h_size = Fraction(math.comb(10, 3) * 5, 12)
    assert h_size == 50
    lam2 = Fraction(3 * h_size, math.comb(10, 2))
    assert lam2 == Fraction(10, 3) and lam2.denominator != 1
    e_link = Fraction(3 * h_size, 10)
    assert e_link == 15
    min_sum_sq = 6 * (3**2) + 3 * (4**2)
    assert 10 * e_link - min_sum_sq == 48 < h_size


def test_lean_challenge_static_hygiene() -> None:
    lean_dir = Path(__file__).resolve().parents[1] / "lean"
    audit = audit_lean_directory(lean_dir)
    assert audit.files_scanned >= 4
    assert audit.static_clean is True, audit.findings


def test_weighted_comp_r2026_and_exact_lp_farkas_nogo() -> None:
    from degsens.weighted_comp import r2026_outer_g8, solve_weighted_outer_milp
    from mri.certificates import verify_weighted_outer_witness

    tt, w, d = r2026_outer_g8()
    v = verify_weighted_outer_witness(tt, w, claimed_max_wdeg=d)
    assert v.valid and v.weighted_degree == 7 and v.sensitivity_origin == 8

    # Exact rational Farkas infeasibility on w=(3,2,2,1,1), D=5 (M2_EXACT_CERTIFIED)
    res = solve_weighted_outer_milp((3, 2, 2, 1, 1), 5, time_limit_sec=5.0, certify_lp_farkas=True)
    assert res.status == "LP_EXACT_INFEASIBLE"
    assert res.math_tier == "M2_EXACT_CERTIFIED"


def test_forced_antipode_14_5_certificate_integrity() -> None:
    import json

    cert_path = Path(__file__).resolve().parents[1] / "outputs" / "forced-antipode-14-5-m2-certificate.json"
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    assert data["all_steps_m2_exact_certified"] is True
    assert data["step1a_S2_eq_91"]["ok"] is True
    assert data["step1b_S13_eq_0"]["ok"] is True
    assert data["step2a_S3_ge_224"]["ok"] is True
    assert data["step2b_S3_le_224"]["ok"] is True
    assert data["step3_rigidity_psd"]["ok"] is True
    # Exact SOS threshold arithmetic check: 48048 * (5/39) = 6160; threshold 6161/48048 gives SOS < 1 => 0
    assert Fraction(48048) * Fraction(5, 39) == 6160
    ub = -Fraction(data["step3_rigidity_psd"]["proven_lb_str"])
    assert ub < Fraction(6161, 48048)
    assert Fraction(48048) * ub - 6160 < 1
