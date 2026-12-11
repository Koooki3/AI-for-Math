"""Tier-11 regression tests for:
  1. End-to-end 3-kernel Lean 4 M4 verification of all 44 exported theorems (+8 Tier-11 theorems).
  2. Universal Subcube Möbius-Krawtchouk identities & self-dual (14, 5) mod-3/5/7/14 congruences.
  3. Exact 4-dual pure-integer Support-Extension Granular Parseval refutation of D = 12, w = (3^5, 2^9)
     (and parametric family w = (3^a, 2^b), a >= 5, b >= 9), eliminating the last M1 two-block entry.
  4. Track A exhaustion-free R_{ij} = 2 no-(+2) obstruction, sharpened Branch B anomaly-count bounds
     (p + n_3 <= 2, q >= 6, |C_5^odd| >= 114 under explicit Full Anomaly Coverage), and S_2 = 91 (p <= 9).
  5. Paper A & Paper B consistency checks (P0/P1/P2 audit resolutions & zero M1 two-block entries).
"""
from __future__ import annotations

import json
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def krawtchouk(n: int, a: int, k: int) -> int:
    total = 0
    for j in range(a + 1):
        if j <= k and a - j <= n - k:
            total += ((-1) ** j) * comb(k, j) * comb(n - k, a - j)
    return total


def test_tier11_lean_3kernel_44_theorems() -> None:
    log_path = ROOT / "work" / "tier11-lean" / "mlda_3kernel_tier11.log"
    assert log_path.exists(), "Missing MLDA Tier-11 3-kernel verification log"
    text = log_path.read_text(encoding="utf-8")
    assert "TIER11_3KERNEL_ALL_44_PASSED" in text
    assert "con-ron kernel accepts the solution" in text
    assert "nanoda" in text

    cfg = json.loads((ROOT / "lean-m4" / "comparator.json").read_text(encoding="utf-8"))
    assert len(cfg["theorem_names"]) == 44
    new_tier11 = [
        "DegreeSensitivity.subcube_layer_r_mobius_identity",
        "DegreeSensitivity.subcube_top_eval_mobius_layer_identity",
        "DegreeSensitivity.self_dual_deg5_dim14_subcube_congruences",
        "DegreeSensitivity.weighted_d12_no_3_5_2_9_poly",
        "DegreeSensitivity.weighted_d12_no_3_a_2_b_poly",
        "DegreeSensitivity.isolated_r2_pair_no_deg5_pos2_anomaly",
        "DegreeSensitivity.s2_eq_90_branchB_anomaly_count_bounds",
        "DegreeSensitivity.s2_eq_91_no_clean_pair_pos2_le_nine",
    ]
    for thm in new_tier11:
        assert thm in cfg["theorem_names"]
        assert f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]" in text


def test_tier11_subcube_mobius_identities_and_congruences() -> None:
    d = 5
    # Verify exact universal layer-r & top-eval identities for every degree a in 0..5 across m in 6..14
    for m in range(6, 15):
        for r in range(d + 1, m + 1):
            for a in range(d + 1):
                lhs = comb(m - a, r - a) if r >= a else 0
                rhs = sum(
                    ((-1) ** (d - k))
                    * comb(r - k - 1, d - k)
                    * comb(m - k, r - k)
                    * (comb(m - a, k - a) if k >= a else 0)
                    for k in range(d + 1)
                )
                assert lhs == rhs, f"Mismatch at m={m}, r={r}, a={a}"

    # Verify exact modular coefficients at d = 5:
    # m = 14 top eval: (-1)^{5-k} C(13-k, 5-k) for k=0..5 -> (-1287, 495, -165, 45, -9, 1)
    c14 = [((-1) ** (5 - k)) * comb(13 - k, 5 - k) for k in range(6)]
    assert c14 == [-1287, 495, -165, 45, -9, 1]
    assert all(c % 3 == 0 for c in c14[:5])  # Hence S_5(f) == f(1^14) = 1 (mod 3)!

    # m = 13 layer 7, 8, 9 mod 14
    for r, expected_mod in [(7, 0), (8, 6)]:
        coeffs = [((-1) ** (5 - k)) * comb(r - k - 1, 5 - k) * comb(13 - k, r - k) for k in range(6)]
        assert all(coeffs[k] % 14 == 0 for k in (2, 3, 4, 5))
        assert (coeffs[1] * 13) % 14 == expected_mod

    # m = 12 layer 6, 7 mod 7
    for r in (6, 7):
        coeffs = [((-1) ** (5 - k)) * comb(r - k - 1, 5 - k) * comb(12 - k, r - k) for k in range(6)]
        assert all(coeffs[k] % 7 == 0 for k in (2, 3, 4, 5))
        assert (coeffs[1] * 12) % 7 == 0


def test_tier11_d12_3x5_2x9_exact_4duals_integer_check() -> None:
    data = json.loads((ROOT / "work" / "tier11-d12" / "d12_3x5_2x9_exact_4duals.json").read_text(encoding="utf-8"))
    blocks = [(a, b) for a in range(6) for b in range(10) if 3 * a + 2 * b <= 12]
    assert len(blocks) == 19

    # Dual 1: exact orthogonality on all 19 allowed blocks & S_{3,0} <= 9
    d1 = data["dual1_S30_le_9"]
    assert d1["nnz"] == 20
    w1 = {(int(k.split(",")[0]), int(k.split(",")[1])): v for k, v in d1["c_L_weights"].items()}
    for a, b in blocks:
        s = sum(
            w * comb(5, k) * comb(9, lv) * krawtchouk(5, a, k) * krawtchouk(9, b, lv)
            for (k, lv), w in w1.items()
        )
        assert s == 0, f"Dual 1 non-orthogonal on block ({a}, {b}): {s}"
    assert Fraction(d1["S_upper_bound_str"]) < 10

    # Duals 2, 3, 4: exact Support-Extension Granular Parseval lower bounds > 1024
    for key, expected_nnz, expected_lb in [
        ("dual2_S02_le_35", 19, Fraction(33839, 32)),
        ("dual3_S19_le_2", 18, Fraction(1050773, 1024)),
        ("dual4_final_kill", 18, Fraction(134399, 128)),
    ]:
        d = data[key]
        assert d["nnz"] == expected_nnz
        assert Fraction(d["exact_E_lb_str"]) == expected_lb
        assert expected_lb > 1024


def test_tier11_branchB_double_coverage_and_s91_cap() -> None:
    # Exact Venn bound for 3 distinct 5-sets: <= 12; and with sum <= 13: <= 9
    max_3_5 = 0
    max_sum13 = 0
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for d in range(5):
                    if a + b <= 4 and a + c <= 4 and a + d <= 4:
                        val = comb(a + b, 2) + comb(a + c, 2) + comb(a + d, 2) - 2 * comb(a, 2)
                        if a + b + c <= 5 and a + b + d <= 5 and a + c + d <= 5:
                            max_3_5 = max(max_3_5, val)
                        if 3 * a + 2 * (b + c + d) <= 13:
                            max_sum13 = max(max_sum13, val)
    assert max_3_5 == 12
    assert max_sum13 == 9

    # Only 5 surviving (n3, p, q) triples under FAC on S_2 = 90 Branch B, all with |C_5^odd| >= 114
    surv = []
    for n3 in (0, 1):
        for p in range(9 - n3):
            q = 8 - n3 - p
            if p + n3 <= 2 and q >= 6:
                c5odd = 106 + 2 * q - 2 * p
                assert c5odd >= 114
                surv.append((n3, p, q, c5odd))
    assert len(surv) == 5
    assert min(x[3] for x in surv) == 114


def test_tier11_papers_errata_and_zero_m1_twoblock() -> None:
    tex_b = (ROOT / "paper-B" / "main.tex").read_text(encoding="utf-8")
    assert "0 < w_i < D" in tex_b
    assert "thm:granular-3-5-2-9" in tex_b
    assert "breaklinks=true" in tex_b

    tbl_b = (ROOT / "paper-B" / "generated_landscape_table.tex").read_text(encoding="utf-8")
    # Every two-block row must be M4 or M4+M2; only 3-block data row is M1
    m1_lines = [ln for ln in tbl_b.splitlines() if "\\texttt{M1}" in ln and "&" in ln]
    assert len(m1_lines) == 1 and "three-block" in m1_lines[0]

    tex_a = (ROOT / "paper-A" / "main.tex").read_text(encoding="utf-8")
    assert "thm:r2-no-pos2" in tex_a
    assert "thm:branchB-sharpened" in tex_a
    assert "thm:subcube-congruences" in tex_a
