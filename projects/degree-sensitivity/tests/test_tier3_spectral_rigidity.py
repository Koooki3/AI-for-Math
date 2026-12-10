"""Tier-3 regression & exact verification tests for Antipodal Spectral Rigidity,
Even-Spectrum Rigidity (240 -> 29 -> 12), P21 8-edge simple-graph obstruction,
w=(2,1^11) cubic-derivative Fourier energy identities, and Lean-M4 6-theorem surface.
"""

from __future__ import annotations

import json
import pathlib
import re
from math import comb

ROOT = pathlib.Path(__file__).resolve().parents[1]


def _enumerate_240_base_profiles() -> list[dict]:
    """Exact integer enumeration of all 240 base profiles with S0=0, S1=14, S14=1, deg<=5."""
    n = 14
    profiles = []
    # M_0 = 0, M_1 = 14; S_k = sum_{j=0}^5 C(14-j, k-j) M_j
    # Free integers: M_2 = S_2 - 182, M_3, M_4, M_5 with M_0+M_1+M_2+M_3+M_4+M_5 = 1
    # S_2 in [0, 91] => M_2 in [-182, -91].
    # Better: use exact Fourier A_0..A_5 parameterized by S_2, S_3, S_13 (all 3 integers determine A_0..A_5!):
    # Wait: S_k = (16*C(14,k) - sum_j A_j K_k(j)) / 32.
    # For general (e, t, a):
    for e in range(92):
        for t in range(15):
            for a in range(-20, 21):
                A = [
                    a,
                    16 - a + 2 * e + 2 * t,
                    -2 * a - 4 * t,
                    -104 + 2 * a - 4 * e,
                    a + 4 * t,
                    104 - a + 2 * e - 2 * t,
                ]
                S = []
                ok = True
                for k in range(n + 1):
                    rhs = sum(
                        A[j] * sum(((-1) ** idx) * comb(j, idx) * comb(n - j, k - idx) for idx in range(min(j, k) + 1))
                        for j in range(6)
                    )
                    num = 16 * comb(n, k) - rhs
                    if num % 32 != 0:
                        ok = False
                        break
                    sk = num // 32
                    if not (0 <= sk <= comb(n, k)):
                        ok = False
                        break
                    S.append(sk)
                if ok:
                    profiles.append({
                        "S": S,
                        "e": e,
                        "t": t,
                        "a": a,
                        "A": A,
                        "R_budget": 30 - 12 * (e + t) - (a - 1) * (a - 2),
                        "is_self_dual": all(S[k] + S[n - k] == comb(n, k) for k in range(n + 1)),
                    })
    return profiles


def test_tier3_240_to_29_to_12_exact_collapse():
    """Verify exact integer collapse 240 -> 29 (Parseval) -> 12 (Even-Spectrum Triangle + Local Incidence)."""
    profiles = _enumerate_240_base_profiles()
    assert len(profiles) == 240

    def L_min(A_val: int, count: int) -> int:
        q, r = divmod(abs(A_val), count)
        return (count - r) * q * q + r * (q + 1) * (q + 1)

    # 1. Exact Parseval lower bound reduces 240 -> 29 (all with e + t <= 2, S_2 >= 89)
    fourier_29 = [
        p for p in profiles
        if sum(L_min(p["A"][j], comb(14, j)) for j in range(6)) <= 256
    ]
    assert len(fourier_29) == 29
    assert all(p["e"] + p["t"] <= 2 for p in fourier_29)
    assert all(p["S"][2] >= 89 for p in fourier_29)
    assert all(p["R_budget"] >= 0 for p in fourier_29)

    # 2. Pure-algebra Even-Spectrum Triangle Inequality + Local Antipodal Incidence reduces 29 -> 12!
    #    - 16*|a| + 1[a>0 and t>=1] <= 28 + 6*a - 12*e - 4*t
    #    - t >= 1 => 16 <= 2*A_4 + R_budget
    algebra_12 = []
    for p in fourier_29:
        e, t, a, R = p["e"], p["t"], p["a"], p["R_budget"]
        rhs = 28 + 6 * a - 12 * e - 4 * t
        strict = 1 if (a > 0 and t >= 1) else 0
        if 16 * abs(a) + strict > rhs:
            continue
        if t >= 1 and 2 * p["A"][4] + R < 16:
            continue
        algebra_12.append(p)

    assert len(algebra_12) == 12
    # S_2 = 89 collapses to the UNIQUE self-dual profile (89, 218, 258, 268) with E_even <= 4 < 16
    s2_89 = [p for p in algebra_12 if p["S"][2] == 89]
    assert len(s2_89) == 1
    assert s2_89[0]["S"][2:6] == [89, 218, 258, 268]
    assert s2_89[0]["is_self_dual"] is True
    assert 28 + 6 * s2_89[0]["a"] - 12 * s2_89[0]["e"] - 4 * s2_89[0]["t"] == 4 < 16

    # S_13 = 2 collapses to ONLY the two profiles (91, 231, 287, 274) and (91, 232, 296, 310)
    s13_2 = sorted([p["S"][2:6] for p in algebra_12 if p["t"] == 2])
    assert s13_2 == [[91, 231, 287, 274], [91, 232, 296, 310]]


def test_p21_no_8_edge_simple_graph_deg_0_4_8():
    """Verify the elementary graph-theory obstruction killing P21 (a=0, S13=2, E_even=16):
    No 8-edge simple graph on 12 vertices has all vertex degrees in {0, 4, 8}.
    """
    # Check all integer degree sequences (d_1 >= ... >= d_12) with d_i in {0, 4, 8} and sum = 16:
    valid_deg_seqs = []
    for n8 in range(3):
        for n4 in range(5):
            if 8 * n8 + 4 * n4 == 16 and n8 + n4 <= 12:
                seq = [8] * n8 + [4] * n4 + [0] * (12 - n8 - n4)
                # Havel-Hakimi graphic check for simple graph:
                rem = [x for x in seq if x > 0]
                graphic = True
                while rem:
                    rem.sort(reverse=True)
                    d = rem.pop(0)
                    if d > len(rem):
                        graphic = False
                        break
                    for i in range(d):
                        rem[i] -= 1
                        if rem[i] < 0:
                            graphic = False
                            break
                    if not graphic:
                        break
                    rem = [x for x in rem if x > 0]
                if graphic:
                    valid_deg_seqs.append(seq)
    assert valid_deg_seqs == []


def test_w2_1_11_cubic_derivative_energy_bounds():
    """Verify exact layer support and Parseval energy bounds for w=(2,1^11), D=5."""
    S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
    S1 = [1, 11, 27, 15, 13, 141, 321, 317, 150, 28, 0, 0]
    lb = sum(abs(S1[k] - S0[k]) for k in range(12))
    ub = sum(min(S1[k] + S0[k], 2 * comb(11, k) - S1[k] - S0[k]) for k in range(12))
    assert lb == 760
    assert ub == 1436
    assert (lb + 31) // 32 == 24
    assert ub // 32 == 44


def test_lean_m4_six_theorem_surface_integrity():
    """Verify lean-m4 advertises all 6 theorems with zero sorry/native_decide in Solution."""
    lean_dir = ROOT / "lean-m4"
    comp = json.loads((lean_dir / "comparator.json").read_text(encoding="utf-8"))
    expected_theorems = {
        "DegreeSensitivity.layer2_ge_85_deg5_dim14",
        "DegreeSensitivity.forced_antipode_deg5_dim14",
        "DegreeSensitivity.antipodal_defect_sum_le_two_deg5_dim14",
        "DegreeSensitivity.layer2_ge_89_deg5_dim14",
        "DegreeSensitivity.self_dual_reduction_of_layer13_le_one_deg5_dim14",
        "DegreeSensitivity.layer2_eq_89_forces_self_dual_deg5_dim14",
    }
    assert expected_theorems.issubset(set(comp["theorem_names"]))
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert comp["enable_nanoda"] is True

    # Verify ZERO sorry and ZERO native_decide across all proof modules (excluding Challenge.lean)
    for lean_file in sorted((lean_dir / "DegreeSensitivity").glob("*.lean")) + [lean_dir / "Solution.lean"]:
        txt = lean_file.read_text(encoding="utf-8")
        # Strip block comments `/- ... -/` and line comments `-- ...`
        no_blocks = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        code = "\n".join(ln.split("--")[0] for ln in no_blocks.splitlines())
        assert "sorry" not in code, f"Found sorry in {lean_file.name}"
        assert "native_decide" not in code, f"Found native_decide in {lean_file.name}"
        assert "axiom " not in code, f"Found custom axiom in {lean_file.name}"

    # Verify private manuscript exists
    assert (ROOT / "paper" / "main.tex").exists()
    assert (ROOT / "paper" / "references.bib").exists()
    assert (ROOT / "docs" / "05-competitor-audit-towell26.md").exists()
