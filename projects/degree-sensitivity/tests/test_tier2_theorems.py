"""Regression & verification tests for Tier-2 DegreeSensitivity mathematical deliverables:
  1. Lean-M4 Forced Antipode + S_2 >= 85 formalization hygiene (`Challenge`/`Solution`/`comparator.json`).
  2. Exact M2 rational certificate for `S_2(f) >= 86` (`outputs/s2-ge-86-m2-certificate.json`).
  3. Exact shift-derivative equivalence for `degsens.certified_sat.minimal_forbidden_subsets`.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

from degsens.certified_sat import minimal_forbidden_subsets

PROJ_DIR = Path(__file__).resolve().parents[1]


def test_lean_m4_solution_and_modules_clean():
    """Verify lean-m4/Solution.lean and all lean-m4/DegreeSensitivity/*.lean have zero sorry/admit/native_decide."""
    lean_m4 = PROJ_DIR / "lean-m4"
    assert (lean_m4 / "Challenge.lean").exists()
    assert (lean_m4 / "Solution.lean").exists()
    comp = json.loads((lean_m4 / "comparator.json").read_text(encoding="utf-8"))
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert "DegreeSensitivity.forced_antipode_deg5_dim14" in comp["theorem_names"]
    assert "DegreeSensitivity.layer2_ge_85_deg5_dim14" in comp["theorem_names"]

    checked_files = [lean_m4 / "Solution.lean", lean_m4 / "DegreeSensitivity.lean"] + sorted(
        (lean_m4 / "DegreeSensitivity").glob("*.lean")
    )
    assert len(checked_files) >= 12
    for fp in checked_files:
        text = fp.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
        no_line = re.sub(r"--[^\n]*", "", no_block)
        assert not re.search(r"\bsorry\b", no_line), f"Forbidden sorry in {fp.name}"
        assert not re.search(r"\badmit\b", no_line), f"Forbidden admit in {fp.name}"
        assert not re.search(r"\bnative_decide\b", no_line), f"Forbidden native_decide in {fp.name}"


def test_s2_ge_86_m2_certificate_complete():
    """Verify the zero-float M2 exact certificate for S_2(f) >= 86 is complete and consistent."""
    cert_path = PROJ_DIR / "outputs" / "s2-ge-86-m2-certificate.json"
    assert cert_path.exists()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    assert data["all_certified"] is True
    for k in ("cert1a_S13_eq_0", "cert1b_S3_ge_186", "cert1c_S3_le_186"):
        assert data["stage1_n14"][k]["ok"] is True
    assert data["stage2_n13"]["certified_killed_count"] == 20
    assert all(c["cert"]["ok"] is True for c in data["stage2_n13"]["certs"])
    surv = data["stage2_n13"]["survivors"]
    assert [s[3] for s in surv["0"]] == [141]
    assert [s[3] for s in surv["1"]] == [147]
    assert [s[3] for s in surv["2"]] == [152]
    assert [s[3] for s in surv["3"]] == [158]
    assert all(len(surv[str(d)]) == 0 for d in (4, 5, 6))
    assert data["stage3_n12"]["direct_ok"] is True
    assert data["stage3_n12"]["direct_certs"]["S2_60"]["ok"] is True
    assert data["stage3_n12"]["direct_certs"]["S2_61"]["ok"] is True


def test_shift_derivative_exact_equivalence():
    """Verify minimal_forbidden_subsets shift-derivatives characterize weighted degree <= D exactly."""
    weights = (2, 1, 1, 1)
    max_deg = 2
    min_forb = minimal_forbidden_subsets(weights, max_deg)
    # Minimal subsets of weight > 2: {0,1}, {0,2}, {0,3}, {1,2,3} -> 4 subsets
    assert len(min_forb) == 4
    # Exhaustively check equivalence on random + boundary Boolean functions on 4 bits
    for tt_int in (0b0000_0000_0000_0000, 0b0111_1000_1110_0001, 0b0110_1001_1001_0110, 0b0111_1110_0111_1110):
        tt = [(tt_int >> x) & 1 for x in range(16)]
        # Full Mobius transform
        mob = list(tt)
        for b in range(4):
            for x in range(16):
                if x & (1 << b):
                    mob[x] -= mob[x ^ (1 << b)]
        mob_ok = all(
            mob[x] == 0
            for x in range(16)
            if sum(weights[i] for i in range(4) if (x >> i) & 1) > max_deg
        )
        # Shift-derivative check
        deriv_ok = True
        for s_mask in min_forb:
            s_bits = [i for i in range(4) if (s_mask >> i) & 1]
            s_len = len(s_bits)
            other_bits = [i for i in range(4) if not ((s_mask >> i) & 1)]
            for y_i in range(1 << len(other_bits)):
                y_mask = sum((1 << other_bits[j]) for j in range(len(other_bits)) if (y_i >> j) & 1)
                acc = 0
                for t_i in range(1 << s_len):
                    t_mask = sum((1 << s_bits[j]) for j in range(s_len) if (t_i >> j) & 1)
                    sgn = 1 if ((s_len - t_i.bit_count()) & 1) == 0 else -1
                    acc += sgn * tt[y_mask | t_mask]
                if acc != 0:
                    deriv_ok = False
                    break
        assert mob_ok == deriv_ok
