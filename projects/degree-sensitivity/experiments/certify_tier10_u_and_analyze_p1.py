#!/usr/bin/env python3
"""Tier-10:
1. Export exact pure-integer OPB models for:
   - U_full: U = (1, 8, 16, 9, 1, 10, 14, 5, 0) with X_{0,1,2,3}=1 (176 free binary vars, 98 eqs)
   - U_min:  ONLY deg<=4 + X_{0,1,2,3}=1 (all other w4=0) + w1_all=1 (178 free binary vars, 93 eqs)
   - U_minR: ONLY deg<=4 + X_{0,1,2,3}=1 (all other w4=0) + w1_R=1 (182 free binary vars, 93 eqs)
2. Deep zero-slack spectral audit of ALL 5 surviving S_5 x S_3 profiles of P1
   (every one has min_E = 64 = Parseval cap => ZERO slack in every (u, v) block!).
"""

from __future__ import annotations

import json
import math
from pathlib import Path

PROJ_ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = PROJ_ROOT / "work" / "tier10-d8"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def kraw(n: int, b: int, ell: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(ell, r) * math.comb(n - ell, b - r)
        for r in range(b + 1)
        if 0 <= r <= ell and 0 <= b - r <= n - ell
    )


def export_opb(path: Path, fixed: dict[int, int], layer_sums: dict[int, int], degs: tuple[int, ...] = (5, 6, 7, 8)) -> dict:
    """Export exact pure-integer OPB for 8-var deg<=4 Boolean function with given fixed entries and layer sums."""
    free_masks = [x for x in range(256) if x not in fixed]
    var_of = {x: i + 1 for i, x in enumerate(free_masks)}
    eqs: list[tuple[list[tuple[int, int]], int]] = []

    # Layer sums
    for k, target in sorted(layer_sums.items()):
        terms = []
        rhs = target
        for x in range(256):
            if x.bit_count() == k:
                if x in fixed:
                    rhs -= fixed[x]
                else:
                    terms.append((1, var_of[x]))
        if terms:
            eqs.append((terms, rhs))
        else:
            assert rhs == 0

    # Higher-order Möbius vanishing (|mask| in degs)
    for mask in range(256):
        bc = mask.bit_count()
        if bc in degs:
            terms = []
            rhs = 0
            sub = mask
            while True:
                coeff = 1 if (bc - sub.bit_count()) % 2 == 0 else -1
                if sub in fixed:
                    rhs -= coeff * fixed[sub]
                else:
                    terms.append((coeff, var_of[sub]))
                if sub == 0:
                    break
                sub = (sub - 1) & mask
            if terms:
                eqs.append((terms, rhs))
            else:
                assert rhs == 0

    n_vars = len(free_masks)
    n_eq = len(eqs)
    lines = [f"* #variable= {n_vars} #constraint= {n_eq} #equal= {n_eq} intsize= 32"]
    for terms, rhs in eqs:
        parts = [f"{c:+d} x{v}" for c, v in terms]
        lines.append(" ".join(parts) + f" = {rhs} ;")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return {"path": str(path), "n_vars": n_vars, "n_eq": n_eq}


def analyze_p1_five_zero_slack_profiles() -> dict:
    """Inspect exact bi-graded Walsh sums A_{u,v} for all 5 surviving S_5 x S_3 profiles of P1.
    Since min_E = 64 = Parseval cap, EVERY block (u, v) has ZERO slack:
    all N_{u,v} integer coefficients z_T in block (u, v) lie strictly in {q, q+1} (or {-q-1, -q})!
    """
    anat = json.loads((OUT_DIR / "tier10_u_and_p1_anatomy.json").read_text(encoding="utf-8"))
    samples = anat["P1_S5xS3_bigraded_parseval"]["samples"]
    assert len(samples) == 5

    results = []
    for idx, rec in enumerate(samples):
        Si = {tuple(int(x) for x in k.split(",")): v for k, v in rec["S_ab"].items()}
        blocks = {}
        print(f"\n=== P1 S5xS3 Zero-Slack Profile #{idx + 1} (S(4,0..2)={Si[(4,0)]},{Si[(4,1)]},{Si[(4,2)]}, S(5,0..1)={Si[(5,0)]},{Si[(5,1)]}) ===")
        for u in range(6):
            for v in range(4):
                if u + v <= 4:
                    raw = 0
                    for a in range(6):
                        for b in range(4):
                            cap = math.comb(5, a) * math.comb(3, b)
                            raw += (cap - 2 * Si[(a, b)]) * kraw(5, u, a) * kraw(3, v, b)
                    assert raw % 32 == 0
                    Auv = raw // 32
                    Nuv = math.comb(5, u) * math.comb(3, v)
                    q, r = divmod(abs(Auv), Nuv)
                    sgn = 1 if Auv >= 0 else -1
                    lo = sgn * q
                    hi = sgn * (q + 1) if r > 0 else lo
                    blocks[f"{u},{v}"] = {"A": Auv, "N": Nuv, "vals": sorted({lo, hi}), "cnt_hi": r}
                    if Auv != 0 or Nuv <= 5:
                        print(f"  block ({u},{v}) N={Nuv:2d}: A={Auv:3d} -> {r} of {hi}, {Nuv-r} of {lo}")
        # Check parity of EVERY z_T!
        # WAIT A SECOND!! Recall for ANY deg<=4 Boolean function f on {0,1}^8:
        #   h(x) = 1 - 2 f(x) = (1/8) * sum_{|T|<=4} z_T chi_T(x)
        #   SO sum_{|T|<=4} z_T chi_T(x) === 8 (mod 16) for ALL x!
        #   EVEN STRONGER: what is z_T (mod 2) for |T| = 4?!
        #   For |T| = 4, z_T = -c_T (the degree-4 Möbius coefficient)!!
        #   Wait: let's check sum_{|T|=4} z_T * chi_T(x) vs exact 4-sets!
        #   AND CHECK THE 3-VARIABLE RESTRICTION TO R = {5,6,7} (x_L = 0) or L = {0..4} (x_R = 1^3)!
        #   Look at b = 3 (the 5-var slice g(x_L) = f(x_L, 1, 1, 1)):
        s_b3 = [Si[(a, 3)] for a in range(6)]
        s_b0 = [Si[(a, 0)] for a in range(6)]
        print(f"  slice b=0 (x_R=000): {s_b0},  slice b=3 (x_R=111): {s_b3}")
        results.append({"profile_idx": idx + 1, "S_ab": rec["S_ab"], "blocks": blocks, "slice_b0": s_b0, "slice_b3": s_b3})
    return {"profiles": results}


def main() -> None:
    U = [1, 8, 16, 9, 1, 10, 14, 5, 0]
    w4 = {x: (1 if x == 0b00001111 else 0) for x in range(256) if x.bit_count() == 4}
    w1_all = {1 << i: 1 for i in range(8)}
    w1_R = {1 << i: 1 for i in range(4, 8)}

    m_full = export_opb(
        OUT_DIR / "u_exact_full.opb",
        fixed={0: 1, **w1_all, **w4, 255: 0},
        layer_sums={k: U[k] for k in (2, 3, 5, 6, 7)},
    )
    m_min = export_opb(
        OUT_DIR / "u_minimal_w1_w4.opb",
        fixed={**w1_all, **w4},
        layer_sums={},
    )
    m_minR = export_opb(
        OUT_DIR / "u_minimal_w1R_w4.opb",
        fixed={**w1_R, **w4},
        layer_sums={},
    )
    print("Exported OPBs:", m_full, m_min, m_minR)
    p1_info = analyze_p1_five_zero_slack_profiles()
    out = {"opbs": {"full": m_full, "min_w1_w4": m_min, "min_w1R_w4": m_minR}, "p1_zero_slack": p1_info}
    (OUT_DIR / "tier10_u_opb_and_p1_zeroslack.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
