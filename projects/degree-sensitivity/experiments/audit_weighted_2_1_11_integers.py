"""Exact Integer Profile Enumeration + Coupled LP + Exact Verification for `w = (2, 1^11), D = 5`!

From the coupled degree-3 derivative Terwilliger LP (`weighted_2_1_11_coupled_lp.json`):
  S0[0] = 0, S0[1] = 11, S0[2] = 55 (since LB = 54.309 > 54!), S0[11] = 1,
  S1[0] = 1, S1[1] = 11, S1[11] = 0!
  deg(F_0) <= 5, deg(F_1 - F_0) <= 3!

This script:
  1. Enumerates ALL exact integer layer-sum pairs (S0[0..11], S1[0..11]) satisfying those exact
     boundary values + integrality of Mobius sums A_j(F_0) in Z, B_j(F_1) in Z, B_4=A_4, B_5=A_5!
  2. Filters EVERY surviving integer pair (S0, S1) through the coupled (F_0, F_1) 11-var Terwilliger LP!
  3. Checks if ANY integer pair survives! (If ZERO survive -> COMPLETE NO-GO THEOREM for ALL
     non-trivial weighted compositions of degree 5!!)
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from probe_weighted_2_1_11_coupled_terw import build_and_solve_w2_1_11  # noqa: E402

OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph" / "weighted_2_1_11_integer_audit.json"


def enumerate_w2_1_11_profiles() -> list[tuple[list[int], list[int]]]:
    n = 11
    C11 = [math.comb(11, k) for k in range(12)]
    # F0: A0=0, A1=11, A2=55 - 10*11 = -55.
    # sum_{j=0}^5 A_j = S0[11] = 1 => A5 = 1 - (A0+A1+A2+A3+A4) = 45 - A3 - A4.
    # Delta = F1 - F0: D0=1, D1 = 11 - 11 - 11*1 = -11 (check: S1[0]-S0[0]=1 => D0=1;
    #   S1[1]-S0[1]=0 = C(11,1)*D0 + C(10,0)*D1 = 11 + D1 => D1 = -11!).
    # Also D4 = D5 = 0 (since deg(Delta) <= 3)!
    # And S1[11] - S0[11] = 0 - 1 = -1 = D0 + D1 + D2 + D3 = 1 - 11 + D2 + D3 => D3 = 9 - D2!
    # Check Delta(k) = C(11,k)*1 + C(10,k-1)*(-11) + C(9,k-2)*D2 + C(8,k-3)*(9 - D2)!
    # Notice Delta(2) = S1[2] - 55 = 55 - 110 + D2 = D2 - 55 => D2 = S1[2] in [0, 55]!!
    # ONLY 56 values of D2, and for each S0[3] in [0, 165], S0[4] in [0, 330]!
    A0, A1, A2 = 0, 11, -55
    valid_S0 = []
    for s0_3 in range(C11[3] + 1):
        A3 = s0_3 - (math.comb(10, 2) * A1 + math.comb(9, 1) * A2)
        for s0_4 in range(C11[4] + 1):
            A4 = s0_4 - (math.comb(10, 3) * A1 + math.comb(9, 2) * A2 + math.comb(8, 1) * A3)
            A5 = 1 - (A0 + A1 + A2 + A3 + A4)
            A = [A0, A1, A2, A3, A4, A5]
            S0 = [
                sum(math.comb(11 - j, k - j) * A[j] for j in range(min(6, k + 1)))
                for k in range(12)
            ]
            if all(0 <= S0[k] <= C11[k] for k in range(12)):
                valid_S0.append(S0)

    print(f"Valid integer S0 profiles (S0[2]=55, S0[11]=1): {len(valid_S0)}", flush=True)
    pairs = []
    for D2 in range(C11[2] + 1):
        D3 = 9 - D2
        D = [1, -11, D2, D3]
        dS = [
            sum(math.comb(11 - j, k - j) * D[j] for j in range(min(4, k + 1)))
            for k in range(12)
        ]
        # Necessary condition: -C11[k] <= dS[k] <= C11[k]
        if not all(-C11[k] <= dS[k] <= C11[k] for k in range(12)):
            continue
        for S0 in valid_S0:
            S1 = [S0[k] + dS[k] for k in range(12)]
            if all(0 <= S1[k] <= C11[k] for k in range(12)):
                # Verify exact degree <= 3 of p1 - p0
                q = [Fraction(S1[k] - S0[k], C11[k]) for k in range(12)]
                for k in range(8):
                    d4 = sum(((-1) ** (4 - r)) * math.comb(4, r) * q[k + r] for r in range(5))
                    assert d4 == 0
                pairs.append((S0, S1))
    return pairs


def main() -> int:
    t0 = time.perf_counter()
    pairs = enumerate_w2_1_11_profiles()
    print(f"Total exact integer (S0, S1) pairs for w=(2,1^11), D=5: {len(pairs)}", flush=True)
    for idx, (S0, S1) in enumerate(pairs[:15]):
        print(f"  [{idx}] S0={S0} | S1={S1}", flush=True)

    # Filter through coupled 11-var Terwilliger LP!
    surv = []
    for idx, (S0, S1) in enumerate(pairs):
        def make_fix(s0=S0, s1=S1):
            def extra(eval_p, eval_h):
                rows = []
                for k in (2, 3, 4, 5):
                    rows.append((eval_p("0", k), s0[k] / math.comb(11, k)))
                for k in (1, 2, 3):
                    rows.append((eval_p("1", k), s1[k] / math.comb(11, k)))
                return rows
            return extra
        res = build_and_solve_w2_1_11(j_slices=list(range(1, 11)), extra_eqs=make_fix())
        if res["feasible"]:
            surv.append({"S0": S0, "S1": S1})
            print(f"  [SURVIVES COUPLED LP] S0={S0} | S1={S1}", flush=True)

    print(f"\nSUMMARY w=(2,1^11) D=5: {len(pairs)} integer pairs -> {len(surv)} coupled-LP feasible (in {time.perf_counter()-t0:.2f}s)", flush=True)
    OUT_JSON.write_text(
        json.dumps(
            {
                "integer_pairs_count": len(pairs),
                "coupled_lp_survivors_count": len(surv),
                "integer_pairs": [{"S0": s0, "S1": s1} for s0, s1 in pairs],
                "survivors": surv,
                "elapsed_sec": round(time.perf_counter() - t0, 3),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
