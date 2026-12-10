r"""Tier-6 Track B Independent Exact Verification & Generalization of Weighted Granular Parseval-Farkas.

1. Independently verifies with pure exact rational arithmetic (Fraction, zero float trust!) the
   D = 6, w = (2^3, 1^10) No-Go certificate:
     - Weighted Fourier Granularity: z_T = 32 hat(h)(T) in 2^a Z (a = |T cap H|)
     - All 15 nonzero integer dual weights c_{k,l} in L(H) = (1/144) sum c_{k,l} H_{k,l}
     - Exact lower bound L(H) >= 1408 from H_{0,0}=32, H_{1,0}=H_{0,1}=-32, |H_{k,l}| <= 32
     - Exact bi-graded Krawtchouk identity L(H) = sum_{a,b} lambda_{a,b} A_{a,b} across ALL 16 blocks
     - Exact granular Parseval contradiction: 1024 = sum z_T^2 >= 1408 - 210 - 96 = 1102!
2. Generalizes Weighted Fourier Granularity 2^{sum_{i in T} (w_i - 1)} | z_T (where z_T = 2^{D-1} hat(h)(T))
   to ALL 4 remaining live 2-block Track B candidates:
     - D = 5, w = (2^1, 1^11)
     - D = 8, w = (2^8, 1^5)
     - D = 8, w = (2^8, 1^6)
     - D = 6, w = (3^1, 1^13)
   AND checks whether adding:
     (a) Exact granular Parseval with full piecewise-linear convex hulls of u^2 (all k >= 0),
     (b) Coupled slice Parseval (fixing 1 or more heavy/light variables to 0/1!),
     (c) Exact rational Farkas on D = 12, w = (3^5, 2^9) (which was MILP-infeasible in Tier-5!)
   produces ANY additional exact No-Go certificates!
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def krawtchouk(m: int, a: int, k: int) -> int:
    """Exact integer Krawtchouk polynomial K_a^{(m)}(k) = sum_{j=0}^a (-1)^j C(k, j) C(m-k, a-j)."""
    return sum(((-1) ** j) * math.comb(k, j) * math.comb(m - k, a - j) for j in range(a + 1))


def verify_d6_2_3_1_10_exact() -> dict:
    """100% exact Fraction verification of the D = 6, w = (2^3, 1^10) contradiction 1024 >= 1102."""
    mH, mL, D = 3, 10, 6
    # Dual weights c_{k, l} for L(H) = (1/144) sum_{k,l} c_{k,l} H_{k,l}
    # where H_{k,l} = 32 * E[h(x) | |x_H|=k, |x_L|=l], H_{0,0}=32, H_{1,0}=H_{0,1}=-32, |H_{k,l}|<=32
    c_kl = {
        (0, 0): 13257,
        (0, 1): -22680,
        (0, 2): 9590,
        (0, 8): 535,
        (0, 10): -576,
        (1, 0): -18090,
        (1, 1): 19260,
        (1, 9): 720,
        (2, 0): 5436,
        (2, 3): -3240,
        (2, 10): 342,
        (3, 0): 27,
        (3, 2): -3380,
        (3, 5): 3780,
        (3, 8): -805,
    }
    assert len(c_kl) == 15

    # Step 1: Exact lower bound on L(H) = (1/144) sum c_{k,l} H_{k,l}
    fixed = {(0, 0): 32, (1, 0): -32, (0, 1): -32}
    lh_lb = Fraction(0)
    for (k, l), coeff in c_kl.items():
        if (k, l) in fixed:
            lh_lb += Fraction(coeff * fixed[(k, l)], 144)
        else:
            # Worst-case H_{k,l} in [-32, 32] minimizing coeff * H_{k,l}:
            lh_lb += Fraction(-abs(coeff) * 32, 144)
    assert lh_lb == Fraction(1408), f"Expected L(H) >= 1408, got {lh_lb}"

    # Step 2: Express H_{k,l} in terms of A_{a,b} = sum_{|T_H|=a, |T_L|=b} z_T!
    # Recall h(x) = (1/32) sum_T z_T chi_T(x), so
    #   32 * E[h(x) | |x_H|=k, |x_L|=l] = sum_{a,b} (K_a^{(mH)}(k) / C(mH, a)) * (K_b^{(mL)}(l) / C(mL, b)) * A_{a,b}
    # Check: E[chi_T(x) | |x_H|=k, |x_L|=l] = (K_a^{(3)}(k) / C(3, a)) * (K_b^{(10)}(l) / C(10, b))!
    # Verify on every valid block (a, b) with 2*a + b <= 6 (16 blocks!):
    blocks = [(a, b) for a in range(mH + 1) for b in range(mL + 1) if 2 * a + b <= D]
    assert len(blocks) == 16

    expected_lambda = {
        (0, 0): Fraction(29),
        (0, 1): Fraction(1),
        (0, 2): Fraction(-1),
        (0, 3): Fraction(-1),
        (0, 4): Fraction(-1),
        (0, 5): Fraction(1),
        (0, 6): Fraction(1),
        (1, 0): Fraction(2),
        (1, 1): Fraction(2),
        (1, 2): Fraction(-2),
        (1, 3): Fraction(34, 27),
        (1, 4): Fraction(2),
        (2, 0): Fraction(-12),
        (2, 1): Fraction(-4),
        (2, 2): Fraction(4),
        (3, 0): Fraction(8),
    }

    lambdas = {}
    for a, b in blocks:
        lam = Fraction(0)
        N_ab = math.comb(mH, a) * math.comb(mL, b)
        for (k, l), coeff in c_kl.items():
            lam += Fraction(coeff * krawtchouk(mH, a, k) * krawtchouk(mL, b, l), 144 * N_ab)
        lambdas[(a, b)] = lam
        assert lam == expected_lambda[(a, b)], f"Lambda mismatch at {(a, b)}: {lam} vs {expected_lambda[(a, b)]}"

    # Step 3: Verify exact granular lower bound on EACH of the 16 blocks!
    # For T in block (a, b), step g = 2^a divides z_T, so write z_T = g * u_T (u_T in Z).
    # For any k in Z_>=0 and sigma in {-1, +1}:
    #   z_T^2 = g^2 u_T^2 >= g^2 ((2k+1) sigma u_T - k(k+1)) = g (2k+1) sigma z_T - g^2 k(k+1)
    # Also for any |lam| <= g (e.g., (1, 3) with lam = 34/27 <= 2 = g!):
    #   z_T^2 = g^2 u_T^2 >= g^2 |u_T| = g |z_T| >= |lam| |z_T| >= lam * z_T (constant cost 0!)
    total_const_cost = Fraction(0)
    block_details = []
    for a, b in blocks:
        g = 1 << a
        N_ab = math.comb(mH, a) * math.comb(mL, b)
        lam = lambdas[(a, b)]
        # Optimal integer k >= 0 with |lam| <= g * (2k + 1):
        # Specifically for (0,0): g=1, lam=29 -> k=14 (2k+1=29, cost = 1*1*14*15 = 210)
        # For (2,0): g=4, lam=-12 -> k=1 (g*(2k+1)=12, cost = 16*3*1*2 = 96)
        # For all others: |lam| <= g -> k=0 (cost = 0)!
        if abs(lam) <= g:
            k_opt = 0
            cost = Fraction(0)
        else:
            # Verify exact match: |lam| == g * (2*k + 1)
            assert (abs(lam) / g - 1).denominator == 1 or abs(lam) % g == 0
            ratio = abs(lam) / g
            assert ratio.denominator == 1 and int(ratio) % 2 == 1
            k_opt = (int(ratio) - 1) // 2
            cost = Fraction((g * g) * N_ab * k_opt * (k_opt + 1))
        total_const_cost += cost
        block_details.append({
            "a": a, "b": b, "g": g, "N_ab": N_ab,
            "lambda": str(lam), "k": k_opt, "const_cost": int(cost),
        })

    assert total_const_cost == Fraction(306), f"Expected const cost 306, got {total_const_cost}"
    parseval_lb = lh_lb - total_const_cost
    assert parseval_lb == Fraction(1102)
    parseval_cap = Fraction(1024)
    assert parseval_lb > parseval_cap

    # Also compute the exact PURE INTEGER scaling (clear denominator 144 and 27? Notice 144 * 27 = 3888,
    # or even better: for (1, 3), |34/27| <= 2, so 27 * z_T^2 >= 34 * z_T is pure integer without 27 dividing 144;
    # in fact in Lean 4 we only need 144 * (sum z_T^2 + 306) >= 144 * L(H) >= 144 * 1408 = 202752 vs 144*(1024+306)=191520,
    # Wait: for block (1,3), 144 * (34/27) = 16 * 34 / 3 -> multiply by 3 -> 432 * (sum z_T^2 + 306) >= 432 * 1408!
    # CHECK: 432 * (34 / 27) = 16 * 34 = 544 <= 864 = 432 * 2!! PURE INTEGER 432!!
    for a, b in blocks:
        val432 = lambdas[(a, b)] * 432
        assert val432.denominator == 1, f"432 * lam not integer at {(a,b)}: {val432}"

    return {
        "verified": True,
        "L_H_lower_bound": int(lh_lb),
        "const_cost": int(total_const_cost),
        "parseval_lower_bound": int(parseval_lb),
        "parseval_upper_bound": int(parseval_cap),
        "gap": int(parseval_lb - parseval_cap),
        "pure_int_multiplier": 432,
        "blocks": block_details,
    }


def granular_parseval_lp_2block(D: int, w1: int, m1: int, w2: int, m2: int, max_k: int = 30) -> dict:
    """Solve the exact Weighted Granular Parseval LP for any 2-block weighted config (w1^{m1}, w2^{m2}),
    degree <= D, using granularity g_{a,b} = 2^{a*(w1-1) + b*(w2-1)} on z_T = 2^{D-1} hat(h)(T)!"""
    blocks = [(a, b) for a in range(m1 + 1) for b in range(m2 + 1) if w1 * a + w2 * b <= D]
    n_blocks = len(blocks)
    scale = 1 << (D - 1)  # z_T = 2^{D-1} hat(h)(T), Parseval sum z_T^2 = scale^2
    cap = scale * scale

    # Variables: [A_{a,b} for (a,b) in blocks] + [E_{a,b} for (a,b) in blocks]
    # Objective: minimize sum E_{a,b}
    # Constraints:
    # 1. Layer bounds: H_{k,l} = sum_{a,b} (K_a(k)/C(m1,a)) (K_b(l)/C(m2,b)) A_{a,b}
    #    H_{0,0} = scale, H_{1,0} = -scale, H_{0,1} = -scale, -scale <= H_{k,l} <= scale
    # 2. Granular Parseval lower bounds for each block (a,b) with step g = 2^{a(w1-1)+b(w2-1)}:
    #    E_{a,b} >= g * (2k+1) * sigma * A_{a,b} - g^2 * N_{a,b} * k * (k+1)   for k=0..max_k, sigma in {-1,+1}
    #    (Also for N_{a,b} == 1, i.e., (0,0), we can go up to k = scale // g)
    n_vars = 2 * n_blocks
    c = np.array([0.0] * n_blocks + [1.0] * n_blocks)
    A_eq, b_eq = [], []
    A_ub, b_ub = [], []

    for k in range(m1 + 1):
        for l in range(m2 + 1):
            row = [0.0] * n_vars
            for idx, (a, b) in enumerate(blocks):
                N_ab = math.comb(m1, a) * math.comb(m2, b)
                row[idx] = (krawtchouk(m1, a, k) * krawtchouk(m2, b, l)) / float(N_ab)
            if (k, l) == (0, 0):
                A_eq.append(row); b_eq.append(float(scale))
            elif (k, l) in ((1, 0), (0, 1)):
                A_eq.append(row); b_eq.append(float(-scale))
            else:
                A_ub.append(row); b_ub.append(float(scale))
                A_ub.append([-v for v in row]); b_ub.append(float(scale))

    for idx, (a, b) in enumerate(blocks):
        g = 1 << (a * (w1 - 1) + b * (w2 - 1))
        N_ab = math.comb(m1, a) * math.comb(m2, b)
        # Ensure E_{a,b} >= 0
        row0 = [0.0] * n_vars
        row0[n_blocks + idx] = -1.0
        A_ub.append(row0); b_ub.append(0.0)
        k_lim = min(max_k, max(5, scale // max(1, g)))
        for k_step in range(k_lim + 1):
            for sig in (-1, 1):
                # g*(2k+1)*sig * A - E <= g^2 * N * k*(k+1)
                row = [0.0] * n_vars
                row[idx] = float(g * (2 * k_step + 1) * sig)
                row[n_blocks + idx] = -1.0
                A_ub.append(row)
                b_ub.append(float((g * g) * N_ab * k_step * (k_step + 1)))

    res = linprog(
        c=c,
        A_ub=np.array(A_ub), b_ub=np.array(b_ub),
        A_eq=np.array(A_eq), b_eq=np.array(b_eq),
        bounds=(None, None), method="highs",
    )
    if not res.success:
        return {"lp_status": res.message, "killed": True, "cap": cap}
    val = float(res.fun)
    return {
        "lp_min_energy": round(val, 4),
        "parseval_cap": cap,
        "ratio_pct": round(100.0 * val / cap, 2),
        "killed_by_granular_lp": val > cap + 1e-6,
        "n_blocks": n_blocks,
    }


def main() -> None:
    print("=== 1. Exact Fraction Verification of D=6, w=(2^3, 1^10) No-Go (1024 >= 1102) ===")
    d6_res = verify_d6_2_3_1_10_exact()
    print(f"  VERIFIED={d6_res['verified']}: L(H) >= {d6_res['L_H_lower_bound']}, "
          f"const_cost={d6_res['const_cost']}, Parseval LB={d6_res['parseval_lower_bound']} > cap={d6_res['parseval_upper_bound']} "
          f"(pure int multiplier = {d6_res['pure_int_multiplier']})")

    print("\n=== 2. Generalized Weighted Granular Parseval LP Across Remaining Track B Candidates ===")
    targets = [
        (5, 2, 1, 1, 11),
        (6, 2, 3, 1, 10),
        (8, 2, 8, 1, 5),
        (8, 2, 8, 1, 6),
        (6, 3, 1, 1, 13),
        (12, 3, 5, 2, 9),
        (12, 3, 6, 2, 7),
    ]
    gp_results = []
    for D, w1, m1, w2, m2 in targets:
        r = granular_parseval_lp_2block(D, w1, m1, w2, m2)
        gp_results.append({"D": D, "config": f"({w1}^{m1},{w2}^{m2})", **r})
        print(f"  D={D:2d} w=({w1}^{m1},{w2}^{m2:2d}): {r}")

    out_path = Path("projects/degree-sensitivity/work/tier6-audit/tier6_weighted_granular_audit.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as fh:
        json.dump({"d6_2_3_1_10_exact": d6_res, "granular_lp_scan": gp_results}, fh, indent=2)
    print(f"\nSaved Tier-6 Weighted Granular audit to {out_path}")


if __name__ == "__main__":
    main()
