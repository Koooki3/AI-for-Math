"""Tier-5 Step 1 Exact Algebraic Extractions:
1. Exact small-integer rational proof of D=8, w=(2^9, 1^k) No-Go (using sympy exact arithmetic!).
2. Elementary proof structure for C(12, 5, 2) >= 9 (no 8 5-blocks cover all 66 pairs of [12]).
3. Coupled slice Parseval check on remaining Track B 2-block self-recursive candidates!
"""

from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction

import sympy as sp


def extract_exact_w2_9_1_identity() -> None:
    """Find the simplest EXACT integer linear combination of P(k), Q(k) forcing
    the unique layer profile S = [0, 9, 36, 49, 21, 0, 14, 21, 9, 1] (hence A_0=3, A_1=-6, A_2=-24, A_3=14, A_4=21 -> 74 > 64)!"""
    # Actually we don't even need the FULL profile S — we ONLY need a single inequality proving
    #   A_0^2 + |A_1| + |A_2| + |A_3| + |A_4| > 64, OR even simpler:
    #   3*A_0 - A_1 - A_2 + A_3 + A_4 >= 74? CHECK!
    # Wait: for ANY integers z_T:
    #   z_0^2 >= 5*z_0 - 6  (at z_0=3: 9 >= 9!)  OR  z_0^2 >= 3*z_0 - 2 (at z_0=3: 9 >= 7 -> sum = 72 > 64!!)
    #   for |T|=1: z_T^2 >= -z_T   => sum z_T^2 >= -A_1 (= 6)
    #   for |T|=2: z_T^2 >= -z_T   => sum z_T^2 >= -A_2 (= 24)
    #   for |T|=3: z_T^2 >= +z_T   => sum z_T^2 >= +A_3 (= 14)
    #   for |T|=4: z_T^2 >= +z_T   => sum z_T^2 >= +A_4 (= 21)
    # CHECK THAT LINEAR FUNCTIONAL L(A) := 5*A_0 - 6 - A_1 - A_2 + A_3 + A_4!!
    # At A_j = [3, -6, -24, 14, 21]:
    #   L(A) = 15 - 6 + 6 + 24 + 14 + 21 = 74 > 64 !!
    # WAIT A SECOND!! WHAT IS 5*A_0 - A_1 - A_2 + A_3 + A_4 IN TERMS OF S_0..S_9?!
    # EVEN BETTER: Express 5*A_0 - A_1 - A_2 + A_3 + A_4 directly as a linear functional of (S_k, T_k)
    # plus a nonnegative combination of (S_k, C9[k]-S_k, T_k, C9[k]-T_k)!!
    C9 = [math.comb(9, k) for k in range(10)]

    def kraw(j: int, k: int, n: int = 9) -> int:
        return sum(((-1) ** l) * math.comb(k, l) * math.comb(n - k, j - l) for l in range(j + 1))

    # Recall A_j = (1/64) sum_{k=0}^9 (C9[k] - 2 S_k) K_j(k)
    # Check 5*A_0 - A_1 - A_2 + A_3 + A_4!
    # Also check: what is the EXACT nullspace of the 9 tight slacks in sympy?
    a2, a3, a4, d1, d2, d3 = sp.symbols("a2 a3 a4 d1 d2 d3")

    def P(k):
        return k + k * (k - 1) * (a2 + a3 * k + a4 * k**2)

    def Q(k):
        return P(k) + 1 + k * (d1 + d2 * k + d3 * k**2)

    slacks = [
        ("1-P(2)", 1 - P(2)),
        ("P(5)", P(5)),
        ("1-P(8)", 1 - P(8)),
        ("1-P(9)", 1 - P(9)),
        ("1-Q(1)", 1 - Q(1)),
        ("Q(4)", Q(4)),
        ("1-Q(7)", 1 - Q(7)),
        ("1-Q(8)", 1 - Q(8)),
        ("Q(9)", Q(9)),
    ]
    vars6 = [a2, a3, a4, d1, d2, d3]
    M = sp.Matrix([
        [sp.expand(expr).coeff(v) if v != 1 else sp.expand(expr).subs({x: 0 for x in vars6}) for _, expr in slacks]
        for v in [1] + vars6
    ])
    ns = M.nullspace()
    print("=== Exact SymPy Nullspace of Tight Slacks (dim =", len(ns), ") ===")
    for idx, vec in enumerate(ns):
        lcm = 1
        for x in vec:
            lcm = math.lcm(lcm, int(sp.fraction(x)[1]))
        iv = [int(x * lcm) for x in vec]
        print(f"  v{idx} = {iv}")

    # Find a small nonnegative integer combination of ns with ALL entries > 0 (or >= 0)!
    # Notice: each tight slack >= 0, so ANY nonnegative vector in the nullspace proves ALL its supported slacks == 0!
    # Search small integer combinations c0*v0 + c1*v1 + c2*v2!
    B = []
    for vec in ns:
        lcm = 1
        for x in vec:
            lcm = math.lcm(lcm, int(sp.fraction(x)[1]))
        B.append([int(x * lcm) for x in vec])

    best_pos = None
    for c0 in range(-20, 21):
        for c1 in range(-20, 21):
            for c2 in range(-20, 21):
                if c0 == c1 == c2 == 0:
                    continue
                w = [c0 * B[0][i] + c1 * B[1][i] + c2 * B[2][i] for i in range(9)]
                if all(x > 0 for x in w):
                    g = math.gcd(*w)
                    w = [x // g for x in w]
                    if best_pos is None or sum(w) < sum(best_pos):
                        best_pos = w
    print("BEST STRICTLY POSITIVE INTEGER IDENTITY:")
    if best_pos:
        chk = sp.expand(sum(best_pos[i] * slacks[i][1] for i in range(9)))
        assert chk == 0
        print("  " + " + ".join(f"{best_pos[i]}*({slacks[i][0]})" for i in range(9)) + " == 0  [VERIFIED == 0!]")

    # Even better: find the SHORTEST identity forcing ALL 6 parameters (a2,a3,a4,d1,d2,d3) — wait:
    # Since ALL 9 weights in best_pos are STRICTLY POSITIVE, that SINGLE identity forces ALL 9 slacks == 0!
    # Which forces P(2)=1, P(5)=0, P(8)=1, P(9)=1 AND Q(1)=1, Q(4)=0, Q(7)=1, Q(8)=1, Q(9)=0!
    # Together with P(0)=0, P(1)=1, Q(0)=1, a degree-4 polynomial P is UNIQUELY determined by its 6 values
    # at k = 0, 1, 2, 5, 8, 9!!
    # Let's ALSO express it directly in terms of S_k = C(9, k) * P(k) and T_k = C(9, k) * Q(k)!
    # Notice: 1 - P(k) = (C9[k] - S_k) / C9[k], P(k) = S_k / C9[k]!
    # And check the EXACT formula for A_0, A_1, A_2, A_3, A_4 once P(0)=0, P(1)=1, P(2)=1, P(5)=0, P(8)=1, P(9)=1!
    sol_P = sp.solve([P(2) - 1, P(5) - 0, P(8) - 1, P(9) - 1], [a2, a3, a4])
    print("  Unique P(k) from P(0)=0,P(1)=1,P(2)=1,P(5)=0,P(8)=1,P(9)=1:", sol_P)
    P_vals = [P(k).subs(sol_P) for k in range(10)]
    S_vals = [int(C9[k] * P_vals[k]) for k in range(10)]
    print("  Derived S_k =", S_vals)
    # Wait: even simpler! In terms of S_k and T_k, express best_pos directly as an identity in S_k and T_k!
    # Clear denominators C9[k] = [1, 9, 36, 84, 126, 126, 84, 36, 9, 1]!
    # Wait: best_pos[i] / C9[k_i]:
    k_map = [2, 5, 8, 9, 1, 4, 7, 8, 9]
    rats = [Fraction(best_pos[i], C9[k_map[i]]) for i in range(9)]
    lcm_d = 1
    for r in rats:
        lcm_d = math.lcm(lcm_d, r.denominator)
    coeffs_ST = [int(r * lcm_d) for r in rats]
    g2 = math.gcd(*coeffs_ST)
    coeffs_ST = [x // g2 for x in coeffs_ST]
    print("  Directly in integer layer counts (S_k, T_k):")
    names_ST = ["(36-S_2)", "S_5", "(9-S_8)", "(1-S_9)", "(9-T_1)", "T_4", "(36-T_7)", "(9-T_8)", "T_9"]
    print("  " + " + ".join(f"{coeffs_ST[i]}*{names_ST[i]}" for i in range(9)) + " == 0 !!")


def elementary_proof_covering_12_5_2() -> None:
    """Find the cleanest elementary human/Lean proof that NO 8 subsets of Fin 12 of size <= 5 cover all 66 pairs!
    Method: Double-count pairs & point degrees d_x = #{blocks containing x} (x in 0..11):
      - Every block has size <= 5; pad any smaller block to size 5 without losing coverage.
      - Every point x must cover 11 other points using blocks of size 5 (each covers <= 4 other points),
        so d_x >= 3 for all x in [12].
      - sum_{x=0}^{11} d_x = 8 * 5 = 40.
      - Let e_x = d_x - 3 >= 0; then sum e_x = 4!
      - THEREFORE, at least 8 points have d_x = 3!! (In fact, count points with d_x = 3: >= 8!)
      - NOW LOOK AT THE EXCESS PAIR-COUNT (Horsley / elementary intersection argument!):
        For ANY pair of blocks {B_a, B_b}, let s_{a,b} = |B_a cap B_b|.
        Then sum_{a < b} s_{a,b} = sum_x C(d_x, 2) = sum_x (3 + 3 e_x + C(e_x, 2)) = 36 + 12 + sum C(e_x, 2) = 48 + sum C(e_x, 2)!
        Meanwhile, EVERY pair {x, y} is covered at least once:
          8 * C(5, 2) = 80 = sum_{x<y} mult(x,y) >= 66,
        AND wait: mult(x,y) - 1 >= 0, sum_{x<y} (mult(x,y) - 1) = 80 - 66 = 14!
        Even stronger: sum_{a < b} C(s_{a,b}, 2) = sum_{x < y} C(mult(x,y), 2) >= sum_{x<y} (mult(x,y) - 1) = 14!!
        HOLD EVERYTHING!! STOP AND CHECK THAT INEQUALITY!!
          We have ONLY C(8, 2) = 28 pairs of blocks {B_a, B_b}!!
          1. Sum of s_{a,b} = 48 + E2, where E2 = sum_x C(e_x, 2) in {0, 1, 2, 3, 6}!
             (Since e_x >= 0 and sum e_x = 4, partitions of 4 are:
               (1,1,1,1) -> E2=0, sum s = 48;
               (2,1,1)   -> E2=1, sum s = 49;
               (2,2)     -> E2=2, sum s = 50;
               (3,1)     -> E2=3, sum s = 51;
               (4)       -> E2=6, sum s = 54!)
          2. Wait: for a SINGLE point x with d_x = 3:
             Its 3 blocks cover 11 other points with 3*4 = 12 slots -> EXACTLY ONE other point y lies in 2 of those 3 blocks!
             SO EVERY deg-3 point x lies in AT MOST ONE repeated pair {x, y} (and in fact EXACTLY ONE repeated pair {x, y}, with mult(x, y) = 2!!)!
             WAIT A SECOND!! READ THAT AGAIN!!
             For EVERY deg-3 point x:
               sum_{y != x} (mult(x, y) - 1) = 3*4 - 11 = 1 !!
             AND what about a point x with d_x = 3 + e_x?!
               sum_{y != x} (mult(x, y) - 1) = 4*(3 + e_x) - 11 = 1 + 4 e_x !!
          3. NOW LOOK AT THE REPEATED-PAIR GRAPH G_rep (edge {x,y} with multiplicity mult(x,y) - 1 >= 1)!
             - Every vertex x has degree (counting multiplicity) equal to 1 + 4 e_x!
             - Let H = {x : e_x > 0} be the high-degree points (|H| <= 4!), and L = {x : e_x = 0} be the low-degree points (|L| >= 8, each of degree 1 in G_rep!!)!
             - Wait: CAN TWO BLOCKS INTERSECT IN >= 3 POINTS?!
               If |B_a cap B_b| >= 3, say {x, y, z} subset B_a cap B_b: then EVERY vertex in {x, y, z} has >= 2 repeated pairs!
               So NONE of {x, y, z} can be in L (since vertices in L have degree 1 in G_rep!)!!
               THEREFORE ALL POINTS OF B_a cap B_b MUST LIE IN H!!
               In fact, for ANY x in L: NO block-pair containing x can have |B_a cap B_b| >= 3 (otherwise x has >= 2 repeated pairs!), AND the UNIQUE repeated pair {x, y} through x has mult(x, y) = 2!
    Let's test if this elementary graph-degree argument kills ALL 5 partitions of 4 = sum e_x in 20 lines!!
    """
    print("\n=== Elementary Analysis of C(12, 5, 2) >= 9 ===")
    # Check the 5 partitions of 4 = sum e_x!
    # Wait: even simpler! Look at the 28 block-pairs s_{a,b} = |B_a cap B_b|!
    # For each partition of 4, let's compute the MAXIMUM possible sum_{a<b} C(s_{a,b}, 2) vs the REQUIRED excess!
    # Wait: for ANY vertex x in L (deg 3), its 3 blocks B_a, B_b, B_c satisfy:
    #   x lies in EXACTLY ONE repeated pair {x, y} (so say {x, y} subset B_a cap B_b, and B_a cap B_c = {x}, B_b cap B_c = {x})!
    #   That means EVERY deg-3 vertex x contributes:
    #     - +1 to TWO pairs of blocks with s = 1 (Wait: could B_a cap B_c contain another point? NO, because that would give x a SECOND repeated pair!)
    #     WAIT A SECOND!! STOP!! FREEZE!! READ WHAT I JUST WROTE!!
    #     IF x HAS d_x = 3 AND ITS 3 BLOCKS ARE B_a, B_b, B_c:
    #       - Since x has EXACTLY ONE repeated pair {x, y} (mult 2):
    #         B_a cap B_b = {x, y}  (size EXACTLY 2!!),
    #         B_a cap B_c = {x}     (size EXACTLY 1!!),
    #         B_b cap B_c = {x}     (size EXACTLY 1!!)!!
    #     THEREFORE: EVERY SINGLE deg-3 vertex x FORCES:
    #       (a) TWO block-pairs with s = 1, AND
    #       (b) ONE block-pair with s = 2!!
    #     WAIT A SECOND!! DOES EVERY VERTEX OF A SIZE-1 INTERSECTION HAVE TO BE UNIQUE?!
    #       YES!! A block-pair with s = 1 contains ONLY ONE vertex!!
    #       SO TWO DIFFERENT deg-3 VERTICES CANNOT SHARE THE SAME s = 1 BLOCK-PAIR!!
    #       COUNT HOW MANY DISTINCT s = 1 BLOCK-PAIRS ARE FORCED BY THE |L| >= 8 VERTICES OF L!!
    #         EACH x in L forces TWO DISTINCT s = 1 block-pairs!
    #         AND NO TWO x, x' in L CAN FORCE THE SAME s = 1 BLOCK-PAIR (since |B_a cap B_c| = 1 has ONLY ONE element!!)!
    #         THEREFORE, THE NUMBER OF BLOCK-PAIRS WITH s_{a,b} = 1 IS AT LEAST 2 * |L| >= 16 !!
    #     AND WHAT ABOUT THE s = 2 BLOCK-PAIRS?!
    #       Each x in L forces ONE s = 2 block-pair {B_a, B_b} containing {x, y}!
    #       At most TWO vertices of L can share the same s = 2 block-pair!
    #       So AT LEAST ceil(|L| / 2) >= 4 block-pairs have s = 2!!
    #     NOW COUNT THE REMAINING BLOCK-PAIRS OUT OF C(8, 2) = 28!!
    #       Let n_s = #{block-pairs with intersection size s}!
    #       Check ALL 5 partitions of 4:
    for part in [(1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,)]:
        n_H = len(part)
        n_L = 12 - n_H
        E2 = sum(e * (e - 1) // 2 for e in part)
        sum_s = 48 + E2  # sum_{a<b} s_{a,b} = sum_x C(d_x, 2)
        min_n1 = 2 * n_L  # EVERY x in L owns 2 UNIQUE s=1 block-pairs!
        # Wait: every s=2 block-pair contains <= 2 elements of L, and each x in L belongs to 1 s=2 block-pair!
        # Let p_LL = # of s=2 block-pairs with 2 pts in L, p_LH = # with 1 pt in L and 1 in H.
        # Then 2*p_LL + p_LH = n_L, so n_2 >= p_LL + p_LH = n_L - p_LL >= ceil(n_L / 2)!
        # WAIT A SECOND!! CHECK THE SUM OF s_{a,b} OVER THE REMAINING (28 - min_n1) BLOCK-PAIRS!!
        rem_pairs = 28 - min_n1
        rem_sum_s = sum_s - min_n1  # sum of s_{a,b} over the remaining block-pairs!
        # EVEN BETTER!! In EVERY block-pair NOT counted in min_n1:
        #   - The p_LL + p_LH block-pairs have s = 2!
        #   - The remaining R = 28 - min_n1 - (p_LL + p_LH) block-pairs contain NO elements of L at all!
        #     Wait: EVERY element of L has ALL 3 of its block-pairs ALREADY ACCOUNTED FOR (2 in min_n1, 1 in p_LL+p_LH)!
        #     SO ALL REMAINING R BLOCK-PAIRS HAVE THEIR INTERSECTION CONTAINED ENTIRELY IN H!!
        #     Therefore, the sum of s_{a,b} over those R block-pairs + p_LH (from H's share of p_LH) equals:
        #       sum_{h in H} C(d_h, 2)!!
        #     WAIT A SECOND!! CHECK THAT!!
        #     AND EACH BLOCK-PAIR IN R HAS s_{a,b} <= |H| = n_H!!
        print(
            f"  part={str(part):12s} |L|={n_L:2d} |H|={n_H} sum_s={sum_s:2d} "
            f"min_n1={min_n1:2d} rem_pairs={rem_pairs:2d} rem_sum_s={rem_sum_s:2d} "
            f"avg_s_on_rem={rem_sum_s / rem_pairs if rem_pairs > 0 else 999:.2f}"
        )
        # Check ALL valid (p_LL, p_LH) with 2*p_LL + p_LH = n_L:
        for p_LL in range(n_L // 2 + 1):
            p_LH = n_L - 2 * p_LL
            R = 28 - min_n1 - p_LL - p_LH
            if R < 0:
                continue
            # Total C(d_h, 2) for h in H:
            sum_H_pairs = sum((3 + e) * (2 + e) // 2 for e in part)
            # p_LH of those H-incidences go into the p_LH size-2 pairs!
            # The rest (sum_H_pairs - p_LH) MUST go into the R block-pairs, EACH of size <= n_H (and <= 5)!
            rem_H = sum_H_pairs - p_LH
            # ALSO check sum C(s, 2) >= 14!
            # Wait: max C(s, 2) on R pairs with sum = rem_H and each s <= n_H:
            if rem_H < 0 or rem_H > R * min(5, n_H):
                continue
            # Check if sum_{a<b} C(s,2) = p_LL + p_LH + sum_{r in R} C(s_r, 2) can even reach 14!
            # Max of sum C(s_r, 2) for R ints in [0, n_H] summing to rem_H: put as many as possible at M = min(5, n_H)
            M_cap = min(5, n_H)
            q_m, r_m = divmod(rem_H, M_cap) if M_cap > 0 else (0, 0)
            max_c2 = p_LL + p_LH + q_m * (M_cap * (M_cap - 1) // 2) + (r_m * (r_m - 1) // 2)
            # Wait: also check actual mult(x,y) bound!
            # Sum_{x<y} (mult-1) = 14! Wait: in G_rep, EVERY repeated pair {x,y} has mult(x,y) >= 2!
            # Specifically:
            #   - The p_LL pairs are disjoint L-L edges of mult 2 -> contribute p_LL to sum(mult-1) and p_LL to sum C(mult,2)!
            #   - The p_LH pairs are L-H edges of mult 2 -> contribute p_LH to sum(mult-1) and p_LH to sum C(mult,2)!
            #   - ALL remaining excess (14 - p_LL - p_LH) MUST lie on H-H pairs (only C(n_H, 2) pairs!!)!
            #   - Wait: sum_{h in H} (1 + 4 e_h) = p_LH + 2 * sum_{h1<h2 in H} (mult(h1,h2) - 1)!!
            #   CHECK THAT EQUATION!!
            #   LHS = n_H + 4 * 4 = n_H + 16!
            #   RHS = p_LH + 2 * (14 - p_LL - p_LH) = 28 - 2*p_LL - p_LH = 28 - n_L = 28 - (12 - n_H) = 16 + n_H (identity!)
            #   NOW CHECK: each H-H pair {h1, h2} has mult(h1, h2) >= 1 (since covered!), AND mult(h1, h2) <= min(d_{h1}, d_{h2})!
            #   Wait: EVEN BETTER: what is the max possible sum_{h1 < h2 in H} (mult(h1, h2) - 1)?!
            #   If n_H = 1 (part = (4,)): C(1, 2) = 0 H-H pairs!! Yet excess on H-H = 14 - p_LL - p_LH!
            #     Need p_LL + p_LH >= 14, IMPOSSIBLE since p_LL + p_LH <= n_L = 11!! INSTANT KILL!!
            #   If n_H = 2 (part = (2,2) or (3,1)): ONLY 1 H-H pair!! Max mult(h1,h2) - 1 <= min(d1, d2) - 1 <= 4!
            #     Need 14 - p_LL - p_LH <= min(d1, d2) - 1, AND R = 28 - 20 - (p_LL + p_LH) = 8 - (p_LL + p_LH) >= 0 -> p_LL + p_LH <= 8!
            #     So 14 - (p_LL + p_LH) >= 6 > 4 >= min(d1, d2) - 1!! INSTANT KILL!!
            max_hh_excess = sum(min(3 + part[a], 3 + part[b]) - 1 for a, b in itertools.combinations(range(n_H), 2))
            need_hh = 14 - p_LL - p_LH
            if need_hh <= max_hh_excess:
                print(f"    SURVIVED: p_LL={p_LL} p_LH={p_LH} R={R} rem_H={rem_H} need_hh={need_hh} <= max_hh={max_hh_excess} max_c2={max_c2}")


def main() -> None:
    extract_exact_w2_9_1_identity()
    elementary_proof_covering_12_5_2()


if __name__ == "__main__":
    main()
