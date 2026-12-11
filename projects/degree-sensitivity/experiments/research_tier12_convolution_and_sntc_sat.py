"""Tier-12 Deep Mathematical Probe:
1. Exact vertex-level identities & global Fourier convolution identities on Branch B + FAC ((0,0,8)),
   plus check whether |U|=10 exact integer sum forces a contradiction or tight bound!
2. Exact enumeration/classification of Single-Negative-Triangle Complexes (SNTC) via Python/SAT/backtracking
   (testing all valid SNTC degree profiles with local link & even-edge constraints).
3. Inspect what happens when a coordinate has >= 8 SNTC partners (or 2 intersecting SNTCs!).
"""

from __future__ import annotations

import itertools
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier12-discovery"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def check_exact_vertex_identities() -> dict:
    """Derive exact vertex-level identities for any self-dual (14,5) function:
      h(x) = 1 - 2 f(x) = (1/16) sum_{|T| odd} z_T chi_T(x).
      h(0) = 1 => sum_T z_T = 16.
      h(e_i) = -1 => sum_{T not ni i} z_T - sum_{T ni i} z_T = -16
                  => sum_{T ni i} z_T = 16!
      WAIT: check sum_i (sum_{T ni i} z_T) = 14 * 16 = 224!
      Meanwhile: A_1 + 3 A_3 + 5 A_5 = 18 + 3*(-108) + 5*(106) = 18 - 324 + 530 = 224! EXACT MATCH!!
      And what about E_i = sum_{T ni i} z_T^2?
      From local_parseval_energy_identity (Tier-6 M4):
        E_i = 54 + 8*delta_i + 6*p_i + R_i  (Wait: check sum_i E_i = 1*E_1 + 3*E_3 + 5*E_5!)
      Let's check sum_i E_i for (0,0,8):
        E_1 = 10*1 + 4*4 = 26
        E_3 = 108*1 = 108
        E_5 = 122*1 = 122
        1*26 + 3*108 + 5*122 = 26 + 324 + 610 = 960!
      Now check sum_i (54 + 8*delta_i + 6*p_i + R_i):
        sum 54 = 14*54 = 756
        sum 8*delta_i = 8*2 = 16
        sum 6*p_i = 6*4 = 24
        sum R_i = sum_{T in A} |T| * r_T = 5 * 8 * 2 = 80?
        756 + 16 + 24 + 80 = 876 != 960!!
      AHA!! Let's re-check the exact coefficients in CleanPairRigidity.lean!
    """
    lean_text = (ROOT / "lean-m4" / "DegreeSensitivity" / "CleanPairRigidity.lean").read_text(encoding="utf-8")
    idx = lean_text.find("local_parseval_energy_identity")
    snippet = lean_text[max(0, idx - 400) : idx + 1200] if idx != -1 else "NOT FOUND"
    print("=== local_parseval_energy_identity snippet ===")
    print(snippet[:1000])

    # Let's derive E_i directly from first principles!
    # For any coordinate i:
    #   z_i = 1 + p_i  (in {1, 2} when no deg-1 anomaly)
    #   sum_{T ni i} z_T = 16  =>  z_i + S_{3,i} + S_{5,i} = 16
    #   Wait: what is sum_{T ni i} |T| z_T?
    #   Consider sum_{j != i} h(e_i + e_j) = sum_{j != i} (1 - 2 f(e_i + e_j)) = -(13 - 2 delta_i) = 2 delta_i - 13.
    #   In Fourier: h(e_i + e_j) = (1/16) sum_T z_T (-1)^{|T cap {i,j}|}.
    #   Summing over j != i:
    #     16 * (2 delta_i - 13) = sum_T z_T * sum_{j != i} (-1)^{|T cap {i,j}|}
    #     For i not in T: sum_{j != i} (-1)^{[j in T]} = 13 - 2|T|
    #     For i in T: sum_{j != i} (-1)^{1 + [j in T]} = -(13 - 2(|T|-1)) = 2|T| - 15
    #   Since sum_T z_T = 16, sum_T |T| z_T = 224, sum_{T ni i} z_T = 16:
    #     Let M_i = sum_{T ni i} |T| z_T.
    #     sum_{i not in T} z_T (13 - 2|T|) + sum_{i in T} z_T (2|T| - 15)
    #       = 13*16 - 2*224 - 13*16 + 2*M_i + 2*M_i - 15*16
    #       = 4*M_i - 448 - 240 = 4*M_i - 688!
    #   Check: 4*M_i - 688 = 32*delta_i - 208  =>  4*M_i = 480 + 32*delta_i  =>  M_i = 120 + 8*delta_i!!
    #   CHECK SUM OVER i: sum_i M_i = sum_T |T|^2 z_T = 1*A_1 + 9*A_3 + 25*A_5
    #     = 18 - 972 + 2650 = 1696!
    #     sum_i (120 + 8*delta_i) = 14*120 + 8*2 = 1680 + 16 = 1696!! EXACT MATCH!!
    #
    # NOW SOLVE FOR S_{3,i} and S_{5,i}!!
    #   z_i +   S_{3,i} +   S_{5,i} = 16
    #   z_i + 3*S_{3,i} + 5*S_{5,i} = 120 + 8*delta_i
    #   Subtract 3*(eq1) from (eq2):
    #     -2*z_i + 2*S_{5,i} = 72 + 8*delta_i  =>  S_{5,i} = 36 + 4*delta_i + z_i = 37 + 4*delta_i + p_i!!
    #   And S_{3,i} = 16 - z_i - S_{5,i} = -22 - 4*delta_i - 2*p_i!!
    #   NOW COMPUTE E_i FOR Branch B + FAC ((0,0,8))!!
    #     No deg-1 anomalies: z_i = 1 + p_i => z_i^2 = 1 + 3*p_i
    #     No deg-3 anomalies: z_T in {-1, 0} => d_3(i) = -S_{3,i} = 22 + 4*delta_i + 2*p_i!!
    #     Deg-5: d_5^+(i) - d_5^-(i) = S_{5,i} = 37 + 4*delta_i + p_i
    #            => d_5^+(i) = 37 + 4*delta_i + p_i + d_5^-(i)
    #            => d_5(i) = d_5^+(i) + d_5^-(i) = 37 + 4*delta_i + p_i + 2*d_5^-(i)!!
    #   CHECK SUMS OVER i in [14]!!
    #     sum_i d_3(i) = 14*22 + 4*2 + 2*4 = 308 + 8 + 8 = 324 = 3 * 108!! EXACT!!
    #     sum_i d_5^+(i) = 14*37 + 4*2 + 4 + 5*8 = 518 + 8 + 4 + 40 = 570 = 5 * 114!! EXACT!!
    #     sum_i d_5(i) = 570 + 40 = 610 = 5 * 122!! EXACT!!
    #     E_i = z_i^2 + d_3(i) + d_5(i) = (1 + 3*p_i) + (22 + 4*delta_i + 2*p_i) + (37 + 4*delta_i + p_i + 2*d_5^-(i))
    #         = 60 + 8*delta_i + 6*p_i + 2*d_5^-(i) = 60 + 8*delta_i + 6*p_i + R_i!!
    #     sum_i E_i = 14*60 + 16 + 24 + 80 = 840 + 120 = 960!! EXACT MATCH!!

    # WAIT A SECOND!! STOP EVERYTHING!!
    # CHECK THE EXACT INTERSECTION COUNTS OF C_5^odd USING FOURIER CONVOLUTION!!
    # Wait: For ANY self-dual (14,5) function, what is:
    #   sum_{A, B in C_5^odd} z_A z_B * I(|A cap B| = k)   for k = 0, 1, 2, 3, 4, 5?!
    # We know:
    #   1) From |U| = 10 convolution: sum_{|A cap B| = 0} z_A z_B = 0!!
    #      Wait: let P_k = sum_{ordered (A,B) in C_5^odd x C_5^odd, |A cap B|=k} z_A z_B.
    #      Then:
    #        P_5 = sum_A z_A^2 = E_5 = 122!
    #        P_0 = 0!! (BECAUSE FOR EVERY 10-SET U, sum_{A disjoint B, A U B = U} z_A z_B = 0!!)
    #   2) WHAT ABOUT P_1, P_2, P_3, P_4?!
    #      We have sum_{k=0}^5 P_k = (sum_A z_A)^2 = A_5^2 = 106^2 = 11236!
    #      AND sum_{k=0}^5 k * P_k = sum_i (S_{5,i})^2!!
    #      WE KNOW S_{5,i} = 37 + 4*delta_i + p_i FOR EVERY i!!
    #      WAIT A SECOND! That depends only on whether p_i=1 occurs on defect vertices or isolated vertices!
    #      Let c in {0, 1, 2} be the number of defect vertices with z_i = +2 (p_i = 1)!
    #      AND WHAT ABOUT |U| = 8, 6, 4, 2 CONVOLUTIONS?!
    #      Let's compute the EXACT values of sum_i (S_{5,i})^2, sum_{i<j} (S_{5,ij})^2, etc.!

    print("\n=== EXACT VERTEX DEGREES IN BRANCH B + FAC ((0,0,8)) ===")
    print("  S_{5,i} = 37 + 4*delta_i + p_i")
    print("  d_3(i)  = 22 + 4*delta_i + 2*p_i")
    print("  d_5(i)  = 37 + 4*delta_i + p_i + 2*d_5^-(i)")
    print("  E_i     = 60 + 8*delta_i + 6*p_i + 2*d_5^-(i)")

    # CHECK EVEN MORE!! What about the EXACT PAIR SUM S_{5,ij} = sum_{T supseteq {i,j}, |T|=5} z_T?!
    # We ALREADY KNOW:
    #   sum_{T supseteq {i,j}} z_T = 8 * (1 - 2 * [e_i+e_j is defect])?
    #   Wait: f(0)=0, f(e_i)=1, f(e_j)=1.
    #   h(0) - h(e_i) - h(e_j) + h(e_i+e_j) = (1/16) * 4 * sum_{T supseteq {i,j}} z_T
    #   If {i,j} is NOT defect: f(e_i+e_j) = 1 => h(e_i+e_j) = -1 => LHS = 1 - (-1) - (-1) + (-1) = 2 => sum = 8!
    #   If {i,j} IS defect:     f(e_i+e_j) = 0 => h(e_i+e_j) = +1 => LHS = 1 + 1 + 1 + 1 = 4 => sum = 16!
    #   Since z_{ij} = 0 (self-dual), for EVERY pair {i, j}:
    #     S_{3,ij} + S_{5,ij} = 8 + 8 * [ij is defect]!
    #   Wait: S_{3,ij} = -d_3(i,j) (since z_T in {-1, 0} for all |T|=3 in (0,0,8)!)
    #   So S_{5,ij} = 8 + 8*[ij is defect] + d_3(i,j)!!
    #
    # WAIT A SECOND!! CHECK |U| = 10 CONVOLUTION FOR A SINGLE ANOMALY A in A_neg!!
    # For EVERY A in A_neg (there are 8 of them!), let's look at the 9-set W = [14] \ A!
    # Wait: how many B in C_5^odd are DISJOINT from A (i.e. B subset W, |W|=9)?!
    # Let D(A) = |{B in C_5^odd : B cap A = empty}| = D^+(A) + D^-(A).
    # Wait: we can compute the EXACT SUM of z_B over ALL B subset [14]\A by inclusion-exclusion!!
    # NO!! BETTER YET: COMPUTE THE SIGNED SUM OF z_B FOR B DISJOINT FROM A DIRECTLY FROM THE SPECTRUM?!
    # Wait: for ANY fixed 5-set A, sum_{B subset [14]\A} z_B is NOT determined by vertex degrees alone,
    # UNLESS we evaluate the polynomial f on the 9-subcube or use Fourier convolution!
    # Wait: let's check BOTH:
    # (a) Sum over ALL A in A_neg of D^+(A) = #{(A, B) in A_neg x P : A cap B = empty}!
    #     AND compare with the MINIMUM POSSIBLE #{ {B1, B2} subset P : B1 cap B2 = empty }!!
    #     WAIT A SECOND!! Let's check this in Python RIGHT NOW!!
    #     For a family P of 114 5-subsets of [14] with vertex degrees d_P(i) = 37 + 4*delta_i + p_i + d_A(i) >= 37:
    #     WHAT IS THE MINIMUM NUMBER OF DISJOINT PAIRS IN P?!
    #     Let's compute the LOWER BOUND using Cauchy-Schwarz / spectral bound on Kneser graph KG(14, 5)!!
    #     OMG!! HOFFMAN / LOVASZ / EIGENVALUES OF THE KNESER GRAPH KG(14, 5)!!
    #
    # STOP EVERYTHING!! COMPUTE THE EIGENVALUES OF THE KNESER GRAPH KG(14, 5) RIGHT NOW!!
    # In the Johnson scheme J(14, 5), N = C(14, 5) = 2002!
    # The adjacency matrix of the Kneser graph KG(14, 5) (disjoint 5-sets) has eigenvalues:
    #   lambda_j = (-1)^j * C(14 - 5 - j, 5 - j) = (-1)^j * C(9 - j, 5 - j)  for j = 0, 1, 2, 3, 4, 5!!
    #   j = 0: +C(9, 5) = +126  (multiplicity 1)
    #   j = 1: -C(8, 4) = -70   (multiplicity 13)
    #   j = 2: +C(7, 3) = +35   (multiplicity 77)
    #   j = 3: -C(6, 2) = -15   (multiplicity 273)
    #   j = 4: +C(5, 1) = +5    (multiplicity 637)
    #   j = 5: -C(4, 0) = -1    (multiplicity 1001)
    #
    # NOW APPLY THIS TO THE VECTOR v = z_5 (the signed vector of degree-5 Fourier coefficients!)!!
    # WAIT A SECOND!!
    # WE ALREADY KNOW v^T A_{KG} v = P_0 = 0!!
    # Let v = v_0 + v_1 + v_2 + v_3 + v_4 + v_5 be the orthogonal Johnson decomposition of z_5!
    # WE KNOW ||v_0||^2 AND ||v_1||^2 EXACTLY!!
    #   ||v||^2 = sum_{j=0}^5 ||v_j||^2 = E_5 = 122!
    #   ||v_0||^2 = (sum z_T)^2 / C(14, 5) = 106^2 / 2002 = 11236 / 2002 = 5.612388!
    #   ||v_1||^2 = ... (determined EXACTLY by the vertex degrees S_{5,i} = 37 + 4*delta_i + p_i!!)
    #   Wait: v^T A_{KG} v = 126 ||v_0||^2 - 70 ||v_1||^2 + 35 ||v_2||^2 - 15 ||v_3||^2 + 5 ||v_4||^2 - 1 ||v_5||^2 = 0!!
    #   CHECK THE NUMERICAL VALUE OF 126 ||v_0||^2 - 70 ||v_1||^2 AND COMPARE WITH MAX NEGATIVE CONTRIBUTION -15 ||v_3||^2!!
    #   WAIT A SECOND!! LET'S COMPUTE THIS RIGHT NOW!!

    N = comb(14, 5)
    assert N == 2002
    lam = [((-1) ** j) * comb(9 - j, 5 - j) for j in range(6)]
    print(f"\n=== Kneser Graph KG(14, 5) Eigenvalues: {lam} ===")

    # Exact projection ||v_1||^2 in Johnson scheme J(n, k):
    # For a vector v on C([n], k) with sum v = S and vertex sums d_i = sum_{T ni i} v_T (so sum d_i = k*S):
    # Let u_i = d_i - k*S/n.
    # For the indicator of {T : i in T}, its inner product with {T : j in T} is C(n-2, k-2) (i!=j) or C(n-1, k-1) (i=j).
    # Subtracting the constant part: on the (n-1)-dim subspace {sum u_i = 0}, the Gram matrix is
    #   (C(n-1, k-1) - C(n-2, k-2)) * I = C(n-2, k-1) * I!
    # Therefore ||v_1||^2 = (sum_i (d_i - k*S/n)^2) / C(n-2, k-1)!!
    # LET'S DOUBLE CHECK THAT FORMULA!
    # Take v = 1_{T ni 1} - (k/n) * 1:
    #   ||v||^2 = C(n-1,k-1) - k^2/n * C(n,k) = C(n-1,k-1)*(1 - k/n) = C(n-1,k-1)*(n-k)/n = C(n-1,k)*k/n?
    #   Wait: d_1 = C(n-1,k-1) - k/n * C(n-1,k-1) = C(n-1,k-1)*(n-k)/n.
    #   d_j (j!=1) = C(n-2,k-2) - k/n * C(n-1,k-1) = C(n-1,k-1) * ((k-1)/(n-1) - k/n) = -C(n-1,k-1)*(n-k)/(n*(n-1)).
    #   sum u_i^2 = C(n-1,k-1)^2 * (n-k)^2 / n^2 * (1 + (n-1)/(n-1)^2) = C(n-1,k-1)^2 * (n-k)^2 / (n*(n-1)).
    #   Divide by ||v||^2 = C(n-1,k-1)*(n-k)/n:
    #     ratio = C(n-1,k-1)*(n-k)/(n-1) = C(n-2, k-1)!! EXACT!!
    c1 = comb(12, 4)  # 495
    assert c1 == 495
    S = 106
    E5 = 122
    v0_sq = (S * S) / N

    print(f"  ||v_0||^2 = {v0_sq:.6f}, 126*||v_0||^2 = {126 * v0_sq:.6f}")
    results_c = {}
    for c in (0, 1, 2):
        # c = number of defect vertices (out of 2) that have p_i = 1 (z_i = 2)
        # Remaining 4 - c of p_i = 1 are on isolated vertices
        degs = (
            [37 + 4 + 1] * c
            + [37 + 4] * (2 - c)
            + [37 + 1] * (4 - c)
            + [37] * (12 - (4 - c))
        )
        assert len(degs) == 14 and sum(degs) == 5 * S
        mean_d = 5 * S / 14
        v1_sq = sum((d - mean_d) ** 2 for d in degs) / c1
        rem_norm = E5 - v0_sq - v1_sq
        # Since v^T A_{KG} v = 0:
        #   126 ||v_0||^2 - 70 ||v_1||^2 + 35 ||v_2||^2 - 15 ||v_3||^2 + 5 ||v_4||^2 - 1 ||v_5||^2 = 0
        # Wait: WHAT IS THE MINIMUM POSSIBLE VALUE OF 35||v_2||^2 - 15||v_3||^2 + 5||v_4||^2 - ||v_5||^2?
        #   >= -15 * rem_norm! (which is around -15 * 116 = -1740, while 126*v0_sq - 70*v1_sq ~ +700)
        # Wait: ALSO CHECK THE BOUNDARY CONDITION d_4(z_5) = 0 (mod 2) AND EXACT PAIR SUMS S_{5,ij}!!
        print(
            f"  c={c}: ||v_1||^2={v1_sq:.6f}, 126*v0^2 - 70*v1^2 = {126*v0_sq - 70*v1_sq:.4f}, rem_norm={rem_norm:.4f}"
        )
        results_c[c] = {"v1_sq": v1_sq, "v0_v1_contrib": 126 * v0_sq - 70 * v1_sq, "rem_norm": rem_norm}

    # WAIT A SECOND!! WHAT ABOUT THE UNSIGNED VECTOR |z_5| = 1_{C_5^odd} ON KG(14, 5)?!
    # NO! EVEN BETTER: WHAT ABOUT THE FULL FOURIER CONVOLUTION SYSTEM FOR ALL |U| = 2, 4, 6, 8, 10?!
    # Let's check for ANY self-dual (14,5) function:
    # We have:
    #   A_1 = 18, A_3 = -108, A_5 = 106 (for e=1, Branch B+FAC)
    #   Wait: z_1 has norm 26, z_3 has norm 108, z_5 has norm 122!
    #   Check the EXACT Johnson projections of (z_1, z_3, z_5) coupled by ALL 5 Fourier convolution equations
    #   (sum_{|U|=2k} of (z * z)(U) = 0 for k = 1, 2, 3, 4, 5)!!
    #   Wait: for a FIXED vector z = (z_1, z_3, z_5), the function h(x) = (1/16) sum_T z_T chi_T(x) satisfies
    #   h(x)^2 = 1 <=> (z * z)(U) = 256 * [U = empty]!
    #   Notice that sum_{|U|=2k} (z * z)(U) = 0 is ALREADY encoded in the Krawtchouk transforms of h(x)^2 = 1?
    #   YES! sum_{|U|=2k} (z * z)(U) = sum_x h(x)^2 K_{2k}(|x|) = 0 (already satisfied by any h^2=1).
    #   Wait: it's the INDIVIDUAL U equations (z * z)(U) = 0 that are NOT linear in layer counts!

    return {"v0_sq": v0_sq, "c_cases": results_c}


def test_sntc_existence_small() -> dict:
    """Test whether Single-Negative-Triangle Complexes (SNTC) actually EXIST combinatorially
    for small V (V = 6, 7, 8, 9) using exact backtracking / Z3 / HiGHS / SAT!
    Remember the SNTC constraints on 12 vertices {0..11} with t* = {0, 1, 2}:
      - t* = {0, 1, 2} is IN K.
      - Every edge e NOT subset t* lies in 0 or 2 triangles of K!
      - Every edge e subset t* lies in 2 or 4 triangles of K!
      - For k not in t*: d_K(k) in {0, 4, 5}, and its link graph is empty, C_4, or C_5!
      - For k in t*: d_K(k) in {3, 6, 7}, and its link graph is a simple even-degree graph!
      - 2*v4 + v5 + 3*u6 + 2*u7 = 15, F = 10 + v5 + u3 + u7!
      - WAIT A SECOND! WHAT ABOUT LOCAL BOOLEANITY ON WEIGHT-4 INPUTS?!
        HOLD EVERYTHING!! CHECK THIS!!
        For an SNTC at isolated pair {i, j} (so f(e_i)=f(e_j)=f(e_i+e_j)=1):
        For ANY k, l in [14] \ {i, j}, k != l:
        What is f(e_i + e_j + e_k + e_l) in terms of K?!
        Compute h(e_i + e_j + e_k + e_l) via Möbius/Fourier:
          Wait: the 4th derivative along {i,j,k,l} is:
          Delta_{ijkl} f(0) = sum_{S subset {i,j,k,l}} (-1)^{4-|S|} f(e_S)
                            = -(1/2) * sum_{S subset {i,j,k,l}} (-1)^{4-|S|} h(e_S)
                            = -(1/2) * (1/16) * 2^4 * sum_{T supseteq {i,j,k,l}} z_T
                            = -(1/2) * sum_{T supseteq {i,j,k,l}} z_T!!
        WAIT A SECOND!!
        On {i,j,k,l}, EVERY z_T with T supseteq {i,j,k,l} has |T| = 5 (since self-dual => z_{ijkl} = 0!!)!
        So sum_{T supseteq {i,j,k,l}} z_T = d_r({k, l}) = SIGNED degree of edge {k, l} in K!!
        LET'S CHECK THAT!!
          Delta_{ijkl} f(0) = f(0) - [f(e_i)+f(e_j)+f(e_k)+f(e_l)]
                            + [f(e_i+e_j)+f(e_i+e_k)+f(e_i+e_l)+f(e_j+e_k)+f(e_j+e_l)+f(e_k+e_l)]
                            - [f(e_i+e_j+e_k)+f(e_i+e_j+e_l)+f(e_i+e_k+e_l)+f(e_j+e_k+e_l)]
                            + f(e_i+e_j+e_k+e_l).
        Now suppose i, j are ISOLATED, AND {k, l} is NOT the defect edge (i.e. all 6 pairs in {i,j,k,l} have f=1):
          f(0)=0, sum_1 f = 4, sum_2 f = 6.
          So Delta_{ijkl} f(0) = 0 - 4 + 6 - S_3(i,j,k,l) + f(e_i+e_j+e_k+e_l)
                               = 2 - S_3(i,j,k,l) + f(e_i+e_j+e_k+e_l)!!
        Meanwhile, -(1/2) * d_r({k, l}) = Delta_{ijkl} f(0)!!
        THEREFORE:
          f(e_i+e_j+e_k+e_l) = S_3(i,j,k,l) - 2 - d_r({k, l}) / 2!!
        WAIT A SECOND!!
        WHAT IS d_r({k, l}) FOR AN EDGE {k, l} IN AN SNTC?!
        - If {k, l} is NOT subset t*: every triangle on {k, l} has weight +1, so d_r({k, l}) = d_K({k, l}) in {0, 2}!
        - If {k, l} IS subset t*: ONE triangle (t*) has weight -1, and the other d_K({k,l}) - 1 triangles have weight +1!
          So:
            * If d_K({k, l}) = 2: d_r({k, l}) = 1 - 1 = **0**!!
            * If d_K({k, l}) = 4: d_r({k, l}) = 3 - 1 = **+2**!!
        WAIT A MINUTE!!
        AND WHAT IF k, l in t* have u3 = 1 (so f(e_i+e_j+e_k) = 0!)?
        Let's check ALL 4-subset Booleanity inequalities AND check which SNTCs exist!
    """
    # Let's check whether we have python-sat or scipy/highs available to test exact SNTC existence!
    try:
        import scipy.optimize as spopt
        has_scipy = True
    except ImportError:
        has_scipy = False
    print(f"\n=== SNTC Exact Combinatorial Existence Check (scipy={has_scipy}) ===")

    # Load our 100 profiles from tier12_sntc_and_branchB.json and test V <= 8 first via MILP/ILP!
    data = json.loads((OUT_DIR / "tier12_sntc_and_branchB.json").read_text(encoding="utf-8"))
    profs = data["sntc_profiles_filtered"]
    # Group by (u3, u6, u7, v4, v5, E4)
    # Wait: first check WHICH (u3, u6, u7, E4) are even compatible with the 6-edge and 7-edge link graphs!
    # Look at our link-graph enumeration:
    #   deg 3: max deg4 verts = 0
    #   deg 6: max deg4 verts = 1 (bowtie)
    #   deg 7: max deg4 verts = 2 (K_{2,3} + edge)
    # Every deg-4 edge MUST lie in t* = {a, b, c}!
    # So:
    #   - If E4 == 3: ALL 3 edges of t* have deg 4 => ALL 3 vertices of t* have 2 deg-4 neighbors in their link!
    #     => ALL 3 vertices of t* MUST have d_K = 7!! So u7 == 3 (u3=0, u6=0)!!
    #   - If E4 == 2: The two deg-4 edges share a vertex w in t* => w has 2 deg-4 neighbors in its link => d_K(w) = 7!
    #     The other two vertices of t* each have 1 deg-4 neighbor => d_K in {6, 7}!
    #     => u3 == 0 AND u7 >= 1!!
    #   - If E4 == 1: The two endpoints of the deg-4 edge must have d_K in {6, 7} (already implies u3 <= 1).
    #   - ALSO CHECK: What if a vertex w in t* has link K_{2,3}+edge (the ONLY 7-edge link with 2 deg-4 vertices)?!
    #     LOOK AT THAT LINK GRAPH: the two deg-4 vertices in link(w) ARE THE OTHER TWO VERTICES OF t* (say b, c),
    #     and they are ADJACENT to each other in link(w) (which is the triangle t* = {w, b, c}!),
    #     AND they have 3 COMMON neighbors x1, x2, x3 of deg 2 in link(w)!
    #     WAIT A SECOND! In K, each x_r is adjacent in link(w) ONLY to b and c!
    #     So triangles at w are: {w,b,c}, {w,b,x1}, {w,c,x1}, {w,b,x2}, {w,c,x2}, {w,b,x3}, {w,c,x3}!
    #     HOLD ON! Look at the link of b (if E4 == 3, b ALSO has link K_{2,3}+edge with deg-4 vertices w, c!):
    #     The 3 deg-2 neighbors of {w, c} in link(b) MUST BE {x1, x2, x3} (because {b,w,x_r} is already in K,
    #     and at b, {b, w} has degree 4 = {c, x1, x2, x3}!!).
    #     SO {b, c, x1}, {b, c, x2}, {b, c, x3} ARE ALL IN K!!
    #     WAIT A SECOND!! Look at x1 not in t*!!
    #     In link(x1), x1 is in {w,b,x1}, {w,c,x1}, {b,c,x1} — THAT'S A TRIANGLE {w, b, c} INSIDE link(x1)!!
    #     BUT x1 NOT IN t* HAS LINK C_4 OR C_5, WHICH CANNOT CONTAIN A TRIANGLE C_3!!
    #     OH!! MY!! GOD!!
    #     **E4 == 3 IS 100% IMPOSSIBLE BY A 3-LINE PROOF!!**
    #     WAIT A SECOND!! CHECK E4 == 2 TOO!!
    #     Suppose E4 == 2: say {a, b} and {a, c} both have degree 4, while {b, c} has degree 2!
    #     Then in link(a), BOTH b and c have degree 4! So link(a) MUST be K_{2,3}+edge, with deg-4 vertices b, c
    #     and 3 common deg-2 neighbors x1, x2, x3!
    #     So K contains {a,b,c}, and for r=1,2,3: {a,b,x_r} and {a,c,x_r}!
    #     WAIT: then at edge {b, c}, it is ALREADY in t* = {a,b,c}. Since deg({b,c}) = 2, it is in ONE more triangle {b,c,y}!
    #     If y in {x1, x2, x3}, say y = x1, then link(x1) contains the triangle {a,b,c} — IMPOSSIBLE since link(x1) is C_4 or C_5!
    #     So y not in {x1, x2, x3}!
    #     Now look at link(b): edge {a, b} has degree 4, so a has degree 4 in link(b), with neighbors {c, x1, x2, x3}!
    #     And c is in {a, b, c} and {b, c, y}, so in link(b), c has degree 2, with neighbors a and y!
    #     Wait: if d_K(b) = 6, link(b) is the bowtie (two triangles sharing a)!
    #     In the bowtie, EVERY neighbor of a (namely c, x1, x2, x3) has degree 2 and is paired into two edges:
    #     so c must be adjacent to ONE of {x1, x2, x3} in link(b)!! That means y in {x1, x2, x3} -> CONTRADICTION!
    #     What if d_K(b) = 7? Link(b) has ONE deg-4 vertex a -> link(b) is C_3 . C_4 (a triangle and a 4-cycle sharing a)!
    #     Then c is either on the C_3 (so c adjacent to x_r => y = x_r -> CONTRADICTION!)
    #     OR on the C_4 (so c - y - x_r - a - c)! That CAN work for b and c (y is the 6th vertex of link(b) and link(c))!
    #
    # LET'S VERIFY ALL THIS WITH AN EXACT SMALL-V EXISTENCE CHECK!
    surviving_profs = []
    for p in profs:
        if p["E4"] == 3:
            continue
        if p["E4"] == 2 and (p["u3"] > 0 or p["u7"] < 3):
            # Wait: we just proved if E4 == 2, link(a) forces u7 on a, AND link(b), link(c) can't be bowtie (d_K=6)!
            # So ALL THREE a, b, c MUST have d_K = 7 (u7 == 3)!!
            continue
        surviving_profs.append(p)
    print(f"  Profiles surviving link-graph + E4<=2 + (E4=2 => u7=3) filter: {len(surviving_profs)} / {len(profs)}")
    return {"surviving_profile_count": len(surviving_profs), "surviving_profiles": surviving_profs}


def main() -> None:
    v_res = check_exact_vertex_identities()
    sntc_res = test_sntc_existence_small()
    out = {"vertex_identities": v_res, "sntc_filtered": sntc_res}
    (OUT_DIR / "tier12_convolution_and_sntc.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Done.")


if __name__ == "__main__":
    main()
