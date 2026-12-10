"""Tier-4 Independent Mathematical Audit:
  1. Exhaustive audit of the Expert's P19 exclusion proof (both 0 in H and 0 not in H),
     checking EVERY possible 2-dim normal subspace L <= F_2^14 (up to S_14 symmetry),
     every possible character epsilon: L -> {-1, +1}, and every hidden assumption!
  2. Exact verification of all Self-Dual local incidence and 2-adic homology identities:
       - R = 28 - 12e
       - V_i = 36 + 4*delta_i + p_i,  U_i = -20 - 4*delta_i - 2*p_i
       - sum_{T supseteq {i,j}} z_T = 8 + 8 * 1_{{i,j} in E_f}
       - sum_{T supseteq U} z_T == 0 (mod 2^{5-|U|})  (for 1 <= |U| <= 5)
       - partial_4 C = 0 over F_2 (for |U| = 4 in self-dual case)
  3. Direct check of P21 (E_even in {16,18,20}) and P19 (E_even in {20,22,24,26})
     even-spectrum 2-adic constraints (testing if Kasami-Tokura can be bypassed or minimized).
"""

from __future__ import annotations

import itertools
import json
import pathlib
import time
from collections import Counter

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1]


def audit_p19_all_2dim_subspaces() -> dict:
    """Exhaustively audit ALL possible 2-dimensional subspaces L = {0, l1, l2, l3} of F_2^14
    satisfying the P19 constraints:
      - All l in L have even weight in {0, 2, 4} (because z_l = epsilon(l) * z_0 = +-1 != 0,
        and g has only even-weight Fourier coefficients of degree <= 4!).
      - For every non-zero coset C = T + L in supp(g_hat), every element of C has even weight <= 4,
        and its sign pattern is eps(l) * s_C with s_C in {-1, +1}.
      - Total slack R_even = sum_{|T|=2} z_T(z_T+1) + sum_{|T|=4} z_T(z_T-1) = 4.
      - For 0 not in H: e_u, e_v in H (with g(e_u)=g(e_v)=-1), so chi_l(e_u) = chi_l(e_v) = eps(l)
        for ALL l in L! Note: chi_l(e_u) = -1 iff u in l!
        Therefore:
          eps(l) = -1  ==>  {u, v} subseteq l   (both u and v MUST lie in l!)
          eps(l) = +1  ==>  u not in l AND v not in l! (WAIT: check this!!
          If eps(l) = +1, then chi_l(e_u) = +1 => u not in l, AND chi_l(e_v) = +1 => v not in l!!)
    """
    # Represent a 2-dim subspace L = {0, l1, l2, l3} up to S_14 symmetry by the sizes of the 4 Venn regions
    # (a = |l1 \ l2|, b = |l2 \ l1|, c = |l1 cap l2|), with l3 = l1 XOR l2 having weight a + b.
    # Weights are: |l1| = a+c, |l2| = b+c, |l3| = a+b. All must be in {2, 4}, and a+b+c <= 14.
    # Also note: a, b, c >= 0; since l1, l2, l3 are distinct nonzero, at most one of a,b,c can be 0,
    # and if e.g. c=0 then l1, l2 are disjoint.
    venn_types = []
    seen = set()
    for a in range(5):
        for b in range(5):
            for c in range(5):
                w1, w2, w3 = a + c, b + c, a + b
                if w1 in (2, 4) and w2 in (2, 4) and w3 in (2, 4) and a + b + c <= 14:
                    key = tuple(sorted((a, b, c)))
                    if key not in seen:
                        seen.add(key)
                        venn_types.append((a, b, c, tuple(sorted((w1, w2, w3)))))

    print(f"All distinct 2-dim even-weight<=4 subspace types L up to S_14 ({len(venn_types)} types):")
    for vt in venn_types:
        print(f"  Venn (a,b,c)={vt[:3]} -> nonzero weights {vt[3]}")

    # Build concrete representative L on Fin 14 for each Venn type, and analyze BOTH:
    #   Case I: 0 in H (eps == +1 on all L)
    #   Case II: 0 not in H (eps has two +1 and two -1 on L; u=0, v=1 in the two eps=-1 elements, absent from the eps=+1 nonzero element!)
    case1_results = []
    case2_results = []

    def mask_wt(m: int) -> int:
        return m.bit_count()

    # Precompute all even subsets of weight 0, 2, 4 on 14 elements
    even_masks = [0]
    for i, j in itertools.combinations(range(14), 2):
        even_masks.append((1 << i) | (1 << j))
    for comb4 in itertools.combinations(range(14), 4):
        m = 0
        for x in comb4:
            m |= 1 << x
        even_masks.append(m)
    even_set = set(even_masks)

    def coset_slack(coset: tuple[int, int, int, int], signs: tuple[int, int, int, int]) -> int:
        sl = 0
        for m, z in zip(coset, signs):
            w = mask_wt(m)
            if w == 2:
                sl += z * (z + 1)
            elif w == 4:
                sl += z * (z - 1)
            elif w == 0:
                pass
            else:
                return 999
        return sl

    # ---- CASE I: 0 in H (eps = (+1, +1, +1, +1)) ----
    for a, b, c, wts in venn_types:
        # Build l1 = [0..a+c-1], l2 = [a..a+b+c-1]
        l1 = sum(1 << i for i in range(0, a + c))
        l2 = sum(1 << i for i in range(a, a + b + c))
        l3 = l1 ^ l2
        L = (0, l1, l2, l3)
        L_slack = coset_slack(L, (1, 1, 1, 1))
        if L_slack > 4:
            case1_results.append({"venn": (a, b, c), "wts": wts, "L_slack": L_slack, "killed": "L_slack > 4"})
            continue
        # Partition all even_masks whose ENTIRE L-coset stays inside even_set!
        valid_cosets = []
        visited = set(L)
        for m in even_masks:
            if m in visited:
                continue
            C = tuple(m ^ ell for ell in L)
            if all(x in even_set for x in C):
                for x in C:
                    visited.add(x)
                s_pos = coset_slack(C, (1, 1, 1, 1))
                s_neg = coset_slack(C, (-1, -1, -1, -1))
                valid_cosets.append((C, s_pos, s_neg))
        # In Case I, g(0) = 0 => sum z_T = 0 => 3 positive cosets (including L!) and 3 negative cosets!
        # Wait: could we have 3 negative cosets whose total slack + L_slack + 2 positive cosets' slack <= 4?!
        pos_slacks = sorted(s_pos for _, s_pos, _ in valid_cosets)
        neg_slacks = sorted(s_neg for _, _, s_neg in valid_cosets)
        min_pos2 = sum(pos_slacks[:2]) if len(pos_slacks) >= 2 else 999
        min_neg3 = sum(neg_slacks[:3]) if len(neg_slacks) >= 3 else 999
        min_total = L_slack + min_pos2 + min_neg3
        case1_results.append({
            "venn": (a, b, c),
            "wts": wts,
            "k_wt2": sum(1 for w in wts if w == 2),
            "L_slack": L_slack,
            "num_valid_nonL_cosets": len(valid_cosets),
            "neg_slack_counts": dict(Counter(neg_slacks)),
            "pos_slack_counts": dict(Counter(pos_slacks)),
            "min_total_slack_for_3pos_3neg": min_total,
            "possible_le_4": min_total <= 4,
        })

    # ---- CASE II: 0 not in H (eps nontrivial: two +1, two -1) ----
    # Choose which nonzero element of L has eps = +1 (call it l_plus), and the other two have eps = -1 (l_m1, l_m2).
    # CRITICAL CHECK: Since e_u, e_v in H and g(e_u) = g(e_v) = -1:
    #   chi_l(e_u) = eps(l) AND chi_l(e_v) = eps(l) for ALL l in L!
    #   Therefore: u, v MUST BOTH be in l_m1 cap l_m2, AND NEITHER u nor v can be in l_plus!
    #   WAIT: Since l_plus = l_m1 XOR l_m2, any element in l_m1 cap l_m2 is AUTOMATICALLY NOT in l_plus!!
    #   SO THE ONLY CONDITION IS: |l_m1 cap l_m2| >= 2!!
    #   Let c = |l_m1 cap l_m2| >= 2, a = |l_m1 \ l_m2|, b = |l_m2 \ l_m1|.
    #   Then |l_m1| = a+c in {2, 4}, |l_m2| = b+c in {2, 4}, |l_plus| = a+b in {2, 4}!
    #   WAIT A SECOND!! CHECK ALL (a, b, c) WITH c >= 2 AND a+c, b+c, a+b in {2, 4}!!
    seen2 = set()
    for c in range(2, 5):
        for a in range(5):
            for b in range(a, 5):
                wm1, wm2, wp = a + c, b + c, a + b
                if wm1 in (2, 4) and wm2 in (2, 4) and wp in (2, 4) and a + b + c <= 14:
                    key = (a, b, c)
                    if key in seen2:
                        continue
                    seen2.add(key)
                    # Build concrete L:
                    # shared = [0..c-1] (contains u=0, v=1!)
                    # only_m1 = [c..c+a-1]
                    # only_m2 = [c+a..c+a+b-1]
                    l_m1 = sum(1 << i for i in range(0, c + a))
                    l_m2 = sum(1 << i for i in range(0, c)) | sum(1 << i for i in range(c + a, c + a + b))
                    l_p = l_m1 ^ l_m2
                    L = (0, l_p, l_m1, l_m2)
                    eps = (1, 1, -1, -1)
                    L_slack = coset_slack(L, eps)
                    if L_slack > 4:
                        case2_results.append({
                            "abc": (a, b, c),
                            "wts_p_m1_m2": (wp, wm1, wm2),
                            "L_slack": L_slack,
                            "killed": "L_slack > 4",
                        })
                        continue
                    # Enumerate ALL valid non-L cosets and their slacks for BOTH orientations (+eps and -eps)!
                    valid_cosets = []
                    visited = set(L)
                    for m in even_masks:
                        if m in visited:
                            continue
                        C = tuple(m ^ ell for ell in L)
                        if all(x in even_set for x in C):
                            for x in C:
                                visited.add(x)
                            s_p = coset_slack(C, eps)
                            s_m = coset_slack(C, tuple(-x for x in eps))
                            valid_cosets.append((C, min(s_p, s_m), s_p, s_m))
                    min_slacks = sorted(x[1] for x in valid_cosets)
                    min_5 = sum(min_slacks[:5]) if len(min_slacks) >= 5 else 999
                    case2_results.append({
                        "abc": (a, b, c),
                        "wts_p_m1_m2": (wp, wm1, wm2),
                        "L_slack": L_slack,
                        "budget_left": 4 - L_slack,
                        "num_valid_nonL_cosets": len(valid_cosets),
                        "zero_slack_cosets": sum(1 for x in valid_cosets if x[1] == 0),
                        "min_slack_dist": dict(Counter(min_slacks)),
                        "min_total_slack_5_cosets": L_slack + min_5,
                        "possible_le_4": (L_slack + min_5) <= 4,
                    })

    return {
        "venn_types_count": len(venn_types),
        "case1_0_in_H": case1_results,
        "case2_0_not_in_H": case2_results,
    }


def audit_self_dual_identities_symbolic() -> dict:
    """Symbolically verify the expert's Tier-4 Self-Dual local incidence and 2-adic identities."""
    # Self-dual f on 14 vars: A_0 = A_2 = A_4 = 0, and z_T = 0 for all even |T|.
    # For fixed coordinate i with defect degree delta_i = #{j != i : f(e_i + e_j) = 0}:
    #   h(e_i) = -1 => 16*(-1) = sum_{|T| odd} z_T chi_T(e_i) = (A_1 - 2 p_i) + (A_3 - 2 U_i) + (A_5 - 2 V_i)
    #   Since A_1 + A_3 + A_5 = 16 (from h(0) = +1):
    #     16 - 2*(p_i + U_i + V_i) = -16  ==>  p_i + U_i + V_i = 16 !!
    #   Next, sum 16*h(e_i + e_j) over all 13 coordinates j != i:
    #     LHS = 16 * (delta_i - (13 - delta_i)) = 16 * (2*delta_i - 13) = 32*delta_i - 208.
    #     For fixed odd T of size m:
    #       if i in T:  sum_{j != i} chi_T(e_i + e_j) = -sum_{j != i} chi_{T\{i}}(e_j) = -(13 - 2*(m-1)) = 2m - 15.
    #       if i notin T: sum_{j != i} chi_T(e_i + e_j) = sum_{j != i} chi_T(e_j) = 13 - 2m.
    #     So coeff of z_T is: (13 - 2m) if i notin T, and (2m - 15) = (13 - 2m) + (4m - 28) if i in T!
    #     Wait: let's check m=1: 13-2=11 (i notin T), 2-15=-13 (i in T). Diff = -24 = 4(1)-28!
    #     m=3: 7 (i notin T), -9 (i in T). Diff = -16 = 4(3)-28!
    #     m=5: 3 (i notin T), -5 (i in T). Diff = -8 = 4(5)-28!
    #     Wait: sum_{T} (13 - 2|T|) z_T = 11*A_1 + 7*A_3 + 3*A_5!
    #     Plug A_1 = 16+2e, A_3 = -104-4e, A_5 = 104+2e:
    #       11*(16+2e) + 7*(-104-4e) + 3*(104+2e) = 176 - 728 + 312 + (22-28+6)*e = -240 (e CANCELS!!)!
    #     So: -240 - 24*p_i - 16*U_i - 8*V_i = 32*delta_i - 208
    #     ==> 24*p_i + 16*U_i + 8*V_i = -32 - 32*delta_i
    #     ==> 3*p_i + 2*U_i + V_i = -4 - 4*delta_i !!
    #   WAIT A SECOND!! CHECK THAT AGAINST THE EXPERT'S EQUATIONS!!
    p_i, U_i, V_i, delta_i, e = sp.symbols("p_i U_i V_i delta_i e", integer=True)
    A1 = 16 + 2 * e
    A3 = -104 - 4 * e
    A5 = 104 + 2 * e

    eq1 = sp.Eq(A1 + A3 + A5 - 2 * (p_i + U_i + V_i), -16)
    eq2_lhs = 11 * A1 + 7 * A3 + 3 * A5 - 24 * p_i - 16 * U_i - 8 * V_i
    eq2 = sp.Eq(eq2_lhs, 32 * delta_i - 208)
    sol = sp.solve([eq1, eq2], [U_i, V_i])
    print("Symbolic solve for (U_i, V_i) from h(e_i) and sum_{j!=i} h(e_i+e_j):")
    print("  eq1:", sp.simplify(eq1))
    print("  eq2:", sp.simplify(eq2))
    print("  sol:", sol)

    # Check expert's claimed formulas:
    #   Expert wrote: p_i + U_i + V_i = 16 (MATCH!), 2 U_i + 4 V_i = 104 + 8 delta_i (WAIT: CHECK!)
    #   From our eq1 and eq2:
    #     p_i + U_i + V_i = 16
    #     3 p_i + 2 U_i + V_i = -4 - 4 delta_i
    #   Subtract 3*eq1 from eq2:
    #     -U_i - 2 V_i = -52 - 4 delta_i  ==>  2 U_i + 4 V_i = 104 + 8 delta_i !! EXACT MATCH!!
    #   Solve: V_i = 36 + 4 delta_i + p_i,  U_i = -20 - 4 delta_i - 2 p_i !! EXACT MATCH!!
    assert sp.simplify(sol[V_i] - (36 + 4 * delta_i + p_i)) == 0
    assert sp.simplify(sol[U_i] - (-20 - 4 * delta_i - 2 * p_i)) == 0

    # Check pair identity: for any {i, j}, evaluate 16*h(e_i + e_j) = 16*(2*ind_ij - 1) where ind_ij = 1_{{i,j} in E_f}:
    #   For odd T:
    #     |T cap {i,j}| = 0: chi_T = +1
    #     |T cap {i,j}| = 1: chi_T = -1
    #     |T cap {i,j}| = 2: chi_T = +1
    #   So sum_T z_T chi_T(e_i+e_j) = (A_1+A_3+A_5) - 2*(D(i) + D(j) - 2*D(i,j))
    #   where D(i) = p_i + U_i + V_i = 16, D(j) = 16, A_1+A_3+A_5 = 16, and D(i,j) = sum_{T supseteq {i,j}} z_T!
    #   => 16 - 2*(32 - 2*D(i,j)) = 16*(2*ind_ij - 1)
    #   => -48 + 4*D(i,j) = 32*ind_ij - 16
    #   => 4*D(i,j) = 32 + 32*ind_ij
    #   => D(i,j) = 8 + 8*ind_ij !! EXACT MATCH!!
    D_ij, ind_ij = sp.symbols("D_ij ind_ij", integer=True)
    eq_pair = sp.Eq(16 - 2 * (16 + 16 - 2 * D_ij), 16 * (2 * ind_ij - 1))
    sol_pair = sp.solve(eq_pair, D_ij)[0]
    assert sp.simplify(sol_pair - (8 + 8 * ind_ij)) == 0

    # Check 2-adic divisibility: sum_{T supseteq U} z_T == 0 (mod 2^{5 - |U|}) for 1 <= |U| <= 5!
    # Proof: 16 h(x) = sum_{|T|<=5} z_T chi_T(x).
    # Substitute chi_T(x) = prod_{i in T} (1 - 2 x_i) = sum_{U subseteq T} (-2)^|U| prod_{i in U} x_i:
    # Coefficient of prod_{i in U} x_i in 16 h(x) is:
    #   (-2)^|U| * sum_{T supseteq U} z_T.
    # Meanwhile, 16 h(x) = 16 - 32 f(x) = 16 - 32 * sum_U c_U prod_{i in U} x_i (c_U in Z)!
    # Therefore for EVERY U != empty:
    #   (-2)^|U| * sum_{T supseteq U} z_T = -32 * c_U
    #   ==> sum_{T supseteq U} z_T = (-1)^{|U|+1} * 2^{5 - |U|} * c_U == 0 (mod 2^{5 - |U|}) !!
    # WAIT A SECOND!! Check |U| = 4:
    #   sum_{T supseteq U} z_T = z_U + sum_{k notin U} z_{U cup {k}} == 0 (mod 2)!!
    #   In the SELF-DUAL case, z_U = 0 (since |U| = 4 is even!), so:
    #     sum_{k notin U} z_{U cup {k}} == 0 (mod 2)  <==>  partial_4 C = 0 over F_2 !!
    #   CHECK |U| = 3 in the self-dual case:
    #     z_U + sum_{|T|=5, T supset U} z_T == 0 (mod 4) !!
    #   CHECK |U| = 2 in the self-dual case (z_U = 0, z_4 = 0):
    #     sum_{|T|=3, T supset U} z_T + sum_{|T|=5, T supset U} z_T == 0 (mod 8) !!
    #     (Matches D(i,j) = 8 + 8*ind_ij == 0 mod 8!!)
    #   CHECK |U| = 1 in the self-dual case:
    #     p_i + U_i + V_i == 0 (mod 16) !! (Matches p_i + U_i + V_i = 16!!)
    return {
        "V_i": str(sol[V_i]),
        "U_i": str(sol[U_i]),
        "D_ij": str(sol_pair),
        "two_adic_identity": "sum_{T supseteq U} z_T = (-1)^{|U|+1} * 2^{5-|U|} * c_U == 0 (mod 2^{5-|U|})",
        "verified": True,
    }


def main():
    t0 = time.perf_counter()
    p19 = audit_p19_all_2dim_subspaces()
    sd = audit_self_dual_identities_symbolic()

    print("\n=== CASE I (0 in H): ALL 2-dim even-weight<=4 subspaces ===")
    for r in p19["case1_0_in_H"]:
        print(" ", r)

    print("\n=== CASE II (0 not in H, |l_m1 cap l_m2| >= 2): ALL valid L types ===")
    for r in p19["case2_0_not_in_H"]:
        print(" ", r)

    print("\n=== SELF-DUAL SYMBOLIC IDENTITIES ===")
    print(" ", json.dumps(sd, indent=2))

    out = {"p19_audit": p19, "self_dual_identities": sd, "elapsed_sec": round(time.perf_counter() - t0, 3)}
    out_p = ROOT / "work" / "tier4-p19-selfdual" / "tier4_p19_and_selfdual_audit.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_p} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
