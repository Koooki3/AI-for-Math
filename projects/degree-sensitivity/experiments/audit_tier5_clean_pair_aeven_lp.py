r"""Tier-5 Track A Clean Pair Degree-4 Even Completion Test across ALL 7 Closed 2-Manifolds.

For ANY isolated Clean Pair {i, j} (R_{ij} = 0, delta_i = delta_j = 0) of a pointwise self-dual
normalized (14, 5) Boolean function f (on S_2 = 90 OR S_2 = 91, with ZERO assumption on R_i or R_j!):
  Let A(y) := f(0, 1, y) - f(0, 0, y) in {-1, 0, +1} on y in {0, 1}^12.
  1. deg(A) <= 4 (since deg(f) <= 5).
  2. A_odd(y) = (A(y) - A(1 - y)) / 2 = D_{ij} h(y) = (1 - chi(K[S])) / 2 is COMPLETELY FIXED
     by the Clean Pair 2-manifold link K (one of the 7 closed 2-manifolds)!
  3. A_even(y) = (A(y) + A(1 - y)) / 2 is an EVEN degree-<=4 function on {0, 1}^12 (562 monomials:
     |U| in {0, 2, 4}, with 16 * hat(A_even)(U) = z_{{j} u U} in Z!), satisfying for ALL 2048
     antipodal pairs {S, S^c}:
       -1 <= A_even(S) + D_{ij} h(S) <= +1  AND  -1 <= A_even(S) - D_{ij} h(S) <= +1,
     i.e.,
       |A_even(S)| <= 1 - |D_{ij} h(S)|   for ALL 2048 antipodal pairs S!
     In particular:
       - Where |D_{ij} h(S)| = 1 (chi in {-1, +3}): A_even(S) = 0 EXACTLY!
       - Where |D_{ij} h(S)| = 1/2 (chi in {0, 2}): |A_even(S)| <= 1/2 (actually A_even(S) in {-1/2, +1/2}!)
       - Where D_{ij} h(S) = 0 (chi = 1): |A_even(S)| <= 1 (actually A_even(S) in {-1, 0, +1}!)
  4. Moreover, since j is ISOLATED (delta_j = 0), at weight 0 and weight 1:
       A(0) = +1, A(1) = 0 ==> A_even(0) = +1/2!
       For all k in {0..11}: f(e_j + e_k) = 1, f(e_k) = 1 ==> A(e_k) = 0;
         and A(1 - e_k) = f(1 - e_i - e_k) - f(1 - e_i - e_j - e_k) = (1 - f(e_i + e_k)) - (1 - f(e_i + e_j + e_k))
                        = f(e_i + e_j + e_k) - 1 in {-1, 0}, which is KNOWN (= 0 if k in V(K), -1 if k not in V(K))!
       So A_even(e_k) = 0 if k in V(K), and A_even(e_k) = -1/2 if k not in V(K)!
  5. Even better: since 2*A_even(S) = A(S) + A(S^c) in {-2, -1, 0, 1, 2} has FIXED PARITY
     (2*A_even(S) = 2*D_{ij} h(S) mod 2 = 1 - chi(K[S]) mod 2!!), we ALSO know the exact minimum
     Parseval energy E[A_even^2] >= E[(D_{ij} h mod 1)^2] = (1/4) * Pr[chi(K[S]) is even]!!
     Wait: and the total Parseval energy of j's derivative is
       E[A^2] = E[A_even^2] + E[A_odd^2] = (1/256) * sum_{T ni j} z_T^2 <= 1!
     More tightly, on S_2 = 90 (R = 16) and S_2 = 91 (R = 28), we know exact upper bounds on
     sum_{T ni j, i notin T} z_T^2 from R_j <= R!

Let's test ALL 7 closed 2-manifolds right now!
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_tier4_sphere_links as cert7


def analyze_clean_pair_aeven(lk: dict) -> dict:
    t0 = time.time()
    n = 12
    v = lk["v"]
    tris = [tuple(sorted(t)) for t in lk["triangles"]]
    edges = [tuple(sorted(e)) for e in lk["edges"]]
    verts_set = set(range(v))

    # Precompute bitmasks for vertices, edges, triangles
    edge_masks = [(1 << a) | (1 << b) for a, b in edges]
    tri_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in tris]

    # Compute D_{ij} h(S) = (1 - chi(K[S])) / 2 for all 2048 canonical pairs S (with bit 11 == 0)
    # Wait: S and S^c have OPPOSITE D_{ij} h values (odd function!), so |D_{ij} h(S)| == |D_{ij} h(S^c)|!
    half = 1 << (n - 1)  # 2048 antipodal pairs (bit 11 = 0)
    d_vals = np.zeros(half, dtype=float)
    chi_vals = np.zeros(half, dtype=int)
    for mask in range(half):
        # Count |V cap S|, |E(K[S])|, |F(K[S])|
        vs = bin(mask & ((1 << v) - 1)).count("1")
        es = sum(1 for em in edge_masks if (mask & em) == em)
        fs = sum(1 for tm in tri_masks if (mask & tm) == tm)
        chi = vs - es + fs
        chi_vals[mask] = chi
        d_vals[mask] = 0.5 * (1 - chi)

    # Check antipodal consistency: D(S^c) == -D(S)
    full_mask = (1 << n) - 1
    for mask in (0, 1, 7, 123, 511):
        cm = full_mask ^ mask
        vs = bin(cm & ((1 << v) - 1)).count("1")
        es = sum(1 for em in edge_masks if (cm & em) == em)
        fs = sum(1 for tm in tri_masks if (cm & tm) == tm)
        assert (1 - (vs - es + fs)) == -(1 - chi_vals[mask]), "Antipodal oddness check failed!"

    # Count chi distribution on the 2048 pairs:
    n_lock = int(np.sum(np.abs(d_vals) == 1.0))  # chi in {-1, +3} -> A_even(S) = 0!
    n_half = int(np.sum(np.abs(d_vals) == 0.5))  # chi in {0, 2}  -> |A_even(S)| = 1/2!
    n_zero = int(np.sum(d_vals == 0.0))          # chi = 1        -> A_even(S) in {-1, 0, +1}!
    min_aeven_energy_parity = 0.25 * (n_half / half)  # exact lower bound on E[A_even^2] from parity alone!
    aodd_energy = float(np.mean(d_vals ** 2))
    # Multiply by 256 to get z-squared units!
    min_even_z2 = 256.0 * min_aeven_energy_parity
    odd_z2 = 256.0 * aodd_energy  # should equal |Q| + |F|!

    # Build Walsh-Fourier design matrix W (2048 x 562) for EVEN degree <= 4 subsets U (|U| in {0, 2, 4}):
    # A_even(x) = (1/16) * sum_{|U| in {0,2,4}} z_U chi_U(x)
    # Using z_U as continuous variables (in R):
    even_U = (
        [()]
        + list(itertools.combinations(range(n), 2))
        + list(itertools.combinations(range(n), 4))
    )
    n_cols = len(even_U)
    assert n_cols == 562
    u_masks = [sum(1 << idx for idx in U) for U in even_U]

    # Fast vectorized Walsh matrix construction:
    masks_arr = np.arange(half, dtype=np.uint32)[:, None]
    um_arr = np.array(u_masks, dtype=np.uint32)[None, :]
    # Parity of popcount(mask & u_mask):
    and_bits = masks_arr & um_arr
    # Popcount for 12-bit ints using lookup table:
    pop_lut = np.array([bin(x).count("1") & 1 for x in range(1 << n)], dtype=np.int8)
    par = pop_lut[and_bits]
    W = np.where(par == 0, 1.0, -1.0) / 16.0  # shape (2048, 562)

    # Exact bounds on A_even(S) = W @ z:
    # 1. All 2048 pairs: -(1 - |D(S)|) <= (W @ z)[S] <= (1 - |D(S)|)
    # 2. Weight-0 (mask=0): A_even(0) = +1/2!
    # 3. Weight-1 (mask = 1 << k, for k in 0..10; and k=11 is antipode of 0x7ff!):
    #    For k in 0..10: A_even(e_k) = 0 if k < v else -1/2!
    #    For k = 11: e_11 has bit 11 = 1, so its antipode is mask = (1 << 11) - 1 = 2047, where A_even(2047) = A_even(e_11) = 0 if 11 < v else -1/2!
    eq_idx = []
    eq_val = []
    ub_idx = []
    ub_val = []
    for mask in range(half):
        if mask == 0:
            eq_idx.append(0); eq_val.append(0.5)
        elif mask.bit_count() == 1:
            k = mask.bit_length() - 1
            eq_idx.append(mask); eq_val.append(0.0 if k < v else -0.5)
        elif mask == half - 1:  # antipode of e_11
            eq_idx.append(mask); eq_val.append(0.0 if 11 < v else -0.5)
        elif abs(d_vals[mask]) == 1.0:
            eq_idx.append(mask); eq_val.append(0.0)
        else:
            ub_idx.append(mask); ub_val.append(1.0 - abs(d_vals[mask]))

    A_eq = W[eq_idx, :]
    b_eq = np.array(eq_val, dtype=float)
    W_ub = W[ub_idx, :]
    b_u = np.array(ub_val, dtype=float)
    A_ub = np.vstack([W_ub, -W_ub])
    b_ub = np.concatenate([b_u, b_u])

    # Also test exact LP feasibility AND minimize L1 norm / check p_j = z_empty range!
    # Notice: for j isolated (delta_j = 0), z_empty = p_j (usually in {1, 2}, or anomalous integer!).
    # Wait: even WITHOUT constraining p_j, just test LP feasibility + exact range of p_j = z[0]!
    res_min = linprog(
        c=np.array([1.0] + [0.0] * (n_cols - 1)),
        A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
        bounds=(None, None), method="highs-ipm",
    )
    if not res_min.success:
        return {
            "name": lk["name"], "v": v, "n_lock": n_lock, "n_half": n_half, "n_zero": n_zero,
            "odd_z2": round(odd_z2, 3), "min_even_z2_parity": round(min_even_z2, 3),
            "lp_feasible": False, "status": res_min.message, "sec": round(time.time() - t0, 2),
        }
    res_max = linprog(
        c=np.array([-1.0] + [0.0] * (n_cols - 1)),
        A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
        bounds=(None, None), method="highs-ipm",
    )
    # Also check exact range of sum_{|U|=2} z_U and sum_{|U|=4} z_U!
    # Remember for j isolated: p_j + U_j + V_j = 16, U_j = -20 - 2 p_j, V_j = 36 + p_j!
    # Wait: U_j = (sum_{|T|=3, j in T} z_T) = (sum_{k != i,j} q_k) + (sum_{|U|=2} z_U)!
    # So sum_{|U|=2} z_U = -20 - 2 p_j + |Q|  AND  sum_{|U|=4} z_U = 36 + p_j - |F|!
    # Let's ALSO test feasibility WITH those 2 exact isolated-vertex moment equalities!
    m_Q = lk["n5"]
    F_cnt = len(tris)
    row_u2 = np.zeros(n_cols)
    row_u2[0] = 2.0
    row_u2[1:67] = 1.0
    row_u4 = np.zeros(n_cols)
    row_u4[0] = -1.0
    row_u4[67:] = 1.0
    A_eq2 = np.vstack([A_eq, row_u2, row_u4])
    b_eq2 = np.concatenate([b_eq, [-20.0 + m_Q, 36.0 - F_cnt]])

    res2_min = linprog(
        c=np.array([1.0] + [0.0] * (n_cols - 1)),
        A_ub=A_ub, b_ub=b_ub, A_eq=A_eq2, b_eq=b_eq2,
        bounds=(None, None), method="highs-ipm",
    )
    p_range_2 = None
    if res2_min.success:
        res2_max = linprog(
            c=np.array([-1.0] + [0.0] * (n_cols - 1)),
            A_ub=A_ub, b_ub=b_ub, A_eq=A_eq2, b_eq=b_eq2,
            bounds=(None, None), method="highs-ipm",
        )
        p_range_2 = [round(float(res2_min.fun), 5), round(float(-res2_max.fun), 5)]

    return {
        "name": lk["name"],
        "v": v,
        "n_lock": n_lock,
        "n_half": n_half,
        "n_zero": n_zero,
        "odd_z2": round(odd_z2, 3),
        "min_even_z2_parity": round(min_even_z2, 3),
        "lp_feasible_base": True,
        "p_j_range_base": [round(float(res_min.fun), 5), round(float(-res_max.fun), 5)],
        "lp_feasible_with_iso_moments": bool(res2_min.success),
        "p_j_range_iso_moments": p_range_2,
        "sec": round(time.time() - t0, 2),
    }


def main() -> None:
    links = cert7.enumerate_all_7_links()
    out = []
    print("=== Tier-5 Clean Pair Degree-4 Even Completion LP across ALL 7 Closed 2-Manifolds ===")
    for lk in links:
        r = analyze_clean_pair_aeven(lk)
        out.append(r)
        print(
            f"  {r['name']:12s} (v={r['v']:2d}): lock={r['n_lock']:3d} half={r['n_half']:4d} "
            f"odd_z2={r['odd_z2']:4.1f} min_even_z2={r['min_even_z2_parity']:5.1f} "
            f"LP_base={r.get('lp_feasible_base', False)} p_base={r.get('p_j_range_base')} "
            f"LP_iso={r.get('lp_feasible_with_iso_moments')} p_iso={r.get('p_j_range_iso_moments')} ({r['sec']}s)"
        )
    out_path = Path("projects/degree-sensitivity/work/tier5-audit/tier5_clean_pair_aeven_lp.json")
    with out_path.open("w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
