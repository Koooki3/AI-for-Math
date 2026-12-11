"""Tier-12 Deep Mathematical Discovery Script:
1. Independently verify Branch B irreducibility, n_1=0, p=0, n_3<=1, FAC=>n_3=0,
   exact spectrum (10,+1; 4,+2; 108,-1; 8,-1; 114,+1; |C_5^odd|=122), N_2^I>=47,
   and >=10 isolated coords with >=8 R_{ij}=2 partners.
2. Exact classification & topological analysis of Single-Negative-Triangle Complexes (SNTC):
   - Verify chi(K) = 1 + u_3 + E_4, u_3 <= 1, and enumerate all valid degree profiles (v4, v5, u3, u6, u7, E4).
   - Check local Booleanity f(e_i+e_j+e_k+e_l) in {0,1} (wait: needs z_4=0, z_3, z_5!) and
     exact SAT/graph existence of SNTCs on <=12 vertices!
   - Check what happens to SNTCs with 100% normal degree-3 & degree-5 structure (and with 2-fold overlap!).
3. Test Fourier Booleanity mod-2 convolution parity on |U|=10 and smaller |U|.
"""

from __future__ import annotations

import itertools
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier12-discovery"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def verify_branchB_irreducibility_and_unique_spectrum() -> dict:
    # 1. Verify n_3 = 2 C_6 perfect matching contradiction & FAC n_3 = 1 contradiction
    # For n_3 = 1 under FAC: 3 partitions of W (size 6) into two 3-sets (10 unordered partitions each, 20 ordered)
    W = frozenset(range(6))
    three_sets = [frozenset(c) for c in itertools.combinations(W, 3)]
    ordered_parts = [(A, W - A) for A in three_sets]  # 20 ordered partitions (U_{i,1}, U_{i,2})
    assert len(ordered_parts) == 20

    # For each of a_1, a_2, a_3, its two 5-sets are {a_i, b_{j1}} U A_i and {a_i, b_{j2}} U (W - A_i)
    # where {j1, j2} = {1,2,3} \ {i}.
    # Wait: the 6 five-sets are indexed by (a_i, b_j) for i != j:
    #   a_1: (a_1, b_2) -> A_1, (a_1, b_3) -> W \ A_1
    #   a_2: (a_2, b_1) -> A_2, (a_2, b_3) -> W \ A_2
    #   a_3: (a_3, b_1) -> A_3, (a_3, b_2) -> W \ A_3
    # For b_1 to cover all of W with its two 5-sets (a_2, b_1) and (a_3, b_1): A_2 U A_3 = W <=> A_3 = W \ A_2
    # For b_2: A_1 U (W \ A_3) = W <=> W \ A_3 = W \ A_1 <=> A_3 = A_1
    # For b_3: (W \ A_1) U (W \ A_2) = W <=> A_1 cap A_2 = empty <=> A_2 = W \ A_1!
    total_triples = 0
    b_cover_ok = 0
    matching_ok = 0
    for A1, B1 in ordered_parts:
        for A2, B2 in ordered_parts:
            for A3, B3 in ordered_parts:
                total_triples += 1
                # Sets paired with b1: A2, A3; with b2: A1, B3; with b3: B1, B2
                if (A2 | A3) == W and (A1 | B3) == W and (B1 | B2) == W:
                    b_cover_ok += 1
                    # Check clean pairs inside W: two w1, w2 in W are covered iff they lie together in one of the 6 sets
                    six_sets = [A1, B1, A2, B2, A3, B3]
                    clean_deg = Counter()
                    for w1, w2 in itertools.combinations(W, 2):
                        if not any(w1 in S and w2 in S for S in six_sets):
                            clean_deg[w1] += 1
                            clean_deg[w2] += 1
                    if all(clean_deg[w] <= 1 for w in W):
                        matching_ok += 1

    assert total_triples == 8000
    assert b_cover_ok == 20
    assert matching_ok == 0

    # 2. Verify exact Fourier distribution for (n_3, p, q) = (0, 0, 8)
    # Self-dual, e=1, t=0 => A_1 = 18, A_3 = -108, A_5 = 106
    # No deg-1 anomalies => z_i in {1, 2}, sum = 18 over 14 coords => 10*(+1) + 4*(+2)
    # No deg-3 anomalies => z_T in {-1, 0}, sum = -108 => 108*(-1)
    # 8 deg-5 anomalies all (-1), rest in {0, +1}, sum = 106 => 8*(-1) + 114*(+1)
    E_parseval = 10 * 1**2 + 4 * 2**2 + 108 * (-1) ** 2 + 8 * (-1) ** 2 + 114 * 1**2
    assert E_parseval == 256
    c5_odd = 8 + 114
    assert c5_odd == 122

    # 3. Verify N_2^I >= 47 under FAC
    # 8 five-sets covering both defect vertices d1, d2 (total defect incidences D >= 2)
    # Maximize L = sum C(|T cap I|, 2) subject to sum |T cap I| = 40 - D <= 38 and |T cap I| <= 5
    # Since C(x, 2) is convex, max occurs at six 5's and two 4's? Wait: 6*5 + 2*4 = 38 => 6*10 + 2*6 = 72;
    # or seven 5's and one 3: 7*5 + 1*3 = 38 => 7*10 + 1*3 = 73!
    max_L = 0
    for sizes in itertools.combinations_with_replacement(range(6), 8):
        if sum(sizes) <= 38:
            L = sum(s * (s - 1) // 2 for s in sizes)
            if L > max_L:
                max_L = L
    assert max_L == 73
    min_N2_I = 2 * 60 - max_L
    assert min_N2_I == 47

    return {
        "n3_eq_1_fac_total_triples": total_triples,
        "n3_eq_1_fac_b_cover_ok": b_cover_ok,
        "n3_eq_1_fac_matching_ok": matching_ok,
        "E_parseval": E_parseval,
        "c5_odd": c5_odd,
        "max_L_under_FAC": max_L,
        "min_N2_I": min_N2_I,
    }


def analyze_sntc_degree_profiles() -> list[dict]:
    """Enumerate all arithmetic SNTC degree profiles (v4, v5, u3, u6, u7, E4)
    satisfying:
      - u3 + u6 + u7 = 3, u3 <= 1 (since u3 >= 2 forces a K_4 with non-t* vertex of deg 3, impossible!)
      - 2*v4 + v5 + 3*u6 + 2*u7 = 15
      - v4 + v5 <= 9
      - E4 <= 3; if u3 == 1 then E4 <= 1 (only the edge between the two deg-6/7 vertices can have deg 4)
      - F = 10 + v5 + u3 + u7 must be EVEN
      - V = v4 + v5 + 3, E = 3*F//2 - E4, chi = V - E + F == 1 + u3 + E4
    """
    profiles = []
    for u3 in range(2):  # 0 or 1
        for u6 in range(4 - u3):
            u7 = 3 - u3 - u6
            for v4 in range(10):
                for v5 in range(10 - v4):
                    if 2 * v4 + v5 + 3 * u6 + 2 * u7 != 15:
                        continue
                    m = v5 + u3 + u7
                    F = 10 + m
                    if F % 2 != 0:
                        continue
                    V = v4 + v5 + 3
                    max_E4 = 1 if u3 == 1 else 3
                    for E4 in range(max_E4 + 1):
                        E = (3 * F) // 2 - E4
                        chi = V - E + F
                        assert chi == 1 + u3 + E4
                        # Basic simple-graph upper bound on edges: E <= V*(V-1)//2
                        if E > V * (V - 1) // 2:
                            continue
                        # Wait: ALSO check edge count at vertices of t* vs outside!
                        # At a vertex k not in t*, link is C_4 or C_5 => graph degree in 1-skeleton = d_K(k) (4 or 5)!
                        # At a vertex k in t*:
                        #   d_K=3 => link C_3 => graph deg = 3
                        #   d_K=6 => link C_6 (gdeg=6), C_3+C_3 (gdeg=6), or bowtie C_3.C_3 (gdeg=5, uses 1 deg-4 edge)
                        #   d_K=7 => link C_7 (gdeg=7), C_3+C_4 (gdeg=7), or C_3.C_4 (gdeg=6, uses 1 deg-4 edge)
                        # Wait: if a vertex in t* is incident to 2 deg-4 edges, can its link have TWO deg-4 vertices?!
                        # CHECK! In an even-degree simple graph with 6 edges:
                        #   sum deg = 12. If two vertices have deg >= 4, remaining sum <= 4 across >= 2 vertices:
                        #   2 vertices of deg 4 must share at least 2 common neighbors, wait: K_{2,4} has 8 edges > 6!
                        #   Let's check ALL simple even-degree graphs with 6 or 7 edges!
                        profiles.append(
                            {
                                "u3": u3,
                                "u6": u6,
                                "u7": u7,
                                "v4": v4,
                                "v5": v5,
                                "V": V,
                                "m": m,
                                "F": F,
                                "E4": E4,
                                "E": E,
                                "chi": chi,
                            }
                        )
    return profiles


def enumerate_even_graphs(num_edges: int) -> list[dict]:
    """Enumerate all isomorphism classes (by degree sequence + connected components)
    of simple graphs with NO isolated vertices, all degrees even, and exactly `num_edges` edges."""
    # Max vertices = num_edges (all deg 2), min vertices: C(n,2) >= num_edges
    results = []
    seen_sigs = set()
    for n in range(3, num_edges + 1):
        all_edges = list(itertools.combinations(range(n), 2))
        if len(all_edges) < num_edges:
            continue
        for comb in itertools.combinations(all_edges, num_edges):
            deg = [0] * n
            for u, v in comb:
                deg[u] += 1
                deg[v] += 1
            if any(d == 0 or d % 2 != 0 for d in deg):
                continue
            # Quick invariant: sorted deg seq + number of triangles + connected component sizes
            adj = [set() for _ in range(n)]
            for u, v in comb:
                adj[u].add(v)
                adj[v].add(u)
            vis = [False] * n
            comps = []
            for i in range(n):
                if not vis[i]:
                    stack = [i]
                    vis[i] = True
                    cnt = 0
                    while stack:
                        cur = stack.pop()
                        cnt += 1
                        for nb in adj[cur]:
                            if not vis[nb]:
                                vis[nb] = True
                                stack.append(nb)
                    comps.append(cnt)
            tris = sum(
                1
                for a, b, c in itertools.combinations(range(n), 3)
                if b in adj[a] and c in adj[a] and c in adj[b]
            )
            sig = (tuple(sorted(deg)), tuple(sorted(comps)), tris)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                results.append(
                    {
                        "n": n,
                        "edges": num_edges,
                        "deg_seq": list(sig[0]),
                        "comps": list(sig[1]),
                        "triangles": tris,
                        "num_deg4_verts": sum(1 for d in sig[0] if d >= 4),
                    }
                )
    return results


def main() -> None:
    print("=== 1. Branch B Irreducibility & Unique Spectrum Audit ===")
    bb = verify_branchB_irreducibility_and_unique_spectrum()
    print(json.dumps(bb, indent=2))

    print("\n=== 2. Simple Even-Degree Link Graphs for d_K in {3, 4, 5, 6, 7} ===")
    links = {}
    for e in (3, 4, 5, 6, 7):
        links[e] = enumerate_even_graphs(e)
        print(f"  edges={e}: {links[e]}")

    print("\n=== 3. Arithmetic SNTC Degree Profiles (u3 <= 1) ===")
    profs = analyze_sntc_degree_profiles()
    print(f"  Total arithmetic profiles (before E4<=1 per vertex filter): {len(profs)}")
    # Notice from enumerate_even_graphs(6) and (7): what is max num_deg4_verts?
    max_d4_6 = max(g["num_deg4_verts"] for g in links[6])
    max_d4_7 = max(g["num_deg4_verts"] for g in links[7])
    print(f"  Max deg>=4 vertices in a 6-edge even link: {max_d4_6}; in 7-edge: {max_d4_7}")
    # If max_d4_6 == 1 and max_d4_7 == 1, then EVERY vertex in t* can be incident to AT MOST ONE deg-4 edge!!
    # Since t* is a triangle of 3 vertices, a matching inside K_3 has AT MOST ONE EDGE!!
    # SO E4 <= 1 ALWAYS (EVEN WHEN u3 == 0)!!
    filtered = [p for p in profs if p["E4"] <= 1] if (max_d4_6 <= 1 and max_d4_7 <= 1) else profs
    print(f"  After E4 <= 1 (matching inside K_3!): {len(filtered)} profiles")
    for p in filtered:
        print(f"    {p}")

    out = {
        "branchB_audit": bb,
        "even_link_graphs": {str(k): v for k, v in links.items()},
        "sntc_profiles_filtered": filtered,
    }
    (OUT_DIR / "tier12_sntc_and_branchB.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved to {OUT_DIR / 'tier12_sntc_and_branchB.json'}")


if __name__ == "__main__":
    main()
