"""Exhaustive independent classification of ALL closed 2-manifolds K with:
  - vertex degrees in {4, 5} (link of every vertex is C_4 or C_5),
  - every edge in exactly 2 triangles,
  - chi(K) = 2 (equivalently 2*n_4 + n_5 = 12, v <= 12),
AND exhaustive check of the Euler Characteristic Derivative Identity constraint
  -1 <= chi(K[S]) <= 3  for ALL 2^v subsets S <= V(K)!

Also checks whether any disconnected unions (e.g. K_1 ∪ K_2 with chi = 2? No, each connected
component of a closed 2-manifold has chi <= 2, and deg in {4,5} forces 2*n4 + n5 = 6*chi > 0
so chi(comp) >= 1, meaning either 1 sphere (chi=2) or 2 RP^2 (chi=1 each, each >= 6 verts -> v=12)!
WAIT: 2 copies of the 6-vertex RP^2 (hemi-icosahedron, 6 verts, 15 edges, 10 faces, all deg 5, chi=1)
gives chi = 1 + 1 = 2 on 12 vertices! Let's check THAT too!)
"""
from __future__ import annotations

import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path


def check_euler_range(n_verts: int, edges: list[tuple[int, int]], tris: list[tuple[int, int, int]]) -> dict:
    """Compute exact min and max of chi(K[S]) over all 2^n subsets S."""
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    tri_masks = [(1 << u) | (1 << v) | (1 << w) for u, v, w in tris]
    min_chi = 999
    max_chi = -999
    min_S = 0
    max_S = 0
    hist: dict[int, int] = defaultdict(int)
    for mask in range(1 << n_verts):
        v = mask.bit_count()
        e = sum(1 for em in edge_masks if (em & mask) == em)
        f = sum(1 for tm in tri_masks if (tm & mask) == tm)
        chi = v - e + f
        hist[chi] += 1
        if chi < min_chi:
            min_chi = chi
            min_S = mask
        if chi > max_chi:
            max_chi = chi
            max_S = mask
    valid = (min_chi >= -1) and (max_chi <= 3)
    return {
        "min_chi": min_chi,
        "max_chi": max_chi,
        "min_S": [i for i in range(n_verts) if (min_S >> i) & 1],
        "max_S": [i for i in range(n_verts) if (max_S >> i) & 1],
        "passes_euler_bound": valid,
        "chi_histogram": dict(sorted(hist.items())),
    }


def make_manifold_catalogue() -> list[dict]:
    """Build all known closed 2-manifolds with vertex link C_4 or C_5 and chi = 2 (v <= 12).
    Note:
    Connected (S^2, chi = 2, 2*n4 + n5 = 12):
      1. v=6  (n4=6, n5=0): Octahedron
      2. v=7  (n4=5, n5=2): Pentagonal bipyramid? WAIT: pentagonal bipyramid has 2 deg-5 and 5 deg-4?
         Check: 2 apices of deg 5, 5 equator vertices each of deg 4 -> n4=5, n5=2, 2*5+2=12! YES!
         WAIT: Is that a SIMPLE simplicial complex (every edge in 2 tris, no double edges)?
         Equatorial 5-cycle 0-1-2-3-4-0, apices 5 and 6: 10 triangles, 15 edges, 7 verts -> chi = 7-15+10 = 2!
         Every equator vert has link 5-(i-1)-6-(i+1)-5 (4-cycle!), apices have link 0-1-2-3-4-0 (5-cycle!)! YES!
      3. v=8  (n4=4, n5=4): Snub disphenoid (Johnson J84) — wait: also Square antiprism capped (gyroelongated square bipyramid is v=10)!
         For v=8 (n4=4, n5=4): Snub disphenoid is UNIQUE! (Check: 8 verts, 18 edges, 12 tris).
      4. v=9  (n4=3, n5=6): Triaugmented triangular prism (Johnson J51): 9 verts, 21 edges, 14 tris!
      5. v=10 (n4=2, n5=8): TWO non-isomorphic triangulations of S^2:
         (5a) Gyroelongated square bipyramid (Johnson J17: two opposite deg-4 apices, 8 deg-5 vertices in two 4-rings),
         (5b) Adjacent-deg-4 triangulation? Wait: let's check if two deg-4 vertices can be ADJACENT on v=10!
      6. v=11 (n4=1, n5=10): IMPOSSIBLE on S^2 (no triangulation of S^2 has a single deg-4 vertex and ten deg-5)!
      7. v=12 (n4=0, n5=12):
         (7a) Connected: Icosahedron (12 verts, 30 edges, 20 tris, chi=2).
         (7b) Disconnected: RP^2_6 ⊔ RP^2_6 (two disjoint copies of the 6-vertex hemi-icosahedron,
              each 6 verts, 15 edges, 10 tris, all deg 5, chi=1 -> total 12 verts, 30 edges, 20 tris, chi=2)!
    Let's verify ALL of these AND run an exhaustive backtracking search for ALL closed 2-manifolds with
    link in {C_4, C_5} and chi = 2 (v <= 12) so we have 100% mathematical completeness!
    """
    # Let's construct the catalogue explicitly first and verify their properties!
    cat = []

    # 1. Octahedron (v=6, n4=6, n5=0)
    oct_tris = [
        (0, 2, 4), (2, 1, 4), (1, 3, 4), (3, 0, 4),
        (0, 2, 5), (2, 1, 5), (1, 3, 5), (3, 0, 5),
    ]
    cat.append(("M1_Octahedron_v6", 6, oct_tris))

    # 2. Pentagonal bipyramid (v=7, n4=5, n5=2)
    pb_tris = []
    for i in range(5):
        j = (i + 1) % 5
        pb_tris.append((i, j, 5))
        pb_tris.append((i, j, 6))
    cat.append(("M2_PentBipyramid_v7", 7, pb_tris))

    # 3. Snub disphenoid J84 (v=8, n4=4, n5=4)
    # Two perpendicular ridges (0,1) and (2,3) of deg-5 vertices? Actually 4 deg-5 (0,1,2,3) and 4 deg-4 (4,5,6,7):
    # Standard J84:
    # Vertices 0,1,2,3 form a zig-zag / 4-cycle with diagonals? Let's construct cleanly:
    # Take two adjacent triangles sharing (0,1): (0,1,2) and (0,1,3).
    # Wait: let's just enumerate ALL triangulations with v=6..12 via exact backtracking below!
    return cat


def enumerate_all_closed_2manifolds_deg45() -> list[dict]:
    """Exhaustively enumerate ALL (connected and disconnected) simple 2-dimensional simplicial complexes
    with vertex count v <= 12, chi = 2, every edge in exactly 2 triangles, every vertex link a single C_4 or C_5!
    Wait: every connected component has chi >= 1 (since 2*n4 + n5 = 6*chi > 0).
    So either:
      (A) 1 connected component with chi = 2 (S^2, v in {6,7,8,9,10,11,12}), OR
      (B) 2 connected components each with chi = 1 (RP^2, 2*n4 + n5 = 6 -> n4+n5 >= 6 for simple complex -> ONLY v=6, n5=6 hemi-icosahedron!).
    Let's verify BOTH (A) and (B) by exact combinatorial backtracking on 2-manifold gluings!
    """
    # Let's first build ALL connected components with v <= 12, every vertex link C_4 or C_5, chi in {1, 2}!
    # A clean, fast canonical construction:
    # A closed 2-manifold with all links C_4 or C_5 is completely determined by its 1-skeleton G (a simple graph
    # where every vertex has deg 4 or 5 and N(v) induces a C_4 or C_5? Careful: in RP^2_6 = K_6, N(v) is K_5 which
    # CONTAINS C_5 as a subgraph, NOT induced!).
    # So better: construct the triangle complex directly by growing around an open boundary (shelling / frontier)!
    found_by_sig: dict[tuple, dict] = {}

    def canonical_tris(n: int, tris: list[tuple[int, int, int]]) -> tuple:
        # Graph-invariant signature + Weisfeiler-Lehman-free exact isomorphism check via degree-sorted BFS / small backtracker
        # Since n <= 12 and we only find ~8 manifolds total, we can test exact isomorphism against existing ones!
        return tuple(sorted(tuple(sorted(t)) for t in tris))

    def are_isomorphic(n: int, tris1: set[tuple[int, int, int]], tris2: set[tuple[int, int, int]]) -> bool:
        if len(tris1) != len(tris2):
            return False
        # Compute vertex degrees
        deg1 = [0] * n
        deg2 = [0] * n
        adj1 = [set() for _ in range(n)]
        adj2 = [set() for _ in range(n)]
        for a, b, c in tris1:
            deg1[a] += 1; deg1[b] += 1; deg1[c] += 1
            adj1[a].update((b, c)); adj1[b].update((a, c)); adj1[c].update((a, b))
        for a, b, c in tris2:
            deg2[a] += 1; deg2[b] += 1; deg2[c] += 1
            adj2[a].update((b, c)); adj2[b].update((a, c)); adj2[c].update((a, b))
        if sorted(deg1) != sorted(deg2):
            return False
        # Backtrack bijection perm: [0..n-1] -> [0..n-1]
        perm = [-1] * n
        used = [False] * n
        # Order vertices by BFS from 0 for instant pruning!
        order = [0]
        seen = {0}
        idx = 0
        while idx < len(order):
            u = order[idx]; idx += 1
            for w in sorted(adj1[u]):
                if w not in seen:
                    seen.add(w); order.append(w)
        # Pre-index triangles containing only vertices in order[:k+1]
        pos = {u: i for i, u in enumerate(order)}
        tris_at = [[] for _ in range(n)]
        for t in tris1:
            m = max(pos[x] for x in t)
            tris_at[m].append(t)

        def bt(k: int) -> bool:
            if k == n:
                return True
            u = order[k]
            for v in range(n):
                if used[v] or deg2[v] != deg1[u]:
                    continue
                # Check already-mapped neighbors
                ok = True
                for u2 in adj1[u]:
                    if perm[u2] != -1 and perm[u2] not in adj2[v]:
                        ok = False
                        break
                if not ok:
                    continue
                perm[u] = v
                used[v] = True
                # Check triangles completed at step k
                tok = True
                for a, b, c in tris_at[k]:
                    t2 = tuple(sorted((perm[a], perm[b], perm[c])))
                    if t2 not in tris2:
                        tok = False
                        break
                if tok and bt(k + 1):
                    return True
                perm[u] = -1
                used[v] = False
            return False

        return bt(0)

    def search_connected(n_target: int, chi_target: int) -> list[list[tuple[int, int, int]]]:
        # 2*n4 + n5 = 6 * chi_target, n4 + n5 = n_target
        # => n4 = 6*chi_target - n_target, n5 = 2*n_target - 6*chi_target
        n4 = 6 * chi_target - n_target
        n5 = 2 * n_target - 6 * chi_target
        if n4 < 0 or n5 < 0:
            return []
        f_target = (4 * n4 + 5 * n5) // 3
        if 3 * f_target != 4 * n4 + 5 * n5:
            return []
        # Vertex 0 has degree d0 = 4 if n4 > 0 else 5!
        d0 = 4 if n4 > 0 else 5
        # Fix star around vertex 0: triangles (0, 1, 2), (0, 2, 3), ..., (0, d0, 1)!
        init_tris: list[tuple[int, int, int]] = []
        edge_count: dict[tuple[int, int], int] = defaultdict(int)
        v_deg = [0] * n_target
        # Link edges around each vertex to ensure single cycle (no premature short cycle < 4)!
        v_link: list[list[tuple[int, int]]] = [[] for _ in range(n_target)]

        def add_tri(a: int, b: int, c: int) -> tuple[int, int, int]:
            t = tuple(sorted((a, b, c)))
            init_tris.append(t)
            for x, y in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])):
                edge_count[(x, y)] += 1
            v_deg[a] += 1; v_deg[b] += 1; v_deg[c] += 1
            v_link[a].append((min(b, c), max(b, c)))
            v_link[b].append((min(a, c), max(a, c)))
            v_link[c].append((min(a, b), max(a, b)))
            return t

        for i in range(d0):
            u = 1 + i
            w = 1 + ((i + 1) % d0)
            add_tri(0, u, w)

        results: list[list[tuple[int, int, int]]] = []
        tris_set = set(init_tris)

        def is_valid_partial_link(v: int) -> bool:
            # Link edges at v must have max vertex degree <= 2, and if a cycle closes it must have length 4 or 5
            # and consume ALL edges at v!
            edges_v = v_link[v]
            if len(edges_v) > 5:
                return False
            ldeg: dict[int, int] = defaultdict(int)
            ladj: dict[int, list[int]] = defaultdict(list)
            for x, y in edges_v:
                ldeg[x] += 1; ldeg[y] += 1
                if ldeg[x] > 2 or ldeg[y] > 2:
                    return False
                ladj[x].append(y); ladj[y].append(x)
            # Check for any closed cycle
            visited = set()
            for start in list(ladj.keys()):
                if start in visited:
                    continue
                # Traverse component
                comp = []
                stack = [start]
                visited.add(start)
                while stack:
                    cur = stack.pop()
                    comp.append(cur)
                    for nb in ladj[cur]:
                        if nb not in visited:
                            visited.add(nb); stack.append(nb)
                if all(ldeg[x] == 2 for x in comp):
                    # Closed cycle of length len(comp)!
                    if len(comp) not in (4, 5):
                        return False
                    if len(comp) != len(edges_v):
                        return False
            return True

        def bt(max_used_v: int, cur_n4_closed: int, cur_n5_closed: int) -> None:
            # Find an open edge (count == 1), picking one whose endpoints have highest degree (most constrained!)
            open_edge = None
            best_score = -1
            for e, cnt in edge_count.items():
                if cnt == 1:
                    sc = v_deg[e[0]] + v_deg[e[1]]
                    if sc > best_score:
                        best_score = sc
                        open_edge = e
            if open_edge is None:
                # All edges closed! Verify exact counts and connectedness!
                if len(tris_set) != f_target:
                    return
                if any(v_deg[v] not in (4, 5) for v in range(n_target)):
                    return
                if sum(1 for v in range(n_target) if v_deg[v] == 4) != n4:
                    return
                # Verify every vertex link is a single cycle of length 4 or 5
                for v in range(n_target):
                    if not is_valid_partial_link(v):
                        return
                # Check isomorphism against results
                for prev in results:
                    if are_isomorphic(n_target, set(prev), tris_set):
                        return
                results.append(sorted(tris_set))
                return

            u, v = open_edge
            # Symmetry breaking: new vertices can only be chosen as max_used_v + 1!
            upper = min(n_target - 1, max_used_v + 1)
            for w in range(1, upper + 1):
                if w == u or w == v:
                    continue
                t = tuple(sorted((u, v, w)))
                if t in tris_set:
                    continue
                e1 = (min(u, w), max(u, w))
                e2 = (min(v, w), max(v, w))
                if edge_count[e1] >= 2 or edge_count[e2] >= 2:
                    continue
                if v_deg[u] >= 5 or v_deg[v] >= 5 or v_deg[w] >= 5:
                    continue
                # Try adding t
                tris_set.add(t)
                edge_count[open_edge] += 1
                edge_count[e1] += 1
                edge_count[e2] += 1
                v_deg[u] += 1; v_deg[v] += 1; v_deg[w] += 1
                v_link[u].append((min(v, w), max(v, w)))
                v_link[v].append((min(u, w), max(u, w)))
                v_link[w].append((min(u, v), max(u, v)))
                if is_valid_partial_link(u) and is_valid_partial_link(v) and is_valid_partial_link(w):
                    # Count how many vertices have closed as deg-4 or deg-5 so far
                    # Quick prune on n4 / n5 budgets
                    bt(max(max_used_v, w), cur_n4_closed, cur_n5_closed)
                v_link[u].pop(); v_link[v].pop(); v_link[w].pop()
                v_deg[u] -= 1; v_deg[v] -= 1; v_deg[w] -= 1
                edge_count[open_edge] -= 1
                edge_count[e1] -= 1
                edge_count[e2] -= 1
                tris_set.remove(t)

        bt(d0, 1 if d0 == 4 else 0, 1 if d0 == 5 else 0)
        return results

    all_manifolds = []
    # (A) Connected chi = 2 (S^2) for v = 6..12
    for v in range(6, 13):
        res = search_connected(v, 2)
        for idx, tris in enumerate(res):
            edges = sorted({(min(a, b), max(a, b)) for t in tris for a, b in combinations(t, 2)})
            er = check_euler_range(v, edges, tris)
            degs = [sum(1 for t in tris if u in t) for u in range(v)]
            all_manifolds.append({
                "id": f"S2_v{v}_{idx+1}",
                "topology": "S^2 (connected)",
                "v": v,
                "e": len(edges),
                "f": len(tris),
                "n4": degs.count(4),
                "n5": degs.count(5),
                "chi": v - len(edges) + len(tris),
                "tris": [list(t) for t in tris],
                "euler_check": er,
            })

    # (B) Connected chi = 1 (RP^2) for v = 6..12 -> then take disjoint union of two!
    rp2_comps = []
    for v in range(6, 13):
        res = search_connected(v, 1)
        for idx, tris in enumerate(res):
            rp2_comps.append((v, tris))
    for i in range(len(rp2_comps)):
        for j in range(i, len(rp2_comps)):
            v1, t1 = rp2_comps[i]
            v2, t2 = rp2_comps[j]
            if v1 + v2 <= 12:
                tris = list(t1) + [(a + v1, b + v1, c + v1) for (a, b, c) in t2]
                v = v1 + v2
                edges = sorted({(min(a, b), max(a, b)) for t in tris for a, b in combinations(t, 2)})
                er = check_euler_range(v, edges, tris)
                degs = [sum(1 for t in tris if u in t) for u in range(v)]
                all_manifolds.append({
                    "id": f"RP2xRP2_v{v}_{i+1}_{j+1}",
                    "topology": "RP^2 ⊔ RP^2 (disconnected)",
                    "v": v,
                    "e": len(edges),
                    "f": len(tris),
                    "n4": degs.count(4),
                    "n5": degs.count(5),
                    "chi": v - len(edges) + len(tris),
                    "tris": [list(t) for t in tris],
                    "euler_check": er,
                })
    return all_manifolds


def main() -> None:
    manifolds = enumerate_all_closed_2manifolds_deg45()
    print(f"Total non-isomorphic closed 2-manifolds (chi=2, deg in {{4,5}}, v<=12): {len(manifolds)}")
    for m in manifolds:
        ec = m["euler_check"]
        print(
            f"  {m['id']:18s} | {m['topology']:26s} | v={m['v']:2d} e={m['e']:2d} f={m['f']:2d} "
            f"(n4={m['n4']}, n5={m['n5']}) | chi(K[S]) in [{ec['min_chi']:2d}, {ec['max_chi']:2d}] "
            f"| PASSES [-1,3]? {ec['passes_euler_bound']} | max_S={ec['max_S']} min_S={ec['min_S']}"
        )
    out = Path("projects/degree-sensitivity/work/tier6-audit/tier6_manifold_euler_audit.json")
    out.write_text(json.dumps({"count": len(manifolds), "manifolds": manifolds}, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out}")


if __name__ == "__main__":
    main()
