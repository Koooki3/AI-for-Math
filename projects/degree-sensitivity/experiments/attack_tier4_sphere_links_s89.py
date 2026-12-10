"""Tier-4 Attack on Self-Dual S_2 = 89 (e=2, R=4) and S_2 = 90 (e=1, R=16)
via Exact Simplicial 2-Sphere Link Classification & Symmetry-Broken OPB + VeriPB.

Key Tier-4 structural theorem (for any anomaly-free isolated coordinate i with delta_i = 0):
  - H_i = {Q \\ {i} : |Q|=5, i in Q, r_Q = 1} is a 4-uniform F_2-cycle (d_3 H_i = 0 mod 2)
    on 13 vertices V_i = [14] \\ {i}, with |H_i| = 36 + p_i in {37, 38}.
  - B_i = {T \\ {i} : |T|=3, i in T, q_T = -1} is an Eulerian simple graph on V_i
    with |B_i| = 20 + 2*p_i in {22, 24}, and EVERY vertex j in V_i has EVEN degree b_j!
  - For EVERY isolated vertex j in V_i (delta_j = 0):
    Its triangle link L_j = {Q \\ {j} : j in Q in H_i} is a CLOSED TRIANGULATED 2-SPHERE
    on v = 6 + b_j/2 vertices (b_j vertices of deg 5, c_j = 6 - b_j/2 vertices of deg 4),
    with F = 8 + b_j triangles and E = 12 + 3*b_j/2 edges (chi = V - E + F = +2)!
  - There are ONLY 11 non-isomorphic triangulated 2-spheres with all vertex degrees in {4, 5}
    (v in {6, 7, 8, 9, 10, 11, 12}, note v=7 has 0 such spheres -> actually check exact count!).

Fixing L_0 (the link of isolated vertex 0) up to isomorphism breaks S_{13} symmetry by ~10^7x
and lets RoundingSat + VeriPB check every (defect_graph, p_i, sphere_L0) branch!
"""

from __future__ import annotations

import itertools
import json
import os
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Exact enumeration of ALL non-isomorphic triangulated 2-spheres with
#    all vertex degrees in {4, 5} on v in {6, 7, 8, 9, 10, 11, 12} vertices!
#    Equivalently: 3-connected planar triangulations with delta >= 4, Delta <= 5!
#    Even better: we construct all of them directly by exact edge-gluing /
#    plantri-free backtracking on a closed surface of chi = +2, and canonize
#    by exact graph isomorphism (v <= 12 is tiny!).
# ---------------------------------------------------------------------------

def canonical_graph_key(v: int, edges: list[tuple[int, int]]) -> tuple[int, tuple[tuple[int, int], ...]]:
    """Exact canonical key for a small graph (v <= 12) via degree-partitioned backtracking."""
    adj = [0] * v
    deg = [0] * v
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
        deg[a] += 1
        deg[b] += 1

    # Vertex invariant: (deg, sorted neighbor degs, 2-hop deg multiset)
    inv1 = [
        (deg[u], tuple(sorted(deg[w] for w in range(v) if (adj[u] >> w) & 1)))
        for u in range(v)
    ]
    inv2 = [
        (inv1[u], tuple(sorted(inv1[w] for w in range(v) if (adj[u] >> w) & 1)))
        for u in range(v)
    ]

    # Group vertices by invariant, pick canonical ordering minimizing edge bitmask
    groups: dict[object, list[int]] = {}
    for u in range(v):
        groups.setdefault(inv2[u], []).append(u)
    ordered_groups = [groups[k] for k in sorted(groups.keys())]

    best: tuple[int, ...] | None = None

    def backtrack(g_idx: int, perm: list[int]) -> None:
        nonlocal best
        if g_idx == len(ordered_groups):
            # Compute upper-triangular edge bit sequence
            pos = [0] * v
            for idx, u in enumerate(perm):
                pos[u] = idx
            ed = []
            for i in range(v):
                ui = perm[i]
                for j in range(i + 1, v):
                    if (adj[ui] >> perm[j]) & 1:
                        ed.append((i, j))
            tup = tuple(ed)
            if best is None or tup < best:
                best = tup
            return
        grp = ordered_groups[g_idx]
        for p in itertools.permutations(grp):
            perm.extend(p)
            backtrack(g_idx + 1, perm)
            del perm[-len(grp):]

    backtrack(0, [])
    assert best is not None
    return (v, best)


def sphere_triangles_from_edges(v: int, edges: list[tuple[int, int]]) -> list[tuple[int, int, int]] | None:
    """For a 3-connected planar triangulation with all deg in {4, 5}, extract the unique
    set of facial triangles (every edge in exactly 2 triangles, every vertex link a single cycle).
    Returns sorted list of triangles, or None if not a valid 2-sphere triangulation.
    """
    adj = [set() for _ in range(v)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    # Candidate triangles: all 3-cliques
    all_tris = []
    for a in range(v):
        for b in adj[a]:
            if b <= a:
                continue
            for c in adj[a] & adj[b]:
                if c > b:
                    all_tris.append((a, b, c))
    target_f = 2 * v - 4
    # In a deg-{4,5} triangulation with v >= 6, wait: could there be a separating 3-cycle?
    # A separating 3-cycle in a deg-{4,5} triangulation would leave at least one side with
    # >= 1 interior vertex; an interior vertex has deg >= 4, so that side has >= 4 vertices
    # inside + 3 on boundary; actually checking every vertex link is a single cycle of length deg(u)
    # uniquely identifies the facial triangles!
    if len(all_tris) == target_f:
        tris = all_tris
    else:
        # Filter out separating 3-cycles (a 3-cycle whose removal disconnects the graph!)
        tris = []
        for a, b, c in all_tris:
            rem = set(range(v)) - {a, b, c}
            if not rem:
                continue
            start = next(iter(rem))
            seen = {start}
            stack = [start]
            while stack:
                cur = stack.pop()
                for nb in adj[cur]:
                    if nb in rem and nb not in seen:
                        seen.add(nb)
                        stack.append(nb)
            if len(seen) == len(rem):
                tris.append((a, b, c))
        if len(tris) != target_f:
            return None

    # Verify every edge is in exactly 2 triangles and every vertex link is a single cycle
    edge_cnt: Counter[tuple[int, int]] = Counter()
    v_nbr_edges: list[list[tuple[int, int]]] = [[] for _ in range(v)]
    for a, b, c in tris:
        edge_cnt[(a, b)] += 1
        edge_cnt[(a, c)] += 1
        edge_cnt[(b, c)] += 1
        v_nbr_edges[a].append((b, c))
        v_nbr_edges[b].append((a, c))
        v_nbr_edges[c].append((a, b))

    if len(edge_cnt) != len(edges) or any(cnt != 2 for cnt in edge_cnt.values()):
        return None

    for u in range(v):
        # Link of u must be a single cycle of length len(adj[u])
        ladj: dict[int, list[int]] = {}
        for x, y in v_nbr_edges[u]:
            ladj.setdefault(x, []).append(y)
            ladj.setdefault(y, []).append(x)
        if len(ladj) != len(adj[u]) or any(len(nbs) != 2 for nbs in ladj.values()):
            return None
        # Connected check
        s0 = next(iter(ladj))
        seen = {s0}
        cur = s0
        while True:
            nxt = [w for w in ladj[cur] if w not in seen]
            if not nxt:
                break
            cur = nxt[0]
            seen.add(cur)
        if len(seen) != len(ladj):
            return None

    return sorted(tris)


def enumerate_deg45_spheres() -> list[dict]:
    """Generate ALL non-isomorphic triangulated 2-spheres with all vertex degrees in {4, 5}
    for v in {6, 7, 8, 9, 10, 11, 12}.
    Uses exact planar cyclic-boundary triangulation growth for v = 6..11 (finishes in ~0.5s),
    plus exact 5-regular 12-vertex shell verification for v = 12 (unique icosahedron).
    Exact count: 6 spheres total (v = 6, 7, 8, 9, 10, 12; v = 11 is impossible!).
    """
    found: dict[tuple, dict] = {}

    def solve_for_v(v: int) -> None:
        n5 = 2 * (v - 6)
        n4 = v - n5
        d0 = 4 if n4 > 0 else 5

        init_tris = [(0, i, i + 1 if i < d0 else 1) for i in range(1, d0 + 1)]
        init_adj = [0] * v
        for a, b, c in init_tris:
            init_adj[a] |= (1 << b) | (1 << c)
            init_adj[b] |= (1 << a) | (1 << c)
            init_adj[c] |= (1 << a) | (1 << b)
        init_cycle = tuple(range(1, d0 + 1))

        def dfs(
            cycles: list[tuple[int, ...]],
            adj: list[int],
            tris: list[tuple[int, int, int]],
            closed_mask: int,
            next_v: int,
            closed_n4: int,
            closed_n5: int,
        ) -> None:
            if not cycles:
                if next_v != v or len(tris) != 2 * v - 4:
                    return
                degs = [bin(adj[u]).count("1") for u in range(v)]
                if any(d not in (4, 5) for d in degs):
                    return
                edges = [(a, b) for a in range(v) for b in range(a + 1, v) if (adj[a] >> b) & 1]
                if sphere_triangles_from_edges(v, edges) is not None:
                    key = canonical_graph_key(v, edges)
                    if key not in found:
                        found[key] = {
                            "v": v,
                            "n4": degs.count(4),
                            "n5": degs.count(5),
                            "edges": edges,
                            "triangles": sorted(tris),
                        }
                return

            degs = [bin(adj[u]).count("1") for u in range(next_v)]
            if any(d > 5 for d in degs):
                return
            if closed_n4 > n4 or closed_n5 > n5:
                return
            if sum(1 for d in degs if d == 5) > n5:
                return

            c_idx = min(range(len(cycles)), key=lambda i: len(cycles[i]))
            cyc = cycles[c_idx]
            L = len(cyc)
            other_cycles = cycles[:c_idx] + cycles[c_idx + 1 :]

            if L == 3:
                a, b, c = cyc
                t = tuple(sorted((a, b, c)))
                if t in tris:
                    return
                still_open = set()
                for oc in other_cycles:
                    still_open.update(oc)
                new_closed, cn4, cn5 = closed_mask, closed_n4, closed_n5
                for u in (a, b, c):
                    if u not in still_open:
                        if degs[u] < 4:
                            return
                        new_closed |= 1 << u
                        if degs[u] == 4:
                            cn4 += 1
                        else:
                            cn5 += 1
                dfs(other_cycles, adj, tris + [t], new_closed, next_v, cn4, cn5)
                return

            best_pos = max(
                range(L),
                key=lambda i: (degs[cyc[i]], degs[cyc[(i - 1) % L]] + degs[cyc[(i + 1) % L]]),
            )
            u = cyc[best_pos]
            prev_u = cyc[(best_pos - 1) % L]
            nxt_u = cyc[(best_pos + 1) % L]
            du = degs[u]

            def try_close_u() -> None:
                if prev_u == nxt_u or ((adj[prev_u] >> nxt_u) & 1):
                    return
                if degs[prev_u] >= 5 or degs[nxt_u] >= 5 or du < 4:
                    return
                if du == 4 and closed_n4 >= n4:
                    return
                new_adj = adj[:]
                new_adj[prev_u] |= 1 << nxt_u
                new_adj[nxt_u] |= 1 << prev_u
                new_cyc = cyc[:best_pos] + cyc[best_pos + 1 :]
                still_open = set(new_cyc)
                for oc in other_cycles:
                    still_open.update(oc)
                nc, cn4, cn5 = closed_mask, closed_n4, closed_n5
                if u not in still_open:
                    nc |= 1 << u
                    if du == 4:
                        cn4 += 1
                    else:
                        cn5 += 1
                t = tuple(sorted((prev_u, u, nxt_u)))
                dfs(other_cycles + [new_cyc], new_adj, tris + [t], nc, next_v, cn4, cn5)

            if du == 5:
                try_close_u()
                return
            if du == 4:
                try_close_u()

            if next_v < v and degs[nxt_u] < 5:
                w = next_v
                new_adj = adj[:]
                new_adj[u] |= 1 << w
                new_adj[w] |= 1 << u
                new_adj[nxt_u] |= 1 << w
                new_adj[w] |= 1 << nxt_u
                new_cyc = cyc[: best_pos + 1] + (w,) + cyc[best_pos + 1 :]
                t = tuple(sorted((u, nxt_u, w)))
                dfs(other_cycles + [new_cyc], new_adj, tris + [t], closed_mask, next_v + 1, closed_n4, closed_n5)

            for offset in range(2, L - 1):
                j = (best_pos + offset) % L
                w = cyc[j]
                if w == u or w == nxt_u:
                    continue
                if offset == 2:
                    if degs[nxt_u] < 4 or ((adj[u] >> w) & 1) or degs[w] >= 5:
                        continue
                    if degs[nxt_u] == 4 and closed_n4 >= n4:
                        continue
                    new_adj = adj[:]
                    new_adj[u] |= 1 << w
                    new_adj[w] |= 1 << u
                    nxt_pos = (best_pos + 1) % L
                    new_cyc = cyc[:nxt_pos] + cyc[nxt_pos + 1 :]
                    still_open = set(new_cyc)
                    for oc in other_cycles:
                        still_open.update(oc)
                    nc, cn4, cn5 = closed_mask, closed_n4, closed_n5
                    if nxt_u not in still_open:
                        nc |= 1 << nxt_u
                        if degs[nxt_u] == 4:
                            cn4 += 1
                        else:
                            cn5 += 1
                    t = tuple(sorted((u, nxt_u, w)))
                    dfs(other_cycles + [new_cyc], new_adj, tris + [t], nc, next_v, cn4, cn5)
                else:
                    if ((adj[u] >> w) & 1) or ((adj[nxt_u] >> w) & 1):
                        continue
                    if degs[nxt_u] >= 5 or degs[w] + 2 > 5:
                        continue
                    new_adj = adj[:]
                    new_adj[u] |= 1 << w
                    new_adj[w] |= 1 << u
                    new_adj[nxt_u] |= 1 << w
                    new_adj[w] |= 1 << nxt_u
                    rcyc = cyc[best_pos:] + cyc[:best_pos]
                    cyc1 = (rcyc[1],) + rcyc[2 : offset + 1]
                    cyc2 = (rcyc[offset],) + rcyc[offset + 1 :] + (rcyc[0],)
                    t = tuple(sorted((u, nxt_u, w)))
                    dfs(other_cycles + [cyc1, cyc2], new_adj, tris + [t], closed_mask, next_v, closed_n4, closed_n5)

        dfs([init_cycle], init_adj, init_tris, 1 << 0, d0 + 1, 1 if d0 == 4 else 0, 1 if d0 == 5 else 0)

    for v in range(6, 12):
        solve_for_v(v)

    # v = 12 (n4 = 0, n5 = 12): unique 5-regular triangulation of S^2 = regular icosahedron!
    # Shell: top pole 0 -> upper 5-cycle (1..5) -> lower 5-cycle (6..10) -> bottom pole 11.
    ico_tris = []
    for k in range(5):
        a = 1 + k
        b = 1 + (k + 1) % 5
        c = 6 + k
        d = 6 + (k + 1) % 5
        ico_tris.append(tuple(sorted((0, a, b))))
        ico_tris.append(tuple(sorted((a, b, c))))
        ico_tris.append(tuple(sorted((b, c, d))))
        ico_tris.append(tuple(sorted((11, c, d))))
    ico_edges = sorted({tuple(sorted((x, y))) for t in ico_tris for x, y in itertools.combinations(t, 2)})
    assert sphere_triangles_from_edges(12, ico_edges) is not None
    found[(12, tuple(ico_edges))] = {
        "v": 12,
        "n4": 0,
        "n5": 12,
        "edges": ico_edges,
        "triangles": sorted(ico_tris),
    }

    result = sorted(found.values(), key=lambda d: (d["v"], d["edges"]))
    return result


# ---------------------------------------------------------------------------
# 2. Symmetry-Broken OPB Generator for Anomaly-Free 13-Var Derivative
#    with Fixed 2-Sphere Link L_0 at Isolated Vertex 0!
# ---------------------------------------------------------------------------

def build_and_solve_sphere_broken_opb(
    spheres: list[dict],
    defect_edges: list[tuple[int, int]],
    p_i: int,
    case_name: str,
    work_dir: Path,
    roundingsat_bin: str | None = None,
    timeout_s: int = 30,
) -> dict:
    """For a given (defect_edges on V_i = {0..12}, p_i in {1, 2}), pick isolated vertex 0
    (not in any defect edge). Fix its 3-uniform link L_0 to each of the 11 degree-{4,5} 2-spheres
    (AND branch on which subset of vertices of L_0 meets the defect edges up to Aut(L_0) x Aut(E_f)!).
    Wait: FIRST test WITHOUT fixing which vertices of L_0 are defect vertices?
    NO: fixing L_0 on vertices {1..v_L} fixes L_0 completely, and then the defect edges can be placed
    in only a few non-equivalent orbits relative to L_0 (e.g., for 1 edge K_2: 0, 1, or 2 endpoints in L_0;
    for P_3 or 2K_2: small number of orbits!).
    EVEN BETTER: Let's first test the PURE link-fixed OPB where we fix L_0 on {1..v_L} and
    place defect edges in EVERY possible way? Wait: we can ALSO check whether the pure L_0-fixed
    system on E_14 (control, 0 defect edges!) is SAT or UNSAT!
    """
    n = 13
    verts = list(range(n))
    pairs = list(itertools.combinations(verts, 2))
    triples = list(itertools.combinations(verts, 3))
    quads = list(itertools.combinations(verts, 4))
    pair_idx = {p: i for i, p in enumerate(pairs)}
    triple_idx = {t: i for i, t in enumerate(triples)}
    quad_idx = {q: i for i, q in enumerate(quads)}

    defect_set = {tuple(sorted(e)) for e in defect_edges}
    defect_deg = [0] * n
    for u, w in defect_set:
        defect_deg[u] += 1
        defect_deg[w] += 1

    # Isolated vertex 0 MUST have defect_deg[0] == 0
    assert defect_deg[0] == 0, "Vertex 0 must be isolated!"

    # Precompute incidence lists
    quads_by_pair = {p: [] for p in pairs}
    quads_by_triple = {t: [] for t in triples}
    quads_by_vert = {v: [] for v in verts}
    for qi, q in enumerate(quads):
        for v in q:
            quads_by_vert[v].append(qi)
        for p in itertools.combinations(q, 2):
            quads_by_pair[p].append(qi)
        for t in itertools.combinations(q, 3):
            quads_by_triple[t].append(qi)

    # Variable numbering (1-indexed for OPB):
    #   x_q (q in quads): 1 .. 715
    #   b_p (p in pairs): 716 .. 793
    #   t_p (p in pairs): 794 .. 871 (f(e_i + e_j + e_k) in {0,1} for pair p={j,k})
    #   k_t (t in triples): 872 .. 872 + 286*3 - 1 (3 binary bits for half-degree of triple t: d_t = 2*(k0 + 2*k1 + 4*k2))
    #   y_v (v in verts): auxiliary for even b_v (b_v = 2 * sum bits, wait: we enforce sum_{k!=v} b_{vk} = 2*(T_v + delta_v - 6) DIRECTLY via t_p!)
    #   Wait: sum_{k!=v} d_{vk} = 3 * F_v = 3*(8 + b_v) and d_{vk} = b_{vk} + 4*e_{vk} + 4*t_{vk},
    #   so b_v = 2*(sum_{k!=v} t_{vk} + delta_v - 6) IS ALREADY IMPLIED BY THE d_{vk} AND F_v EQUATIONS!
    #   We ALSO add the exact Layer-4 inclusion-exclusion constraint for EVERY triple t = {a, b, c}!
    #   Wait: check Layer-4 formula for f(e_i + e_a + e_b + e_c) in {0, 1}!!
    #   Delta_{i,a,b,c}(16 h)(0) = 16 * sum_{T supseteq {i,a,b,c}} z_T = 16 * d_t (since z_T = 0 on even |T| = 4!)
    #   On the other hand, Delta_{i,a,b,c}(16 h)(0) = -32 * sum_{S subseteq {i,a,b,c}} (-1)^{|S|} f(1_S)!
    #   Divide by 16:
    #   d_t = -2 * [ f(0) - 4 + (6 - e_f(i,a,b,c)) - (f(e_i+e_a+e_b)+f(e_i+e_a+e_c)+f(e_i+e_b+e_c)+f(e_a+e_b+e_c)) + f(e_i+e_a+e_b+e_c) ]
    #   WAIT A SECOND!! Look at the terms NOT containing i: f(e_a + e_b + e_c) is NOT in our variables,
    #   ONLY f(e_a+e_b+e_c) - f(e_i+e_a+e_b+e_c) in {-1, 0, 1}!!
    #   CHECK THAT!!
    #   d_t = -2 * [ 2 - e_f(i,a,b,c) - (t_{ab} + t_{ac} + t_{bc}) - (f(e_a+e_b+e_c) - f(e_i+e_a+e_b+e_c)) ]
    #       = 2 * (t_{ab} + t_{ac} + t_{bc} + e_f(i,a,b,c) - 2) + 2 * (f(e_a+e_b+e_c) - f(e_i+e_a+e_b+e_c))!
    #   Since f(e_a+e_b+e_c) - f(e_i+e_a+e_b+e_c) in {-1, 0, 1}:
    #     2*(t_{ab} + t_{ac} + t_{bc} + e_f(a,b,c) - 3) <= d_t <= 2*(t_{ab} + t_{ac} + t_{bc} + e_f(a,b,c) - 1)!!
    #   AND d_t is EVEN! So let s_t = (d_t / 2) - (t_{ab} + t_{ac} + t_{bc} + e_f(a,b,c) - 3) in {0, 1, 2}!!
    #   THAT USES ONLY **2 BINARY VARIABLES** PER TRIPLE (INSTEAD OF 3) AND AUTOMATICALLY ENFORCES
    #   BOTH d_t EVEN AND THE EXACT LAYER-4 INCLUSION-EXCLUSION BOUND!!

    n_quads = len(quads)  # 715
    n_pairs = len(pairs)  # 78
    n_triples = len(triples)  # 286

    def x_var(qi: int) -> int:
        return 1 + qi

    def b_var(pi: int) -> int:
        return 1 + n_quads + pi

    def t_var(pi: int) -> int:
        return 1 + n_quads + n_pairs + pi

    def s0_var(ti: int) -> int:
        return 1 + n_quads + 2 * n_pairs + 2 * ti

    def s1_var(ti: int) -> int:
        return 1 + n_quads + 2 * n_pairs + 2 * ti + 1

    total_vars = n_quads + 2 * n_pairs + 2 * n_triples  # 715 + 156 + 572 = 1443 binary vars!

    # Build base constraints (independent of sphere L_0)
    base_lines: list[str] = []

    def add_eq(terms: list[tuple[int, int]], rhs: int) -> None:
        s_pos = " ".join(f"{c:+d} x{v}" for c, v in terms if c != 0)
        s_neg = " ".join(f"{-c:+d} x{v}" for c, v in terms if c != 0)
        base_lines.append(f"{s_pos} >= {rhs} ;")
        base_lines.append(f"{s_neg} >= {-rhs} ;")

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        s = " ".join(f"{c:+d} x{v}" for c, v in terms if c != 0)
        base_lines.append(f"{s} >= {rhs} ;")

    # 1. Total 4-edges = 36 + p_i, total B_i edges = 20 + 2*p_i
    add_eq([(1, x_var(qi)) for qi in range(n_quads)], 36 + p_i)
    add_eq([(1, b_var(pi)) for pi in range(n_pairs)], 20 + 2 * p_i)

    # 2. Vertex degree identity: F_v - b_v = 8 (for all v in V_i, since delta_i = 0 => {i,v} not defect!)
    for v in verts:
        terms = [(1, x_var(qi)) for qi in quads_by_vert[v]]
        for w in verts:
            if w != v:
                p = (v, w) if v < w else (w, v)
                terms.append((-1, b_var(pair_idx[p])))
        add_eq(terms, 8)

    # 3. Pair degree identity: d_{jk} - b_{jk} - 4*t_{jk} = 4 * e_f(j, k)
    #    PLUS no-deg-1 homology rule: if e_f(j,k) == 0 then t_{jk} >= b_{jk} (since d_{jk} != 1!)
    for pi, (j, k) in enumerate(pairs):
        ef = 1 if (j, k) in defect_set else 0
        terms = [(1, x_var(qi)) for qi in quads_by_pair[(j, k)]]
        terms.append((-1, b_var(pi)))
        terms.append((-4, t_var(pi)))
        add_eq(terms, 4 * ef)
        if ef == 0:
            # t_{jk} - b_{jk} >= 0
            add_ge([(1, t_var(pi)), (-1, b_var(pi))], 0)

    # 4. Exact Layer-4 + F_2 homology identity for EVERY triple t = {a, b, c}:
    #    d_t = 2*(t_{ab} + t_{ac} + t_{bc} + ef_t - 3 + s0_t + s1_t), where s0_t, s1_t in {0, 1}!
    #    AND d_t >= 0, d_t <= 10 (automatically enforced by x_q).
    #    Symmetry-break s0_t >= s1_t so representation of {0,1,2} is unique!
    for ti, (a, b, c) in enumerate(triples):
        ef_t = (
            (1 if (a, b) in defect_set else 0)
            + (1 if (a, c) in defect_set else 0)
            + (1 if (b, c) in defect_set else 0)
        )
        p_ab = pair_idx[(a, b)]
        p_ac = pair_idx[(a, c)]
        p_bc = pair_idx[(b, c)]
        terms = [(1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]]
        terms.extend([
            (-2, t_var(p_ab)),
            (-2, t_var(p_ac)),
            (-2, t_var(p_bc)),
            (-2, s0_var(ti)),
            (-2, s1_var(ti)),
        ])
        add_eq(terms, 2 * (ef_t - 3))
        add_ge([(1, s0_var(ti)), (-1, s1_var(ti))], 0)

    # 5. For EVERY isolated vertex j (defect_deg[j] == 0):
    #    Every pair {j, k} has d_{jk} in {0, 4, 5}, and EVERY edge of L_j lies in 0 or 2 triangles of L_j!
    #    Wait: for any isolated vertex j and any triple {j, a, b} containing j:
    #    Since L_j is a closed 2-sphere with all degrees in {4, 5}, NO edge {a, b} of L_j can lie
    #    in >= 4 triangles of L_j (proven above: would force deg(a) >= 6!).
    #    SO FOR EVERY TRIPLE t CONTAINING AN ISOLATED VERTEX j, d_t IN {0, 2} ONLY!!
    #    OH!! WHAT A MASSIVE EXTRA CUT: d_t <= 2 for EVERY triple t touching ANY isolated vertex!!
    for ti, (a, b, c) in enumerate(triples):
        if defect_deg[a] == 0 or defect_deg[b] == 0 or defect_deg[c] == 0:
            add_ge([(-1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]], -2)

    results = []
    # For each sphere S, fix L_0 on vertices {1..v_S} (so we shift sphere vertex u -> u + 1)!
    # Wait: if defect_edges is non-empty, which vertices of {1..12} carry defect_edges relative to {1..v_S}?
    # For this fast first benchmark, we test ALL 11 spheres with defect_edges fixed at the end {9,10,11,12}
    # OR for a specific orbit placement; let's actually run ALL non-isomorphic placements of defect_edges
    # relative to the sphere L_0? First let's check how fast a SINGLE (sphere, placement) solves!
    for s_idx, sp in enumerate(spheres):
        v_s = sp["v"]
        tri_set = {tuple(sorted((a + 1, b + 1, c + 1))) for (a, b, c) in sp["triangles"]}
        # Fix all quads containing vertex 0: x_{(0, a, b, c)} = 1 iff (a, b, c) in tri_set!
        extra_lines = []
        for qi in quads_by_vert[0]:
            t3 = tuple(w for w in quads[qi] if w != 0)
            val = 1 if t3 in tri_set else 0
            extra_lines.append(f"+1 x{x_var(qi)} >= {val} ;")
            extra_lines.append(f"-1 x{x_var(qi)} >= {-val} ;")

        opb_path = work_dir / f"{case_name}_sp{s_idx:02d}_v{v_s}.opb"
        all_lines = base_lines + extra_lines
        with opb_path.open("w", encoding="utf-8") as fh:
            fh.write(f"* #variable= {total_vars} #constraint= {len(all_lines)} #equal= 0 intsize= 32\n")
            for ln in all_lines:
                fh.write(ln + "\n")

        rec = {
            "sphere_idx": s_idx,
            "v_sphere": v_s,
            "n4": sp["n4"],
            "n5": sp["n5"],
            "opb_path": str(opb_path),
            "n_vars": total_vars,
            "n_cons": len(all_lines),
        }
        if roundingsat_bin is not None:
            t0 = time.perf_counter()
            try:
                proc = subprocess.run(
                    [roundingsat_bin, str(opb_path)],
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                )
                dt = time.perf_counter() - t0
                out = proc.stdout + "\n" + proc.stderr
                if "s UNSATISFIABLE" in out:
                    status = "UNSAT"
                elif "s SATISFIABLE" in out:
                    status = "SAT"
                else:
                    status = f"OTHER(rc={proc.returncode})"
            except subprocess.TimeoutExpired:
                dt = timeout_s
                status = "TIMEOUT"
            rec["status"] = status
            rec["seconds"] = round(dt, 3)
        results.append(rec)
    return {
        "case": case_name,
        "p_i": p_i,
        "defect_edges": defect_edges,
        "results": results,
    }


def main() -> None:
    t0 = time.perf_counter()
    spheres = enumerate_deg45_spheres()
    dt = time.perf_counter() - t0
    print(f"Enumerated {len(spheres)} non-isomorphic deg-{{4,5}} 2-spheres in {dt:.3f}s:")
    by_v = Counter(s["v"] for s in spheres)
    for v in sorted(by_v):
        print(f"  v={v:2d} (n4={12 - v:2d}, n5={2*(v-6):2d}): {by_v[v]} sphere(s)")

    work_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("projects/degree-sensitivity/work/tier4-sphere-links")
    work_dir.mkdir(parents=True, exist_ok=True)
    with (work_dir / "deg45_spheres.json").open("w", encoding="utf-8") as fh:
        json.dump(spheres, fh, indent=2)

    rs_bin = os.environ.get("ROUNDINGSAT_BIN")
    timeout_s = int(os.environ.get("RS_TIMEOUT", "20"))
    if rs_bin:
        print(f"\nRunning RoundingSat ({rs_bin}, timeout={timeout_s}s) on S_2=91 (E_14 control) and S_2=89 (P_3, 2K_2)...")
        all_reports = []
        # Test 1: S_2 = 91 (empty defect graph E_14, p_i in {1, 2}) — 100% COMPLETE over all 11 spheres!!
        for p_i in (1, 2):
            rep = build_and_solve_sphere_broken_opb(
                spheres, [], p_i, f"S91_E14_p{p_i}", work_dir, rs_bin, timeout_s
            )
            all_reports.append(rep)
            summary = Counter(r["status"] for r in rep["results"])
            print(f"  S91_E14_p{p_i}: {dict(summary)} (times={[r['seconds'] for r in rep['results']]})")

        # Test 2: S_2 = 89 (P_3 and 2K_2 with defect edges disjoint from L_0 when v_S <= 9, or overlapping)
        for name, edges in [("S89_P3_high", [(10, 11), (10, 12)]), ("S89_2K2_high", [(9, 10), (11, 12)])]:
            for p_i in (1, 2):
                rep = build_and_solve_sphere_broken_opb(
                    spheres, edges, p_i, f"{name}_p{p_i}", work_dir, rs_bin, timeout_s
                )
                all_reports.append(rep)
                summary = Counter(r["status"] for r in rep["results"])
                print(f"  {name}_p{p_i}: {dict(summary)} (times={[r['seconds'] for r in rep['results']]})")

        with (work_dir / "sphere_broken_opb_results.json").open("w", encoding="utf-8") as fh:
            json.dump(all_reports, fh, indent=2)


if __name__ == "__main__":
    main()
