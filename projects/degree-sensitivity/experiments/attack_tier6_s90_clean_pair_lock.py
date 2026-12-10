"""Tier-6 Track A: Non-isomorphic (Manifold K, Defect Edge {u, v}) orbit classification
and Euler-Derivative truth-table locking analysis for S_2 = 90 (K_2, isolated Clean Pair {i, j}).

Uses the exact 7 closed 2-manifolds from `work/tier6-audit/tier6_manifold_euler_audit.json`.
"""
from __future__ import annotations

import json
from itertools import combinations
from pathlib import Path


def automorphism_group_12(v_active: int, tris: list[list[int]]) -> list[tuple[int, ...]]:
    """Compute exact automorphism group of the 2-manifold K on v_active vertices
    (extended on the 12 - v_active inactive vertices by S_{12 - v_active} orbit equivalence).
    Returns all automorphisms of the active complex K on [0..v_active-1].
    """
    tris_set = {tuple(sorted(t)) for t in tris}
    deg = [0] * v_active
    adj = [set() for _ in range(v_active)]
    for a, b, c in tris_set:
        deg[a] += 1; deg[b] += 1; deg[c] += 1
        adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))
    # BFS vertex ordering for fast automorphism enumeration
    order = []
    seen = set()
    for s in range(v_active):
        if s in seen:
            continue
        order.append(s); seen.add(s)
        idx = len(order) - 1
        while idx < len(order):
            u = order[idx]; idx += 1
            for w in sorted(adj[u]):
                if w not in seen:
                    seen.add(w); order.append(w)
    pos = {u: i for i, u in enumerate(order)}
    tris_at = [[] for _ in range(v_active)]
    for t in tris_set:
        tris_at[max(pos[x] for x in t)].append(t)

    autos: list[tuple[int, ...]] = []
    perm = [-1] * v_active
    used = [False] * v_active

    def bt(k: int) -> None:
        if k == v_active:
            autos.append(tuple(perm))
            return
        u = order[k]
        for v in range(v_active):
            if used[v] or deg[v] != deg[u]:
                continue
            ok = True
            for u2 in adj[u]:
                if perm[u2] != -1 and perm[u2] not in adj[v]:
                    ok = False
                    break
            if not ok:
                continue
            perm[u] = v
            used[v] = True
            tok = True
            for a, b, c in tris_at[k]:
                if tuple(sorted((perm[a], perm[b], perm[c]))) not in tris_set:
                    tok = False
                    break
            if tok:
                bt(k + 1)
            perm[u] = -1
            used[v] = False

    bt(0)
    return autos


def classify_defect_edge_orbits(v_active: int, tris: list[list[int]]) -> dict:
    """Count exact Aut(K) x S_{12 - v_active} orbits of the single defect edge {u, v} in [0..11],
    plus count how many of the 4096 4-tuples (h00, h10, h01, h11) are completely locked (|D|=1),
    half-locked (|D|=1/2), or zero-D (D=0)!
    """
    autos = automorphism_group_12(v_active, tris)
    edges_set = {(min(a, b), max(a, b)) for t in tris for a, b in combinations(t, 2)}
    n_inact = 12 - v_active
    # Orbit types:
    # 1. Both u, v in active V(K): orbits of unordered pairs {u, v} <= [0..v_active-1] under Aut(K)
    seen_pairs: set[tuple[int, int]] = set()
    active_orbits = []
    for u, v in combinations(range(v_active), 2):
        if (u, v) in seen_pairs:
            continue
        orb = set()
        for p in autos:
            a, b = p[u], p[v]
            orb.add((min(a, b), max(a, b)))
        seen_pairs.update(orb)
        is_edge = (u, v) in edges_set
        active_orbits.append({"rep": [u, v], "kind": "active_edge" if is_edge else "active_nonedge", "orbit_size": len(orb)})

    # 2. One in active V(K), one in inactive (if n_inact >= 1): orbits of single vertices in V(K) under Aut(K)
    mixed_orbits = []
    if n_inact >= 1:
        seen_v: set[int] = set()
        for u in range(v_active):
            if u in seen_v:
                continue
            orb = {p[u] for p in autos}
            seen_v.update(orb)
            mixed_orbits.append({"rep": [u, v_active], "kind": "mixed_active_inactive", "orbit_size": len(orb) * n_inact})

    # 3. Both in inactive (if n_inact >= 2): exactly 1 orbit!
    inactive_orbits = []
    if n_inact >= 2:
        inactive_orbits.append({
            "rep": [v_active, v_active + 1],
            "kind": "both_inactive",
            "orbit_size": n_inact * (n_inact - 1) // 2,
        })

    all_orbits = active_orbits + mixed_orbits + inactive_orbits
    assert sum(o["orbit_size"] for o in all_orbits) == 66
    return {
        "aut_size": len(autos),
        "num_defect_edge_orbits": len(all_orbits),
        "active_edge_orbits": sum(1 for o in active_orbits if o["kind"] == "active_edge"),
        "active_nonedge_orbits": sum(1 for o in active_orbits if o["kind"] == "active_nonedge"),
        "mixed_orbits": len(mixed_orbits),
        "inactive_orbits": len(inactive_orbits),
        "orbits": all_orbits,
    }


def main() -> None:
    src = Path("projects/degree-sensitivity/work/tier6-audit/tier6_manifold_euler_audit.json")
    data = json.loads(src.read_text(encoding="utf-8"))
    summary = []
    total_orbits = 0
    for m in data["manifolds"]:
        orb = classify_defect_edge_orbits(m["v"], m["tris"])
        total_orbits += orb["num_defect_edge_orbits"]
        ec = m["euler_check"]
        hist = ec["chi_histogram"]
        scale = 1 << (12 - m["v"])
        locked_4tuples = (hist.get("-1", 0) + hist.get("3", 0)) * scale
        half_4tuples = (hist.get("0", 0) + hist.get("2", 0)) * scale
        zero_4tuples = hist.get("1", 0) * scale
        assert locked_4tuples + half_4tuples + zero_4tuples == 4096
        row = {
            "id": m["id"],
            "v": m["v"],
            "aut_size": orb["aut_size"],
            "defect_edge_orbits": orb["num_defect_edge_orbits"],
            "orbit_breakdown": {
                "active_edge": orb["active_edge_orbits"],
                "active_nonedge": orb["active_nonedge_orbits"],
                "mixed": orb["mixed_orbits"],
                "inactive": orb["inactive_orbits"],
            },
            "walsh4_4096_breakdown": {
                "locked_|D|=1": locked_4tuples,
                "half_|D|=1/2": half_4tuples,
                "zero_D=0": zero_4tuples,
            },
        }
        summary.append(row)
        print(
            f"  {m['id']:18s} | |Aut|={orb['aut_size']:4d} | defect-edge orbits={orb['num_defect_edge_orbits']:2d} "
            f"(E={orb['active_edge_orbits']}, NE={orb['active_nonedge_orbits']}, M={orb['mixed_orbits']}, I={orb['inactive_orbits']}) "
            f"| 4-tuples locked={locked_4tuples:4d}, |D|=1/2:{half_4tuples:4d}, D=0:{zero_4tuples:4d}"
        )
    print(f"\nTOTAL non-isomorphic (Manifold K, Defect Edge) cases for S_2=90: {total_orbits}!!")
    out = Path("projects/degree-sensitivity/work/tier6-audit/tier6_s90_clean_pair_orbits.json")
    out.write_text(json.dumps({"total_orbits": total_orbits, "manifolds": summary}, indent=2), encoding="utf-8")
    print(f"Saved -> {out}")


if __name__ == "__main__":
    main()
