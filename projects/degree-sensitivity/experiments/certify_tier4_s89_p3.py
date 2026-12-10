r"""Tier-4 Complete 189-Orbit OPB Generator for S_2 = 89, Defect Graph P_3.

Mathematical Reduction (100% Exact):
  Suppose f : {0,1}^14 -> {0,1} is a pointwise self-dual normalized (14, 5) Boolean function
  with S_2(f) = 89 (e = 2) and defect graph G_f isomorphic to P_3 (3 defect vertices, 11 isolated).
  1. By Self-Dual Slack Identity, R = 28 - 12e = 4.
  2. Since every anomalous integer Fourier coefficient contributes z(z +- 1) in {2, 6, 12, ...} != 4,
     there are EXACTLY TWO anomalous odd coefficients z_{T_1}, z_{T_2}, each with |T_k| <= 5,
     covering at most 10 coordinates. Thus >= 4 coordinates are anomaly-free.
  3. Since P_3 has only 3 defect vertices, at least 1 anomaly-free coordinate i is ISOLATED (delta_i = 0).
  4. On V_i = [14] \ {i} (13 vertices: 10 isolated + 3 in P_3), pick an isolated vertex 0 (delta_0 = 0).
     Because P_3 is triangle-free, every triple {a, b, c} subset V_i contains at least one non-defect pair
     {u, v} with d_{u,v} <= 5; combined with partial_4 C = 0 (mod 2), this forces d_{a,b,c} <= 2 for ALL
     286 triples!
  5. Consequently, the active link L_0 of vertex 0 is a closed 2-manifold with chi = +2 and all vertex
     degrees in {4, 5}: EXACTLY one of the 7 manifolds (6 triangulated 2-spheres + K_6 u K_6).
  6. Modulo Aut(L_0) x S_{12 - v_L}, the placement of P_3 on {1..12} falls into EXACTLY 189 orbits.
  Certifying all 189 OPB instances UNSAT with RoundingSat + VeriPB completely eliminates S_2 = 89, P_3!
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_tier4_sphere_links as cert7


def exact_p3_orbits_all_7(links: list[dict]) -> list[dict]:
    """Compute 100% exact P_3 orbit representatives across ALL 7 links (including exact A_5^2 wr Z_2 on K_6 u K_6)."""
    orbits_out: list[dict] = []
    for lk in links:
        v = lk["v"]
        name = lk["name"]
        tri_set = {tuple(sorted(t)) for t in lk["triangles"]}

        if name == "K6_u_K6":
            t6 = {t for t in tri_set if max(t) < 6}
            a6 = [
                p
                for p in itertools.permutations(range(6))
                if all(tuple(sorted((p[a], p[b], p[c]))) in t6 for (a, b, c) in t6)
            ]
            assert len(a6) == 60, f"Expected |Aut(K6_RP2)| = 60, got {len(a6)}"

            def canon_k6u(c: int, l1: int, l2: int) -> tuple:
                # Apply (p0 on 0..5, p1 on 6..11) and optional component swap (0..5 <-> 6..11)
                # Factor: map each vertex independently in its component!
                # Since swap acts globally, try swap in (False, True) and independent p0, p1 in a6.
                # For 3 vertices, at most 1 component has >=2 vertices, so O(60) per side!
                best = None
                for sw in (False, True):
                    for la, lb in ((l1, l2), (l2, l1)):
                        raw = [((x + 6) % 12 if sw else x) for x in (c, la, lb)]
                        # Optimize p0 on indices in {0..5} and p1 on indices in {6..11} independently
                        c0_pos = [idx for idx, x in enumerate(raw) if x < 6]
                        c1_pos = [idx for idx, x in enumerate(raw) if x >= 6]
                        # Lexicographically minimize tuple (raw[0], raw[1], raw[2]):
                        # Since positions in c0 and c1 are disjoint, the global min is achieved by
                        # minimizing c0_pos under a6 and c1_pos under a6 independently!
                        best0 = None
                        for p in a6:
                            vals = tuple(p[raw[idx]] for idx in c0_pos)
                            if best0 is None or vals < best0:
                                best0 = vals
                        best1 = None
                        for p in a6:
                            vals = tuple(6 + p[raw[idx] - 6] for idx in c1_pos)
                            if best1 is None or vals < best1:
                                best1 = vals
                        res = [0, 0, 0]
                        for idx, val in zip(c0_pos, best0):
                            res[idx] = val
                        for idx, val in zip(c1_pos, best1):
                            res[idx] = val
                        t = tuple(res)
                        if best is None or t < best:
                            best = t
                return best

            reps: dict[tuple, tuple[int, int, int]] = {}
            for c in range(12):
                for l1, l2 in itertools.combinations([x for x in range(12) if x != c], 2):
                    key = canon_k6u(c, l1, l2)
                    if key not in reps:
                        reps[key] = (c + 1, l1 + 1, l2 + 1)
            for oid, (key, (c, l1, l2)) in enumerate(sorted(reps.items())):
                orbits_out.append({
                    "link_name": name,
                    "v_link": v,
                    "orbit_id": oid,
                    "center": c,
                    "leaves": [l1, l2],
                    "edges": [sorted((c, l1)), sorted((c, l2))],
                    "canon_key": list(key),
                })
            continue

        auts = cert7.graph_automorphisms(v, lk["edges"])
        # Verify every graph automorphism also preserves facial triangles
        for aut in auts:
            assert all(tuple(sorted((aut[a], aut[b], aut[c]))) in tri_set for (a, b, c) in tri_set)

        def canon_sphere(c: int, l1: int, l2: int) -> tuple:
            best = None
            for aut in auts:
                for la, lb in ((l1, l2), (l2, l1)):
                    mapped = []
                    out_map: dict[int, int] = {}
                    nxt = v
                    for x in (c, la, lb):
                        if x < v:
                            mapped.append(aut[x])
                        else:
                            if x not in out_map:
                                out_map[x] = nxt
                                nxt += 1
                            mapped.append(out_map[x])
                    t = tuple(mapped)
                    if best is None or t < best:
                        best = t
            return best

        reps_sp: dict[tuple, tuple[int, int, int]] = {}
        pool = list(range(v)) + list(range(v, min(12, v + 3)))
        for c in pool:
            for l1, l2 in itertools.combinations([x for x in pool if x != c], 2):
                key = canon_sphere(c, l1, l2)
                if key not in reps_sp:
                    # Use canonical representative itself (shifted +1) so outside vertices are compact
                    reps_sp[key] = (key[0] + 1, key[1] + 1, key[2] + 1)
        for oid, (key, (c, l1, l2)) in enumerate(sorted(reps_sp.items())):
            orbits_out.append({
                "link_name": name,
                "v_link": v,
                "orbit_id": oid,
                "center": c,
                "leaves": [l1, l2],
                "edges": [sorted((c, l1)), sorted((c, l2))],
                "canon_key": list(key),
            })

    return orbits_out


def generate_p3_opbs(links: list[dict], orbits: list[dict], work_dir: Path) -> list[Path]:
    """Generate all P_3 OPBs with p_i = 1 + p_bit encoded directly (1 OPB per orbit)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    link_map = {lk["name"]: lk for lk in links}

    n = 13
    verts = list(range(n))
    pairs = list(itertools.combinations(verts, 2))
    triples = list(itertools.combinations(verts, 3))
    quads = list(itertools.combinations(verts, 4))
    pair_idx = {p: i for i, p in enumerate(pairs)}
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

    n_quads, n_pairs, n_triples = len(quads), len(pairs), len(triples)
    # Last variable is p_bit in {0, 1}, representing p_i = 1 + p_bit in {1, 2}!
    total_vars = n_quads + 2 * n_pairs + 2 * n_triples + 1
    p_bit_var = total_vars

    def x_var(qi: int) -> int: return 1 + qi
    def b_var(pi: int) -> int: return 1 + n_quads + pi
    def t_var(pi: int) -> int: return 1 + n_quads + n_pairs + pi
    def s0_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti
    def s1_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti + 1

    # Shared constraints independent of defect edges and link:
    shared_lines: list[str] = []

    def emit_eq(buf: list[str], terms: list[tuple[int, int]], rhs: int) -> None:
        s_pos = " ".join(f"{c:+d} x{v}" for c, v in terms if c != 0)
        s_neg = " ".join(f"{-c:+d} x{v}" for c, v in terms if c != 0)
        buf.append(f"{s_pos} >= {rhs} ;")
        buf.append(f"{s_neg} >= {-rhs} ;")

    def emit_ge(buf: list[str], terms: list[tuple[int, int]], rhs: int) -> None:
        s = " ".join(f"{c:+d} x{v}" for c, v in terms if c != 0)
        buf.append(f"{s} >= {rhs} ;")

    # 1. sum x_q = 36 + p_i = 37 + p_bit  <=>  sum x_q - p_bit = 37
    emit_eq(shared_lines, [(1, x_var(qi)) for qi in range(n_quads)] + [(-1, p_bit_var)], 37)
    # 2. sum b_p = 20 + 2 p_i = 22 + 2 p_bit  <=>  sum b_p - 2 p_bit = 22
    emit_eq(shared_lines, [(1, b_var(pi)) for pi in range(n_pairs)] + [(-2, p_bit_var)], 22)
    # 3. For every v in {0..12}, {i, v} is NOT a defect edge (delta_i = 0), so deg_X(v) - deg_B(v) = 8
    for v in verts:
        terms = [(1, x_var(qi)) for qi in quads_by_vert[v]]
        for w in verts:
            if w != v:
                p = (v, w) if v < w else (w, v)
                terms.append((-1, b_var(pair_idx[p])))
        emit_eq(shared_lines, terms, 8)
    # 4. For every triple {a, b, c}, s0 >= s1 AND d_{a,b,c} <= 2 (exact since P_3 is triangle-free!)
    for ti, (a, b, c) in enumerate(triples):
        emit_ge(shared_lines, [(1, s0_var(ti)), (-1, s1_var(ti))], 0)
        emit_ge(shared_lines, [(-1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]], -2)

    paths: list[Path] = []
    for orb in orbits:
        lk = link_map[orb["link_name"]]
        v_s = lk["v"]
        e_set = {tuple(e) for e in orb["edges"]}
        p3_verts = {orb["center"], orb["leaves"][0], orb["leaves"][1]}
        assert all(1 <= u <= 12 for u in p3_verts)
        assert len(e_set) == 2

        lines = list(shared_lines)
        # Pair constraints (depend on whether {j, k} in E_f)
        for pi, (j, k) in enumerate(pairs):
            is_def = (j, k) in e_set
            terms = [(1, x_var(qi)) for qi in quads_by_pair[(j, k)]]
            terms.append((-1, b_var(pi)))
            terms.append((-4, t_var(pi)))
            if is_def:
                emit_eq(lines, terms, 4)
            else:
                emit_eq(lines, terms, 0)
                emit_ge(lines, [(1, t_var(pi)), (-1, b_var(pi))], 0)

        # Triple constraints (depend on m_abc = |E_f cap binom({a,b,c}, 2)|)
        for ti, (a, b, c) in enumerate(triples):
            m_abc = int((a, b) in e_set) + int((a, c) in e_set) + int((b, c) in e_set)
            terms = [(1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]]
            terms.extend([
                (-2, t_var(pair_idx[(a, b)])),
                (-2, t_var(pair_idx[(a, c)])),
                (-2, t_var(pair_idx[(b, c)])),
                (-2, s0_var(ti)),
                (-2, s1_var(ti)),
            ])
            emit_eq(lines, terms, -6 + 2 * m_abc)

        # Fix link L_0 of isolated vertex 0 on {1..v_s}
        tri_set = {tuple(sorted((a + 1, b + 1, c + 1))) for (a, b, c) in lk["triangles"]}
        for qi in quads_by_vert[0]:
            t3 = tuple(w for w in quads[qi] if w != 0)
            val = 1 if t3 in tri_set else 0
            lines.append(f"+1 x{x_var(qi)} >= {val} ;")
            lines.append(f"-1 x{x_var(qi)} >= {-val} ;")

        # Valid symmetry breaking on completely free vertices: outside L_0 AND outside P_3!
        free_verts = [u for u in range(v_s + 1, 13) if u not in p3_verts]
        for idx in range(len(free_verts) - 1):
            u, u2 = free_verts[idx], free_verts[idx + 1]
            agg: dict[int, int] = {}
            for w in verts:
                if w != u:
                    p = (u, w) if u < w else (w, u)
                    var = b_var(pair_idx[p])
                    agg[var] = agg.get(var, 0) + 1
                if w != u2:
                    p = (u2, w) if u2 < w else (w, u2)
                    var = b_var(pair_idx[p])
                    agg[var] = agg.get(var, 0) - 1
            s = " ".join(f"{c:+d} x{var}" for var, c in agg.items() if c != 0)
            lines.append(f"{s} >= 0 ;")

        opb_path = work_dir / f"P3_{orb['link_name']}_orb{orb['orbit_id']:03d}.opb"
        with opb_path.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(f"* #variable= {total_vars} #constraint= {len(lines)} #equal= 0 intsize= 32\n")
            for ln in lines:
                fh.write(ln + "\n")
        paths.append(opb_path)

    return paths


def main() -> None:
    links = cert7.enumerate_all_7_links()
    orbits = exact_p3_orbits_all_7(links)
    by_link: dict[str, int] = {}
    for o in orbits:
        by_link[o["link_name"]] = by_link.get(o["link_name"], 0) + 1
    print(f"Exact P_3 orbits across all 7 closed 2-manifold links: TOTAL = {len(orbits)}")
    for lk in links:
        print(f"  {lk['name']:14s}: {by_link[lk['name']]:3d} orbits")
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("projects/degree-sensitivity/work/tier4-s89-p3-complete")
    paths = generate_p3_opbs(links, orbits, out_dir)
    print(f"Generated {len(paths)} P_3 OPB files in {out_dir}")
    with (out_dir / "p3_orbits_manifest.json").open("w", encoding="utf-8") as fh:
        json.dump({"total_orbits": len(orbits), "by_link": by_link, "orbits": orbits}, fh, indent=2)


if __name__ == "__main__":
    main()
