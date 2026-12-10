r"""Tier-4 Complete 7-Manifold Decomposition & OPB Generator for S_2 = 89, 2K_2 Case B.

Mathematical Reduction (100% Exact):
  In S_2 = 89, G_f = 2K_2, Case B assumes NO isolated coordinate is anomaly-free.
  Then the 2 anomalous odd coefficients T_1, T_2 are disjoint 5-sets partitioning the 10 isolated vertices,
  so ALL 4 defect vertices are anomaly-free! Pick defect vertex i = d_1 (delta_i = 1, defect neighbor w*,
  remote defect edge e* = {d_3, d_4}).
  Key 2-Line Identity:
    sum_{u != w*} d_{u, w*} = 3 deg_X(w*) = 3(16 + deg_B(w*)) = 48 + 3 deg_B(w*),
    sum_{u != w*} d_{u, w*} = sum_{u != w*} (4 + 4 t_{u, w*} + b_{u, w*}) = 48 + 4 sum_{u != w*} t_{u, w*} + deg_B(w*).
  Therefore:
    2 sum_{u != w*} t_{u, w*} = deg_B(w*) <= 12  ==>  sum_{u != w*} t_{u, w*} <= 6.
  Since there are 10 isolated vertices in V_{d_1}, at least 10 - 6 = 4 isolated vertices u satisfy t_{u, w*} = 0!
  Pick one such isolated vertex and label it 0. Then d_{0, w*} = 4 + b_{0, w*} in {4, 5}, and every other
  u in V(L_0) has d_{0, u} in {4, 5}, with d_{0, u, v} in {0, 2} (since {0, u, v} != {w*, d_3, d_4}).
  Hence L_0 is STILL one of the EXACT SAME 7 closed 2-manifold links on {1..v_L}, with w* in {1..v_L}
  and e* = {d_3, d_4} subset {1..12} \ {w*}!
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_tier4_s89_2k2 as c2k2
import certify_tier4_sphere_links as cert7


def exact_caseB_orbits_all_7(links: list[dict]) -> list[dict]:
    r"""Compute 100% exact orbits of (w* in {0..v-1}, e* = {d3, d4} subset {0..11} \ {w*})
    modulo Aut(L_0) x S_{12 - v_L} across ALL 7 closed 2-manifold links."""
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
            assert len(a6) == 60

            def canon_k6u(w: int, d3: int, d4: int) -> tuple:
                best = None
                for sw in (False, True):
                    for da, db in ((d3, d4), (d4, d3)):
                        raw = [((x + 6) % 12 if sw else x) for x in (w, da, db)]
                        c0_pos = [idx for idx, x in enumerate(raw) if x < 6]
                        c1_pos = [idx for idx, x in enumerate(raw) if x >= 6]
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
            for w in range(12):
                for d3, d4 in itertools.combinations([x for x in range(12) if x != w], 2):
                    key = canon_k6u(w, d3, d4)
                    if key not in reps:
                        reps[key] = (key[0] + 1, key[1] + 1, key[2] + 1)
            for oid, (key, (w, d3, d4)) in enumerate(sorted(reps.items())):
                orbits_out.append({
                    "link_name": name,
                    "v_link": v,
                    "orbit_id": oid,
                    "w_star": w,
                    "rem_edge": sorted((d3, d4)),
                    "canon_key": list(key),
                })
            continue

        auts = cert7.graph_automorphisms(v, lk["edges"])
        for aut in auts:
            assert all(tuple(sorted((aut[a], aut[b], aut[c]))) in tri_set for (a, b, c) in tri_set)

        def canon_sp(w: int, d3: int, d4: int) -> tuple:
            best = None
            for aut in auts:
                for da, db in ((d3, d4), (d4, d3)):
                    mapped = []
                    out_map: dict[int, int] = {}
                    nxt = v
                    for x in (w, da, db):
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
        # w MUST be in {0..v-1}; d3, d4 can be in {0..v-1} U {v, v+1} (capped at 12)
        pool_e = list(range(v)) + list(range(v, min(12, v + 2)))
        for w in range(v):
            for d3, d4 in itertools.combinations([x for x in pool_e if x != w], 2):
                key = canon_sp(w, d3, d4)
                if key not in reps_sp:
                    reps_sp[key] = (key[0] + 1, key[1] + 1, key[2] + 1)
        for oid, (key, (w, d3, d4)) in enumerate(sorted(reps_sp.items())):
            orbits_out.append({
                "link_name": name,
                "v_link": v,
                "orbit_id": oid,
                "w_star": w,
                "rem_edge": sorted((d3, d4)),
                "canon_key": list(key),
            })

    return orbits_out


def generate_caseB_7manifold_opbs(links: list[dict], orbits: list[dict], work_dir: Path) -> list[Path]:
    """Generate all 7-manifold-decomposed Case B OPBs (1 per orbit, p_i = 1 + p_bit)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    link_map = {lk["name"]: lk for lk in links}
    verts, pairs, triples, quads, pair_idx, quads_by_pair, quads_by_triple, quads_by_vert = c2k2._base_indexing()
    n_quads, n_pairs, n_triples = len(quads), len(pairs), len(triples)
    total_vars = n_quads + 2 * n_pairs + 2 * n_triples + 1
    p_bit_var = total_vars

    def x_var(qi: int) -> int: return 1 + qi
    def b_var(pi: int) -> int: return 1 + n_quads + pi
    def t_var(pi: int) -> int: return 1 + n_quads + n_pairs + pi
    def s0_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti
    def s1_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti + 1

    shared: list[str] = []
    # 1. V_i = 40 + p_i = 41 + p_bit, -U_i = 24 + 2 p_i = 26 + 2 p_bit
    c2k2._emit_eq(shared, [(1, x_var(qi)) for qi in range(n_quads)] + [(-1, p_bit_var)], 41)
    c2k2._emit_eq(shared, [(1, b_var(pi)) for pi in range(n_pairs)] + [(-2, p_bit_var)], 26)
    for ti in range(n_triples):
        c2k2._emit_ge(shared, [(1, s0_var(ti)), (-1, s1_var(ti))], 0)

    paths: list[Path] = []
    for orb in orbits:
        lk = link_map[orb["link_name"]]
        v_s = lk["v"]
        w_star = orb["w_star"]
        rem_edge = tuple(orb["rem_edge"])
        assert 1 <= w_star <= v_s and w_star not in rem_edge
        bad_triple = tuple(sorted((w_star, rem_edge[0], rem_edge[1])))

        lines = list(shared)
        # 2. Pair incidence for {i, v}: 16 if v == w_star else 8
        for v in verts:
            terms = [(1, x_var(qi)) for qi in quads_by_vert[v]]
            for w in verts:
                if w != v:
                    p = (v, w) if v < w else (w, v)
                    terms.append((-1, b_var(pair_idx[p])))
            c2k2._emit_eq(lines, terms, 16 if v == w_star else 8)
        # 3. 3-set Möbius
        for pi, (j, k) in enumerate(pairs):
            m_ijk = int(w_star in (j, k) or (j, k) == rem_edge)
            terms = [(1, x_var(qi)) for qi in quads_by_pair[(j, k)]]
            terms.append((-1, b_var(pi)))
            terms.append((-4, t_var(pi)))
            c2k2._emit_eq(lines, terms, 4 * m_ijk)
            if m_ijk == 0:
                c2k2._emit_ge(lines, [(1, t_var(pi)), (-1, b_var(pi))], 0)
        # 4. 4-set Möbius + d_t <= 2 on all 285 triples != {w_star, d_3, d_4}
        for ti, (a, b, c) in enumerate(triples):
            m_iabc = int(w_star in (a, b, c)) + int(rem_edge[0] in (a, b, c) and rem_edge[1] in (a, b, c))
            terms = [(1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]]
            terms.extend([
                (-2, t_var(pair_idx[(a, b)])),
                (-2, t_var(pair_idx[(a, c)])),
                (-2, t_var(pair_idx[(b, c)])),
                (-2, s0_var(ti)),
                (-2, s1_var(ti)),
            ])
            c2k2._emit_eq(lines, terms, -6 + 2 * m_iabc)
            if (a, b, c) != bad_triple:
                c2k2._emit_ge(lines, [(-1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]], -2)
        # 5. Fix link L_0 of isolated vertex 0 (with t_{0, w*} = 0) on {1..v_s}
        tri_set = {tuple(sorted((a + 1, b + 1, c + 1))) for (a, b, c) in lk["triangles"]}
        for qi in quads_by_vert[0]:
            t3 = tuple(w for w in quads[qi] if w != 0)
            val = 1 if t3 in tri_set else 0
            lines.append(f"+1 x{x_var(qi)} >= {val} ;")
            lines.append(f"-1 x{x_var(qi)} >= {-val} ;")
        # 6. Valid symmetry breaking on completely free vertices outside L_0 and outside rem_edge
        free_verts = [u for u in range(v_s + 1, 13) if u not in rem_edge]
        for idx in range(len(free_verts) - 1):
            u, u2 = free_verts[idx], free_verts[idx + 1]
            agg: dict[int, int] = {}
            for w in verts:
                if w != u:
                    p = (u, w) if u < w else (w, u)
                    agg[b_var(pair_idx[p])] = agg.get(b_var(pair_idx[p]), 0) + 1
                if w != u2:
                    p = (u2, w) if u2 < w else (w, u2)
                    agg[b_var(pair_idx[p])] = agg.get(b_var(pair_idx[p]), 0) - 1
            s = " ".join(f"{c:+d} x{var}" for var, c in agg.items() if c != 0)
            lines.append(f"{s} >= 0 ;")

        opb_path = work_dir / f"2K2B_{orb['link_name']}_orb{orb['orbit_id']:03d}.opb"
        with opb_path.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(f"* #variable= {total_vars} #constraint= {len(lines)} #equal= 0 intsize= 32\n")
            for ln in lines:
                fh.write(ln + "\n")
        paths.append(opb_path)

    return paths


def main() -> None:
    links = cert7.enumerate_all_7_links()
    orbits = exact_caseB_orbits_all_7(links)
    by_link: dict[str, int] = {}
    for o in orbits:
        by_link[o["link_name"]] = by_link.get(o["link_name"], 0) + 1
    print(f"Exact 2K_2 Case B orbits across all 7 closed 2-manifold links: TOTAL = {len(orbits)}")
    for lk in links:
        print(f"  {lk['name']:14s}: {by_link[lk['name']]:3d} orbits")
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("projects/degree-sensitivity/work/tier4-s89-2k2-caseB")
    paths = generate_caseB_7manifold_opbs(links, orbits, out_dir)
    print(f"Generated {len(paths)} Case B OPB files in {out_dir}")
    with (out_dir / "2k2_caseB_orbits_manifest.json").open("w", encoding="utf-8") as fh:
        json.dump({"case_b_orbits": len(orbits), "by_link": by_link, "orbits": orbits}, fh, indent=2)


if __name__ == "__main__":
    main()
