r"""Tier-4 Complete Certification Generator for S_2 = 89, Defect Graph 2K_2 (Cases A and B).

Completes the elimination of the entire S_2 = 89 branch (paired with the 189-orbit VeriPB certification of P_3):
  By the 3-kernel M4 theorem `layer2_eq_89_forces_self_dual_deg5_dim14`, any normalized (14, 5) Boolean function
  with S_2(f) = 89 is automatically pointwise self-dual with R(f) = 28 - 12*2 = 4.
  Hence there are EXACTLY TWO anomalous odd Fourier coefficients z_{T_1}, z_{T_2}, covering <= 10 coordinates,
  leaving >= 4 anomaly-free coordinates.
  For G_f = 2K_2 (4 defect vertices of deg 1, 10 isolated vertices of deg 0), there are ONLY TWO EXHAUSTIVE CASES:

  - Case A (at least 1 anomaly-free ISOLATED coordinate i, delta_i = 0):
      Pick an isolated vertex 0 in V_i = [14] \ {i}. Its active link L_0 is one of the 7 closed 2-manifolds
      (chi = +2, all deg in {4, 5}). Modulo Aut(L_0) x S_{12 - v_L}, the placement of 2K_2 on {1..12}
      partitions into exact non-isomorphic orbits (~336 OPBs, with p_i = 1 + p_bit).
      Every triple in V_i is triangle-free in 2K_2 -> d_{a,b,c} <= 2 holds for ALL 286 triples.

  - Case B (NO anomaly-free isolated coordinate):
      Then T_1, T_2 are two disjoint 5-sets partitioning the 10 isolated vertices, and ALL FOUR defect vertices
      are anomaly-free! Pick defect vertex i = d_1 (delta_i = 1, defect neighbor w* = 10, remote defect edge {11, 12}).
      On V_{d_1} = {0..12}:
        * V_i = 40 + p_i = 41 + p_bit, -U_i = 24 + 2 p_i = 26 + 2 p_bit.
        * deg_X(10) - deg_B(10) = 16; deg_X(v) - deg_B(v) = 8 for all v != 10.
        * Pair {j, k}: m_ijk = 1 if (10 in {j, k} or {j, k} == {11, 12}) else 0;
          d_{j,k} - b_{j,k} - 4 t_{j,k} = 4 * m_ijk (and t_{j,k} >= b_{j,k} when m_ijk = 0).
        * Triple {a, b, c}: m_iabc = (10 in {a,b,c}) + ({11,12} subset {a,b,c});
          d_{a,b,c} - 2(t_ab+t_ac+t_bc) - 2(s0+s1) = -6 + 2 * m_iabc.
        * Homology cut d_{a,b,c} <= 2 holds for ALL 285 triples != {10, 11, 12} (each has a pair with m_iuv = 0!).
        * Valid symmetry breaking: deg_B(0) >= deg_B(1) >= ... >= deg_B(9) and deg_B(11) >= deg_B(12).
      Produces ONE SINGLE exact OPB file (and optional split by p_bit in {0, 1}).
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_tier4_sphere_links as cert7


def exact_2k2_orbits_all_7(links: list[dict]) -> list[dict]:
    """Compute 100% exact 2K_2 orbit representatives across ALL 7 closed 2-manifold links."""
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

            def canon_2k2_k6u(e1: tuple[int, int], e2: tuple[int, int]) -> tuple:
                a, b = e1
                c, d = e2
                orders = [
                    (a, b, c, d), (a, b, d, c), (b, a, c, d), (b, a, d, c),
                    (c, d, a, b), (c, d, b, a), (d, c, a, b), (d, c, b, a),
                ]
                best = None
                for sw in (False, True):
                    for seq in orders:
                        raw = [((x + 6) % 12 if sw else x) for x in seq]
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
                        res = [0, 0, 0, 0]
                        for idx, val in zip(c0_pos, best0):
                            res[idx] = val
                        for idx, val in zip(c1_pos, best1):
                            res[idx] = val
                        t = tuple(res)
                        if best is None or t < best:
                            best = t
                return best

            reps: dict[tuple, list[list[int]]] = {}
            for sub in itertools.combinations(range(12), 4):
                a, b, c, d = sub
                for (x1, y1, x2, y2) in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
                    key = canon_2k2_k6u((x1, y1), (x2, y2))
                    if key not in reps:
                        reps[key] = [
                            sorted((key[0] + 1, key[1] + 1)),
                            sorted((key[2] + 1, key[3] + 1)),
                        ]
            for oid, (key, edges) in enumerate(sorted(reps.items())):
                orbits_out.append({
                    "link_name": name,
                    "v_link": v,
                    "orbit_id": oid,
                    "edges": edges,
                    "canon_key": list(key),
                })
            continue

        auts = cert7.graph_automorphisms(v, lk["edges"])
        for aut in auts:
            assert all(tuple(sorted((aut[a], aut[b], aut[c]))) in tri_set for (a, b, c) in tri_set)

        def canon_2k2_sphere(a: int, b: int, c: int, d: int) -> tuple:
            orders = [
                (a, b, c, d), (a, b, d, c), (b, a, c, d), (b, a, d, c),
                (c, d, a, b), (c, d, b, a), (d, c, a, b), (d, c, b, a),
            ]
            best = None
            for aut in auts:
                for seq in orders:
                    mapped = []
                    out_map: dict[int, int] = {}
                    nxt = v
                    for x in seq:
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

        reps_sp: dict[tuple, list[list[int]]] = {}
        pool4 = list(range(v)) + list(range(v, min(12, v + 4)))
        for sub in itertools.combinations(pool4, 4):
            a, b, c, d = sub
            for (x1, y1, x2, y2) in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
                key = canon_2k2_sphere(x1, y1, x2, y2)
                if key not in reps_sp:
                    reps_sp[key] = [
                        sorted((key[0] + 1, key[1] + 1)),
                        sorted((key[2] + 1, key[3] + 1)),
                    ]
        for oid, (key, edges) in enumerate(sorted(reps_sp.items())):
            orbits_out.append({
                "link_name": name,
                "v_link": v,
                "orbit_id": oid,
                "edges": edges,
                "canon_key": list(key),
            })

    return orbits_out


def _base_indexing():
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
    return verts, pairs, triples, quads, pair_idx, quads_by_pair, quads_by_triple, quads_by_vert


def _emit_eq(buf: list[str], terms: list[tuple[int, int]], rhs: int) -> None:
    s_pos = " ".join(f"{c:+d} x{v}" for c, v in terms if c != 0)
    s_neg = " ".join(f"{-c:+d} x{v}" for c, v in terms if c != 0)
    buf.append(f"{s_pos} >= {rhs} ;")
    buf.append(f"{s_neg} >= {-rhs} ;")


def _emit_ge(buf: list[str], terms: list[tuple[int, int]], rhs: int) -> None:
    s = " ".join(f"{c:+d} x{v}" for c, v in terms if c != 0)
    buf.append(f"{s} >= {rhs} ;")


def generate_2k2_case_b_opbs(work_dir: Path) -> list[Path]:
    """Generate Case B OPBs (defect-vertex derivative V_{d_1}, split into p_i=1 and p_i=2 for speed)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    verts, pairs, triples, quads, pair_idx, quads_by_pair, quads_by_triple, quads_by_vert = _base_indexing()
    n_quads, n_pairs, n_triples = len(quads), len(pairs), len(triples)
    total_vars = n_quads + 2 * n_pairs + 2 * n_triples

    def x_var(qi: int) -> int: return 1 + qi
    def b_var(pi: int) -> int: return 1 + n_quads + pi
    def t_var(pi: int) -> int: return 1 + n_quads + n_pairs + pi
    def s0_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti
    def s1_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti + 1

    w_star = 10
    rem_edge = (11, 12)
    paths: list[Path] = []
    for p_i in (1, 2):
        lines: list[str] = []
        # 1. V_i = 40 + p_i, -U_i = 24 + 2 p_i (delta_i = 1)
        _emit_eq(lines, [(1, x_var(qi)) for qi in range(n_quads)], 40 + p_i)
        _emit_eq(lines, [(1, b_var(pi)) for pi in range(n_pairs)], 24 + 2 * p_i)
        # 2. Pair incidence for {i, v}: 16 if v == w_star else 8
        for v in verts:
            terms = [(1, x_var(qi)) for qi in quads_by_vert[v]]
            for w in verts:
                if w != v:
                    p = (v, w) if v < w else (w, v)
                    terms.append((-1, b_var(pair_idx[p])))
            _emit_eq(lines, terms, 16 if v == w_star else 8)
        # 3. 3-set Möbius: d_{j,k} - b_{j,k} - 4 t_{j,k} = 4 * m_ijk
        for pi, (j, k) in enumerate(pairs):
            m_ijk = int(w_star in (j, k) or (j, k) == rem_edge)
            terms = [(1, x_var(qi)) for qi in quads_by_pair[(j, k)]]
            terms.append((-1, b_var(pi)))
            terms.append((-4, t_var(pi)))
            _emit_eq(lines, terms, 4 * m_ijk)
            if m_ijk == 0:
                _emit_ge(lines, [(1, t_var(pi)), (-1, b_var(pi))], 0)
        # 4. 4-set Möbius + exact d_t <= 2 cut on all 285 triples != {10, 11, 12}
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
            _emit_eq(lines, terms, -6 + 2 * m_iabc)
            _emit_ge(lines, [(1, s0_var(ti)), (-1, s1_var(ti))], 0)
            if (a, b, c) != (10, 11, 12):
                _emit_ge(lines, [(-1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]], -2)
        # 5. Valid symmetry breaking on completely symmetric isolated vertices {0..9} and remote edge {11, 12}
        for u, u2 in [(k, k + 1) for k in range(9)] + [(11, 12)]:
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

        opb_path = work_dir / f"2K2_CaseB_p{p_i}.opb"
        with opb_path.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(f"* #variable= {total_vars} #constraint= {len(lines)} #equal= 0 intsize= 32\n")
            for ln in lines:
                fh.write(ln + "\n")
        paths.append(opb_path)
    return paths


def generate_2k2_case_a_opbs(links: list[dict], orbits: list[dict], work_dir: Path) -> list[Path]:
    """Generate all Case A 2K_2 OPBs (1 per orbit with p_i = 1 + p_bit)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    link_map = {lk["name"]: lk for lk in links}
    verts, pairs, triples, quads, pair_idx, quads_by_pair, quads_by_triple, quads_by_vert = _base_indexing()
    n_quads, n_pairs, n_triples = len(quads), len(pairs), len(triples)
    total_vars = n_quads + 2 * n_pairs + 2 * n_triples + 1
    p_bit_var = total_vars

    def x_var(qi: int) -> int: return 1 + qi
    def b_var(pi: int) -> int: return 1 + n_quads + pi
    def t_var(pi: int) -> int: return 1 + n_quads + n_pairs + pi
    def s0_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti
    def s1_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti + 1

    shared: list[str] = []
    _emit_eq(shared, [(1, x_var(qi)) for qi in range(n_quads)] + [(-1, p_bit_var)], 37)
    _emit_eq(shared, [(1, b_var(pi)) for pi in range(n_pairs)] + [(-2, p_bit_var)], 22)
    for v in verts:
        terms = [(1, x_var(qi)) for qi in quads_by_vert[v]]
        for w in verts:
            if w != v:
                p = (v, w) if v < w else (w, v)
                terms.append((-1, b_var(pair_idx[p])))
        _emit_eq(shared, terms, 8)
    for ti, (a, b, c) in enumerate(triples):
        _emit_ge(shared, [(1, s0_var(ti)), (-1, s1_var(ti))], 0)
        _emit_ge(shared, [(-1, x_var(qi)) for qi in quads_by_triple[(a, b, c)]], -2)

    paths: list[Path] = []
    for orb in orbits:
        lk = link_map[orb["link_name"]]
        v_s = lk["v"]
        e_set = {tuple(e) for e in orb["edges"]}
        def_verts = {u for e in orb["edges"] for u in e}
        assert len(e_set) == 2 and len(def_verts) == 4 and all(1 <= u <= 12 for u in def_verts)

        lines = list(shared)
        for pi, (j, k) in enumerate(pairs):
            is_def = (j, k) in e_set
            terms = [(1, x_var(qi)) for qi in quads_by_pair[(j, k)]]
            terms.append((-1, b_var(pi)))
            terms.append((-4, t_var(pi)))
            if is_def:
                _emit_eq(lines, terms, 4)
            else:
                _emit_eq(lines, terms, 0)
                _emit_ge(lines, [(1, t_var(pi)), (-1, b_var(pi))], 0)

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
            _emit_eq(lines, terms, -6 + 2 * m_abc)

        tri_set = {tuple(sorted((a + 1, b + 1, c + 1))) for (a, b, c) in lk["triangles"]}
        for qi in quads_by_vert[0]:
            t3 = tuple(w for w in quads[qi] if w != 0)
            val = 1 if t3 in tri_set else 0
            lines.append(f"+1 x{x_var(qi)} >= {val} ;")
            lines.append(f"-1 x{x_var(qi)} >= {-val} ;")

        free_verts = [u for u in range(v_s + 1, 13) if u not in def_verts]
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

        opb_path = work_dir / f"2K2A_{orb['link_name']}_orb{orb['orbit_id']:03d}.opb"
        with opb_path.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(f"* #variable= {total_vars} #constraint= {len(lines)} #equal= 0 intsize= 32\n")
            for ln in lines:
                fh.write(ln + "\n")
        paths.append(opb_path)
    return paths


def main() -> None:
    links = cert7.enumerate_all_7_links()
    orbits = exact_2k2_orbits_all_7(links)
    by_link: dict[str, int] = {}
    for o in orbits:
        by_link[o["link_name"]] = by_link.get(o["link_name"], 0) + 1
    print(f"Exact 2K_2 Case A orbits across all 7 closed 2-manifold links: TOTAL = {len(orbits)}")
    for lk in links:
        print(f"  {lk['name']:14s}: {by_link[lk['name']]:3d} orbits")
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("projects/degree-sensitivity/work/tier4-s89-2k2-complete")
    p_a = generate_2k2_case_a_opbs(links, orbits, out_dir)
    p_b = generate_2k2_case_b_opbs(out_dir)
    print(f"Generated {len(p_a)} Case A OPBs + {len(p_b)} Case B OPBs in {out_dir}")
    with (out_dir / "2k2_orbits_manifest.json").open("w", encoding="utf-8") as fh:
        json.dump({"case_a_orbits": len(orbits), "by_link": by_link, "case_b_files": [p.name for p in p_b], "orbits": orbits}, fh, indent=2)


if __name__ == "__main__":
    main()
