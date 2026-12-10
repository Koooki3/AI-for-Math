"""Geometric & Diagonal-Action Group-Invariant Exact MILP Sweep for DegreeSensitivity.

Tests natural combinatorial/geometric symmetry actions NOT covered by transitive or wreath groups:
  - n=13, d=5: Diagonal A5 (6+6+1), Diagonal S4 (6+4+3, 12+1, 8+4+1), Diagonal S5 (6+6+1), Diagonal PSL(2,7) (7+6?)
  - n=14, d=5: Heawood graph (Fano plane PG(2,2) points+lines, PSL(2,7) order 168 & PGL(2,7)xC2 order 336),
               Rhombic dodecahedron (cube 8 vertices + 6 faces, S4xC2 order 48 & S4 order 24),
               Q4 minus antipodal pair (4+6+4, S4xC2), Diagonal A5 (6+6+2, 12+2), Diagonal S4 (12+2, 6+6+2)
  - n=19, d=6: Diagonal A5 (12+6+1), Diagonal S5 (12+6+1? no, 10+6+3? no, A5 on 12+6+1)
  - n=20, d=6: Johnson graph J(6,3) (S6 order 720, A6 order 360),
               Dodecahedron vertices (I_h = A5 x C2 order 120),
               Diagonal S5 on (10+10, 15+5), Diagonal A5 on (10+10, 15+5, 12+6+2)
"""
from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.group_search import search_group_invariant_witness  # noqa: E402


def _perm_from_action(items: list, transform) -> tuple[int, ...]:
    idx = {it: i for i, it in enumerate(items)}
    return tuple(idx[transform(it)] for it in items)


def _heawood_gens(include_polarity: bool = True) -> list[tuple[int, ...]]:
    """Fano plane PG(2,2): 7 nonzero vectors in F_2^3 (points 0..6) + 7 nonzero duals (lines 7..13).
    Group: GL(3,2) = PSL(2,7) (order 168), optionally extended by point-line polarity (order 336).
    """
    pts = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1) if (a, b, c) != (0, 0, 0)]
    pt_idx = {v: i for i, v in enumerate(pts)}

    def mat_vec(m: tuple[tuple[int, int, int], ...], v: tuple[int, int, int]) -> tuple[int, int, int]:
        return tuple(sum(m[r][c] * v[c] for c in range(3)) % 2 for r in range(3))  # type: ignore[return-value]

    def inv_T(m: tuple[tuple[int, int, int], ...]) -> tuple[tuple[int, int, int], ...]:
        # Invert 3x3 matrix over F_2 and transpose (dual action on lines)
        # Find inverse by checking product == I
        rows = list(m)
        # Gaussian elimination over F_2
        aug = [list(rows[r]) + [1 if r == c else 0 for c in range(3)] for r in range(3)]
        for col in range(3):
            piv = next(r for r in range(col, 3) if aug[r][col] == 1)
            aug[col], aug[piv] = aug[piv], aug[col]
            for r in range(3):
                if r != col and aug[r][col] == 1:
                    aug[r] = [aug[r][k] ^ aug[col][k] for k in range(6)]
        inv = [aug[r][3:] for r in range(3)]
        return tuple(tuple(inv[c][r] for c in range(3)) for r in range(3))  # type: ignore[return-value]

    # Standard generators of GL(3, 2): cycle coordinates + elementary shear
    g1 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    g2 = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
    gens: list[tuple[int, ...]] = []
    for m in (g1, g2):
        mt = inv_T(m)
        p_pts = [pt_idx[mat_vec(m, v)] for v in pts]
        p_lines = [7 + pt_idx[mat_vec(mt, v)] for v in pts]
        gens.append(tuple(p_pts + p_lines))
    if include_polarity:
        # Swap point v <-> line v (preserves dot(u, v) = 0)
        gens.append(tuple(list(range(7, 14)) + list(range(7))))
    return gens


def _cube_s4_gens(with_inversion: bool = True) -> dict[str, list[tuple[int, ...]]]:
    """Octahedral group O (S4, order 24) and O_h (S4 x C2, order 48) on cube orbits:
    8 vertices {+-1}^3, 6 faces {+-e_i}, 12 edges, 4 diagonals, 3 axes.
    """
    verts = [(a, b, c) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
    faces = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    edges = [
        (a, b, c)
        for a in (-1, 0, 1)
        for b in (-1, 0, 1)
        for c in (-1, 0, 1)
        if abs(a) + abs(b) + abs(c) == 2
    ]
    diags = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    # Generators of O (rotations of cube): 90-deg around z, 120-deg around (1,1,1)
    def rot_z(v):
        return (-v[1], v[0], v[2])

    def rot_d(v):
        return (v[1], v[2], v[0])

    def inv(v):
        return (-v[0], -v[1], -v[2])

    ops = [rot_z, rot_d] + ([inv] if with_inversion else [])

    def act_canon(items, op, projective: bool = False):
        idx = {it: i for i, it in enumerate(items)}
        res = []
        for it in items:
            w = op(it)
            if projective and w not in idx:
                w = (-w[0], -w[1], -w[2])
            res.append(idx[w])
        return tuple(res)

    def combine(orbits_specs):
        out_gens = []
        for op in ops:
            perm = []
            offset = 0
            for items, proj in orbits_specs:
                p = act_canon(items, op, proj)
                perm.extend(offset + x for x in p)
                offset += len(items)
            out_gens.append(tuple(perm))
        return out_gens

    return {
        "13_6f+4d+3a": combine([(faces, False), (diags, True), (axes, True)]),
        "13_12e+1": combine([(edges, False), ([(0, 0, 0)], False)]),
        "13_8v+4d+1": combine([(verts, False), (diags, True), ([(0, 0, 0)], False)]),
        "14_8v+6f": combine([(verts, False), (faces, False)]),
        "14_12e+2": combine([(edges, False), ([(0, 0, 0)], False), ([(0, 0, 1)], False)])
        if False
        else [p + (12, 13) for p in combine([(edges, False)])],
        "14_6f+6f+2": [
            p + tuple(6 + x for x in p) + (12, 13) for p in combine([(faces, False)])
        ],
    }


def _s6_on_triples_gens(alternating: bool = False) -> list[tuple[int, ...]]:
    """S_6 (order 720) or A_6 (order 360) acting on the 20 triples of {0..5} (Johnson J(6,3))."""
    triples = list(itertools.combinations(range(6), 3))
    t_idx = {t: i for i, t in enumerate(triples)}

    def act(perm):
        return tuple(t_idx[tuple(sorted(perm[x] for x in tr))] for tr in triples)

    if alternating:
        # A_6 generated by (0,1,2) and (1,2,3,4,5)
        g1 = (1, 2, 0, 3, 4, 5)
        g2 = (0, 2, 3, 4, 5, 1)
        return [act(g1), act(g2)]
    g1 = (1, 0, 2, 3, 4, 5)
    g2 = (1, 2, 3, 4, 5, 0)
    return [act(g1), act(g2)]


def _dodecahedron_gens(with_inversion: bool = True) -> list[tuple[int, ...]]:
    """Icosahedral group A_5 (order 60) or I_h = A_5 x C_2 (order 120) on 20 vertices of dodecahedron.
    Represented as 20 pairs of (antipodal pair index? No: 20 cosets of C_3 in A_5!).
    Even simpler: 20 vertices = 20 faces of icosahedron!
    Construct icosahedron's 12 vertices via golden ratio, then its 20 triangular faces!
    """
    import math

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    raw = (
        [(0, a, b * phi) for a in (-1, 1) for b in (-1, 1)]
        + [(b * phi, 0, a) for a in (-1, 1) for b in (-1, 1)]
        + [(a, b * phi, 0) for a in (-1, 1) for b in (-1, 1)]
    )
    # Edges have length 2.0
    def dist2(u, v):
        return sum((u[k] - v[k]) ** 2 for k in range(3))

    adj = {i: {j for j in range(12) if i != j and abs(dist2(raw[i], raw[j]) - 4.0) < 1e-6} for i in range(12)}
    faces = sorted(
        (i, j, k)
        for i in range(12)
        for j in range(i + 1, 12)
        for k in range(j + 1, 12)
        if j in adj[i] and k in adj[i] and k in adj[j]
    )
    assert len(faces) == 20

    # Find graph automorphisms of the icosahedron (order 120) via backtracking!
    # We only need 2-3 generators:
    # 1. Cycle coordinates (x,y,z) -> (y,z,x) (order 3)
    # 2. Negate x and y: (-x, -y, z) (order 2)
    # 3. 5-fold rotation around vertex 0 = (0, -1, -phi)
    def match_pt(pt):
        return min(range(12), key=lambda i: dist2(raw[i], pt))

    def map_faces(vmap):
        f_idx = {f: i for i, f in enumerate(faces)}
        return tuple(f_idx[tuple(sorted((vmap[a], vmap[b], vmap[c])))] for a, b, c in faces)

    g_cyc = [match_pt((v[1], v[2], v[0])) for v in raw]
    g_negxy = [match_pt((-v[0], -v[1], v[2])) for v in raw]
    # 5-fold rotation around axis v0 = raw[0]
    ax = raw[0]
    norm = math.sqrt(sum(c * c for c in ax))
    ux, uy, uz = ax[0] / norm, ax[1] / norm, ax[2] / norm
    th = 2.0 * math.pi / 5.0
    ct, st = math.cos(th), math.sin(th)

    def rot5(v):
        dot = ux * v[0] + uy * v[1] + uz * v[2]
        cx = uy * v[2] - uz * v[1]
        cy = uz * v[0] - ux * v[2]
        cz = ux * v[1] - uy * v[0]
        return (
            v[0] * ct + cx * st + ux * dot * (1 - ct),
            v[1] * ct + cy * st + uy * dot * (1 - ct),
            v[2] * ct + cz * st + uz * dot * (1 - ct),
        )

    g_rot5 = [match_pt(rot5(v)) for v in raw]
    gens = [map_faces(g_cyc), map_faces(g_negxy), map_faces(g_rot5)]
    if with_inversion:
        g_inv = [match_pt((-v[0], -v[1], -v[2])) for v in raw]
        gens.append(map_faces(g_inv))
    return gens


def _a5_diagonal_gens() -> dict[str, list[tuple[int, ...]]]:
    """A_5 acting diagonally on combinations of orbits of sizes 6 (hemi-ico), 10 (hemi-dodec), 12 (ico), 5."""
    # Start with PSL(2,5) on 6 points:
    t6 = tuple((x + 1) % 5 if x < 5 else 5 for x in range(6))
    s6 = tuple(0 if x == 5 else (5 if x == 0 else (-pow(x, -1, 5)) % 5) for x in range(6))
    # Build 10-triangle orbit of (0,1,2) under PSL(2,5) = <t6, s6>
    tris_set = {(0, 1, 2)}
    q = [(0, 1, 2)]
    while q:
        cur = q.pop()
        for g6 in (t6, s6):
            nxt = tuple(sorted(g6[x] for x in cur))
            if nxt not in tris_set:
                tris_set.add(nxt)
                q.append(nxt)
    tris = sorted(tris_set)
    assert len(tris) == 10
    tr_idx = {tr: i for i, tr in enumerate(tris)}

    def act10(g6):
        return tuple(tr_idx[tuple(sorted(g6[x] for x in tr))] for tr in tris)

    t10, s10 = act10(t6), act10(s6)
    # 15 edges of K_6 (= 15-element orbit of A_5!)
    edges6 = list(itertools.combinations(range(6), 2))
    e_idx = {e: i for i, e in enumerate(edges6)}

    def act15(g6):
        return tuple(e_idx[tuple(sorted((g6[a], g6[b])))] for a, b in edges6)

    t15, s15 = act15(t6), act15(s6)

    return {
        "13_6+6+1_diagA5": [t6 + tuple(6 + x for x in t6) + (12,), s6 + tuple(6 + x for x in s6) + (12,)],
        "14_6+6+2_diagA5": [t6 + tuple(6 + x for x in t6) + (12, 13), s6 + tuple(6 + x for x in s6) + (12, 13)],
        "14_6+6+2_diagA5_swap": [
            t6 + tuple(6 + x for x in t6) + (12, 13),
            s6 + tuple(6 + x for x in s6) + (12, 13),
            tuple(range(6, 12)) + tuple(range(6)) + (13, 12),
        ],
        "20_10+10_diagA5": [t10 + tuple(10 + x for x in t10), s10 + tuple(10 + x for x in s10)],
        "20_10+10_diagA5_swap": [
            t10 + tuple(10 + x for x in t10),
            s10 + tuple(10 + x for x in s10),
            tuple(range(10, 20)) + tuple(range(10)),
        ],
        "20_15+5_diagA5_wait_15+6": [t15 + tuple(15 + x for x in t6[:5]), s15 + tuple(15 + x for x in s6[:5])],
    }


def main() -> None:
    s4_oh = _cube_s4_gens(with_inversion=True)
    s4_o = _cube_s4_gens(with_inversion=False)
    a5d = _a5_diagonal_gens()

    jobs: list[tuple[int, int, str, list[tuple[int, ...]], float]] = [
        # (13, 5) geometric / diagonal candidates
        (13, 5, "A5_diag_6+6+1", a5d["13_6+6+1_diagA5"], 25.0),
        (13, 5, "Oh_6f+4d+3a", s4_oh["13_6f+4d+3a"], 25.0),
        (13, 5, "O_6f+4d+3a", s4_o["13_6f+4d+3a"], 25.0),
        (13, 5, "Oh_12e+1", s4_oh["13_12e+1"], 25.0),
        (13, 5, "O_12e+1", s4_o["13_12e+1"], 25.0),
        (13, 5, "Oh_8v+4d+1", s4_oh["13_8v+4d+1"], 25.0),
        (13, 5, "O_8v+4d+1", s4_o["13_8v+4d+1"], 25.0),
        # (14, 5) H1 breakthrough geometric candidates
        (14, 5, "Heawood_336", _heawood_gens(include_polarity=True), 25.0),
        (14, 5, "Fano_PSL2_7_168", _heawood_gens(include_polarity=False), 25.0),
        (14, 5, "RhombicDodec_Oh_8v+6f", s4_oh["14_8v+6f"], 25.0),
        (14, 5, "RhombicDodec_O_8v+6f", s4_o["14_8v+6f"], 25.0),
        (14, 5, "Oh_12e+2", s4_oh["14_12e+2"], 25.0),
        (14, 5, "Oh_6f+6f+2", s4_oh["14_6f+6f+2"], 25.0),
        (14, 5, "A5_diag_6+6+2_swap", a5d["14_6+6+2_diagA5_swap"], 25.0),
        (14, 5, "A5_diag_6+6+2", a5d["14_6+6+2_diagA5"], 25.0),
        # (20, 6) H3 breakthrough geometric candidates
        (20, 6, "Johnson_J63_S6_720", _s6_on_triples_gens(alternating=False), 30.0),
        (20, 6, "Johnson_J63_A6_360", _s6_on_triples_gens(alternating=True), 30.0),
        (20, 6, "Dodecahedron_Ih_120", _dodecahedron_gens(with_inversion=True), 30.0),
    ]

    records = []
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(__file__).resolve().parents[1] / "work"
    work_dir.mkdir(parents=True, exist_ok=True)

    for n, d, gname, gens, tlim in jobs:
        r = search_group_invariant_witness(n, d, gens, gname, time_limit_sec=tlim)
        # Fix status label mapping for scipy milp (2 = INFEASIBLE, 1 = TIME_LIMIT)
        st = r.status
        if st == "UNKNOWN_STATUS_2":
            st = "INFEASIBLE"
        elif st == "UNKNOWN_STATUS_1":
            st = "TIMEOUT"
        v_str = (
            f"deg={r.verdict.degree}, s={r.verdict.max_sensitivity}, exp={r.verdict.exponent:.5f}, beats={r.verdict.beats_kushilevitz}"
            if r.verdict
            else ""
        )
        print(
            f"[n={n:2d}, d={d}] {gname:24s} | val_orb={r.num_value_orbits:5d}, mon_orb={r.num_monomial_orbits:4d} "
            f"| {st:14s} ({r.elapsed_sec:5.2f}s) {v_str}",
            flush=True,
        )
        records.append(
            {
                "n": n,
                "d": d,
                "group": gname,
                "val_orb": r.num_value_orbits,
                "mon_orb": r.num_monomial_orbits,
                "status": st,
                "elapsed": round(r.elapsed_sec, 4),
                "beats_kushilevitz": r.verdict.beats_kushilevitz if r.verdict else False,
            }
        )
        if r.status == "FOUND" and r.truth_table is not None and r.verdict is not None:
            cpath = cert_dir / f"geom_{n}_{d}_{gname}.json"
            cpath.write_text(
                json.dumps(
                    {
                        "n": n,
                        "d": d,
                        "group": gname,
                        "verdict": r.verdict.__dict__,
                        "orbit_poly_coeffs": r.orbit_poly_coeffs,
                        "truth_table": r.truth_table,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            if r.verdict.beats_kushilevitz:
                print(f"!!! BREAKTHROUGH WITNESS CERTIFIED: {cpath} !!!", flush=True)

    (work_dir / "tier0_geometric_search.json").write_text(json.dumps(records, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
