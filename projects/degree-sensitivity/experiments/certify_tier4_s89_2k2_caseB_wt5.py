"""Enhance the 24 SAT orbits of 2K_2 Case B with exact 35-variable weight-5 ternary derivative bounds
-1 <= Delta_{d_1} h(1_S) <= +1 for all C(13, 5) = 1,287 5-sets S subset {0..12}."""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_tier4_s89_2k2 as c2k2
import certify_tier4_s89_2k2_caseB as c2k2B
import certify_tier4_sphere_links as cert7

SAT_24 = [
    ("S2_sp02_v8", 0), ("S2_sp02_v8", 2), ("S2_sp02_v8", 4), ("S2_sp02_v8", 5),
    ("S2_sp02_v8", 7), ("S2_sp02_v8", 8), ("S2_sp02_v8", 10), ("S2_sp02_v8", 12),
    ("S2_sp02_v8", 13), ("S2_sp02_v8", 14), ("S2_sp02_v8", 15), ("S2_sp02_v8", 16),
    ("S2_sp02_v8", 17), ("S2_sp02_v8", 18),
    ("S2_sp03_v9", 0), ("S2_sp03_v9", 2), ("S2_sp03_v9", 3), ("S2_sp03_v9", 4),
    ("S2_sp03_v9", 7), ("S2_sp03_v9", 8), ("S2_sp03_v9", 9), ("S2_sp03_v9", 10),
    ("S2_sp03_v9", 12), ("S2_sp03_v9", 13),
]


def main() -> None:
    links = cert7.enumerate_all_7_links()
    orbits = c2k2B.exact_caseB_orbits_all_7(links)
    orb_map = {(o["link_name"], o["orbit_id"]): o for o in orbits}
    target_orbs = [orb_map[k] for k in SAT_24]
    assert len(target_orbs) == 24

    out_dir = Path("projects/degree-sensitivity/work/tier4-s89-2k2-caseB-wt5")
    out_dir.mkdir(parents=True, exist_ok=True)
    # First generate the base 24 OPBs using the exact same generator
    base_paths = c2k2B.generate_caseB_7manifold_opbs(links, target_orbs, out_dir)

    verts, pairs, triples, quads, pair_idx, _, _, _ = c2k2._base_indexing()
    triple_idx = {t: i for i, t in enumerate(triples)}
    quad_idx = {q: i for i, q in enumerate(quads)}
    n_quads, n_pairs, n_triples = len(quads), len(pairs), len(triples)
    total_vars = n_quads + 2 * n_pairs + 2 * n_triples + 1

    def x_var(qi: int) -> int: return 1 + qi
    def t_var(pi: int) -> int: return 1 + n_quads + n_pairs + pi
    def s0_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti
    def s1_var(ti: int) -> int: return 1 + n_quads + 2 * n_pairs + 2 * ti + 1

    fives = list(itertools.combinations(verts, 5))
    assert len(fives) == 1287

    for orb, opb_path in zip(target_orbs, base_paths):
        w_star = orb["w_star"]
        rem_edge = tuple(orb["rem_edge"])
        existing = opb_path.read_text(encoding="utf-8").splitlines()
        body = existing[1:]
        extra: list[str] = []
        for S in fives:
            # D(S) = -sum x_q + sum (s0_T + s1_T) + 2*sum t_P - 26 + 3*(w* in S) + 2*(e* subset S)
            # Constraint: -1 <= D(S) <= +1
            # Let L(S) = -sum x_q + sum (s0_T + s1_T) + 2*sum t_P
            # Let C(S) = 26 - 3*(w* in S) - 2*(e* subset S)
            # Then D(S) = L(S) - C(S) in [-1, +1]  <==>  L(S) >= C(S) - 1  AND  -L(S) >= -C(S) - 1
            const = 26 - 3 * int(w_star in S) - 2 * int(rem_edge[0] in S and rem_edge[1] in S)
            terms: list[tuple[int, int]] = []
            for q in itertools.combinations(S, 4):
                terms.append((-1, x_var(quad_idx[q])))
            for t in itertools.combinations(S, 3):
                ti = triple_idx[t]
                terms.append((1, s0_var(ti)))
                terms.append((1, s1_var(ti)))
            for p in itertools.combinations(S, 2):
                terms.append((2, t_var(pair_idx[p])))
            s_pos = " ".join(f"{c:+d} x{v}" for c, v in terms)
            s_neg = " ".join(f"{-c:+d} x{v}" for c, v in terms)
            extra.append(f"{s_pos} >= {const - 1} ;")
            extra.append(f"{s_neg} >= {-const - 1} ;")

        all_lines = body + extra
        with opb_path.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(f"* #variable= {total_vars} #constraint= {len(all_lines)} #equal= 0 intsize= 32\n")
            for ln in all_lines:
                fh.write(ln + "\n")

    print(f"Enhanced {len(base_paths)} Case B OPBs with 2*1287 exact weight-5 ternary constraints in {out_dir}")
    with (out_dir / "sat24_manifest.json").open("w", encoding="utf-8") as fh:
        json.dump(target_orbs, fh, indent=2)


if __name__ == "__main__":
    main()
