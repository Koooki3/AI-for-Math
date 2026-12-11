"""Generate exact CNF (DIMACS) and OPB instances for the Branch B + FAC 8-block covering hypergraph problem:
Can 8 subsets T_0, ..., T_7 of I = {0..11} with sizes `sizes` (sum <= 38 for FAC, or 40 without FAC)
cover ALL 60 non-matching pairs of K_12 minus M = {(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)}?!

Variables:
  x_{b, v} (1..96): vertex v in {0..11} is in block b in {0..7}.
  y_{b, pi} (97..576): pair pi = (i, j) is covered by block b: y_{b,pi} -> x_{b,i} AND y_{b,pi} -> x_{b,j}.
  Cardinality constraints (sum_v x_{b,v} == s_b, sum_b x_{b,v} >= 3) encoded cleanly via sequential counter (Sinz)
  or OPB for RoundingSat!
Let's emit OPB files (super tiny, ~580 vars!) for:
  1. [5,5,5,5,5,5,5,5] (sum 40, no FAC)
  2. [5,5,5,5,5,5,5,3] (sum 38, FAC, both defects in same block)
  3. [5,5,5,5,5,5,4,4] (sum 38, FAC, defects in two blocks)
  4. [5,5,5,5,5,5,4,3] (sum 37, FAC)
  5. [5,5,5,5,5,4,4,4] (sum 37, FAC)
Notice: by monotonicity, if [5,5,5,5,5,5,5,3] AND [5,5,5,5,5,5,4,4] are BOTH UNSAT,
then EVERY Branch B + FAC 8-block covering hypergraph is UNSAT!!
"""

from __future__ import annotations

import itertools
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "work" / "tier12-branchB-cover"
OUT.mkdir(parents=True, exist_ok=True)


def write_opb(name: str, sizes: list[int]) -> Path:
    matching = {(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)}
    req_pairs = [p for p in itertools.combinations(range(12), 2) if p not in matching]
    assert len(req_pairs) == 60
    n_b = len(sizes)

    def x_var(b: int, v: int) -> str:
        return f"x{b * 12 + v + 1}"

    def y_var(b: int, pi: int) -> str:
        return f"x{n_b * 12 + b * 60 + pi + 1}"

    lines = []
    # Exact block sizes
    for b, s in enumerate(sizes):
        lhs = " ".join(f"+1 {x_var(b, v)}" for v in range(12))
        lines.append(f"{lhs} = {s} ;")
    # Every vertex in I has deg >= 3
    for v in range(12):
        lhs = " ".join(f"+1 {x_var(b, v)}" for b in range(n_b))
        lines.append(f"{lhs} >= 3 ;")
    # y_{b,pi} <= x_{b,i} and y_{b,pi} <= x_{b,j}  <=>  -1 y + 1 x >= 0
    for b in range(n_b):
        for pi, (i, j) in enumerate(req_pairs):
            yv = y_var(b, pi)
            lines.append(f"+1 {x_var(b, i)} -1 {yv} >= 0 ;")
            lines.append(f"+1 {x_var(b, j)} -1 {yv} >= 0 ;")
    # Every required pair covered by >= 1 block
    for pi in range(60):
        lhs = " ".join(f"+1 {y_var(b, pi)}" for b in range(n_b))
        lines.append(f"{lhs} >= 1 ;")

    # Lossless symmetry breaking:
    # 1. Last block (smallest size s_7) contains vertex 0 (wait: only if s_7 > 0, YES! Vertex orbits of M are transitive!).
    #    Even better: in [5,5,5,5,5,5,5,3], block 7 has size 3. Either it contains a matching pair {0,1} + {2},
    #    or three vertices from distinct pairs {0, 2, 4}! Wait — keep symmetry breaking 100% single-vertex lossless:
    #    WLOG vertex 0 is in block 7 (the unique size-3 block, or one of the size-4 blocks in [5^6,4,4], or block 0 in [5^8]).
    lines.append(f"+1 {x_var(7, 0)} >= 1 ;")
    # 2. Lex-ordering among blocks of equal size? Skip to keep OPB 100% transparent, or add simple pair-count order!
    header = f"* #variable= {n_b * 12 + n_b * 60} #constraint= {len(lines)}\n"
    p = OUT / f"{name}.opb"
    p.write_text(header + "\n".join(lines) + "\n", encoding="utf-8")
    return p


def main() -> None:
    for name, sizes in [
        ("cover_5x8_sum40", [5, 5, 5, 5, 5, 5, 5, 5]),
        ("cover_5x7_3_sum38", [5, 5, 5, 5, 5, 5, 5, 3]),
        ("cover_5x6_4x2_sum38", [5, 5, 5, 5, 5, 5, 4, 4]),
    ]:
        p = write_opb(name, sizes)
        print(f"Wrote {p}")


if __name__ == "__main__":
    main()
