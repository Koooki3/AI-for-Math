r"""Tier-13 Branch (B) + FAC Global 8-Block Covering + Weight-10 Convolution Probe (OPB + HiGHS).

Tests whether adding the Tier-13 Branch (B) Weight-10 Convolution Capacity Obstructions:
  (A) m_U <= 4 for all 10-subsets U (equivalently: every 5 blocks have union size >= 11)
  (B) Disjoint-Pair Third-Support: if A_a cap A_b = empty, then exists c != a, b with A_c subset A_a cup A_b
to the 8-block Branch (B) + FAC covering hypergraph model makes it UNSAT or tightly constrains all solutions,
and if SAT, inspects the exact structure of solutions (intersecting vs disjoint pairs, forced positives,
and compatibility with SNTC + 2-adic boundary!).
"""
from __future__ import annotations

import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier13-branchB"
OUT_DIR.mkdir(parents=True, exist_ok=True)


class OPBBuilder:
    def __init__(self) -> None:
        self.nvars = 0
        self.constraints: list[str] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add_ge(self, terms: list[tuple[int, int]], rhs: int) -> None:
        parts = []
        for c, v in terms:
            sign = "+" if c >= 0 else "-"
            parts.append(f"{sign}{abs(c)} x{v}")
        self.constraints.append(" ".join(parts) + f" >= {rhs} ;")

    def add_le(self, terms: list[tuple[int, int]], rhs: int) -> None:
        self.add_ge([(-c, v) for c, v in terms], -rhs)

    def add_eq(self, terms: list[tuple[int, int]], rhs: int) -> None:
        self.add_ge(terms, rhs)
        self.add_le(terms, rhs)

    def write(self, path: Path) -> None:
        header = f"* #variable= {self.nvars} #constraint= {len(self.constraints)}\n"
        path.write_text(header + "\n".join(self.constraints) + "\n", encoding="utf-8", newline="\n")


def build_branchB_w10_opb(
    name: str,
    require_mU_le_4: bool,
    require_disj_3rd: bool,
    forbid_all_disjoint: bool = False,
    require_one_disjoint: bool = False,
    require_no_triple_cover_of_defect: bool = False,
) -> tuple[Path, dict]:
    """Encode 8 distinct 5-blocks A_0..A_7 on [14] = I (0..11) cup D (12, 13):
    - |A_b| = 5
    - Every v in I has r_v >= 3; every v in D has r_v >= 1 (FAC)
    - WLOG uncovered pairs of I subset M_6 = {(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)},
      so all 60 non-matching pairs of I are covered by >= 1 block.
    - Symmetry breaking (lossless): r_12 >= r_13, 12 in A_0.
    - If require_mU_le_4: every 5 blocks have union >= 11 (exact m_U <= 4 for all 10-sets U!).
    - If require_disj_3rd: whenever A_a cap A_b = empty, exists c != a, b with A_c subset A_a cup A_b.
    """
    opb = OPBBuilder()
    x = [[opb.new_var() for _ in range(14)] for _ in range(8)]

    # Block sizes = 5
    for b in range(8):
        opb.add_eq([(1, x[b][v]) for v in range(14)], 5)

    # Vertex degrees: r_v >= 3 on I, r_v >= 1 on D
    for v in range(12):
        opb.add_ge([(1, x[b][v]) for b in range(8)], 3)
    for v in (12, 13):
        opb.add_ge([(1, x[b][v]) for b in range(8)], 1)

    # Lossless symmetry breaking on defect vertices D = {12, 13}
    opb.add_ge([(1, x[b][12]) for b in range(8)] + [(-1, x[b][13]) for b in range(8)], 0)
    opb.add_ge([(1, x[0][12])], 1)

    # Pairwise distinct blocks: for a < b, sum_v (x[a][v] AND x[b][v]) <= 4
    inter = {}
    disj = {}
    for a in range(8):
        for b in range(a + 1, 8):
            ivars = []
            for v in range(14):
                iv = opb.new_var()
                # iv <=> x[a][v] AND x[b][v]
                opb.add_ge([(1, x[a][v]), (-1, iv)], 0)
                opb.add_ge([(1, x[b][v]), (-1, iv)], 0)
                opb.add_ge([(-1, x[a][v]), (-1, x[b][v]), (1, iv)], -1)
                ivars.append(iv)
            inter[(a, b)] = ivars
            # Distinct blocks => intersection <= 4
            opb.add_le([(1, iv) for iv in ivars], 4)

            # d <=> sum(ivars) == 0
            d = opb.new_var()
            # d = 1 => sum(ivars) = 0  <=>  5 d + sum(ivars) <= 5
            opb.add_le([(5, d)] + [(1, iv) for iv in ivars], 5)
            # d = 0 => sum(ivars) >= 1 <=> d + sum(ivars) >= 1
            opb.add_ge([(1, d)] + [(1, iv) for iv in ivars], 1)
            disj[(a, b)] = d

    if forbid_all_disjoint:
        for d in disj.values():
            opb.add_le([(1, d)], 0)
    if require_one_disjoint:
        opb.add_ge([(1, d) for d in disj.values()], 1)

    # Cover all 60 non-matching pairs of I
    matching = {(2 * k, 2 * k + 1) for k in range(6)}
    for u in range(12):
        for v in range(u + 1, 12):
            if (u, v) in matching:
                continue
            pvars = []
            for b in range(8):
                p = opb.new_var()
                opb.add_ge([(1, x[b][u]), (-1, p)], 0)
                opb.add_ge([(1, x[b][v]), (-1, p)], 0)
                pvars.append(p)
            opb.add_ge([(1, p) for p in pvars], 1)

    # Constraint (B): Disjoint-Pair Third-Support
    if require_disj_3rd:
        for a in range(8):
            for b in range(a + 1, 8):
                sub_vars = []
                for c in range(8):
                    if c == a or c == b:
                        continue
                    sc = opb.new_var()
                    # sc = 1 => for every v, x[c][v] <= x[a][v] + x[b][v]
                    # Linearized: x[a][v] + x[b][v] - x[c][v] - sc >= -1
                    for v in range(14):
                        opb.add_ge([(1, x[a][v]), (1, x[b][v]), (-1, x[c][v]), (-1, sc)], -1)
                    sub_vars.append(sc)
                # disj[a,b] = 1 => sum(sub_vars) >= 1  <=>  sum(sub_vars) - disj[a,b] >= 0
                opb.add_ge([(1, s) for s in sub_vars] + [(-1, disj[(a, b)])], 0)

    # Constraint (A): Every 5 blocks have union size >= 11 (exact m_U <= 4 for all |U|=10)
    if require_mU_le_4:
        for S in combinations(range(8), 5):
            uvars = []
            for v in range(14):
                uv = opb.new_var()
                # uv <= sum_{b in S} x[b][v]
                opb.add_ge([(1, x[b][v]) for b in S] + [(-1, uv)], 0)
                uvars.append(uv)
            opb.add_ge([(1, u) for u in uvars], 11)

    # Also enforce Irreducibility directly (every block has a Private Isolated Pair — M4 theorem!)
    # Not needed if redundant, skip to keep encoding small and fast.

    out_path = OUT_DIR / f"{name}.opb"
    opb.write(out_path)
    meta = {
        "name": name,
        "nvars": opb.nvars,
        "nconstraints": len(opb.constraints),
        "x_vars": x,
    }
    return out_path, meta


def main() -> None:
    specs = [
        ("tier13_branchB_baseline", False, False, False, False),
        ("tier13_branchB_w10_full", True, True, False, False),
        ("tier13_branchB_w10_intersecting", True, True, True, False),
        ("tier13_branchB_w10_has_disj", True, True, False, True),
    ]
    manifest = []
    for name, m4, d3, no_disj, has_disj in specs:
        p, meta = build_branchB_w10_opb(name, m4, d3, no_disj, has_disj)
        manifest.append({"name": name, "path": str(p), "nvars": meta["nvars"], "nconstraints": meta["nconstraints"]})
    (OUT_DIR / "opb_manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8", newline="\n")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
