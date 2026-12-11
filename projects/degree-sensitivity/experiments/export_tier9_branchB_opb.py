#!/usr/bin/env python3
"""Export exact OPB instances for Track A S_2=90 Branch B conditional 8-block hypergraphs
so MLDA RoundingSat+VeriPB decides all 6 conditional configs in < 5 seconds!
"""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier9-trackA" / "branchB_opb"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def export_branch_b_opb(name: str, sizes: list[int]) -> dict:
    M6 = {(2 * r, 2 * r + 1) for r in range(6)}
    req_pairs = [
        (u, v) for u in range(12) for v in range(u + 1, 12) if (u, v) not in M6
    ]
    assert len(req_pairs) == 60
    B = 8
    nX = B * 12  # x[b, v] = b*12 + v + 1 (1..96)
    nP = len(req_pairs)  # y[b, pi] = 96 + b*60 + pi + 1 (97..576)
    n_vars = nX + B * nP
    lines: list[str] = []

    def xvar(b: int, v: int) -> int:
        return b * 12 + v + 1

    def yvar(b: int, pi: int) -> int:
        return nX + b * nP + pi + 1

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        s = " ".join(f"{'+' if c >= 0 else ''}{c} x{v}" for c, v in terms if c != 0)
        lines.append(f"{s} >= {rhs} ;")

    # Block size limits: sum_v (-x[b,v]) >= -sizes[b]
    for b in range(B):
        add_ge([(-1, xvar(b, v)) for v in range(12)], -sizes[b])
    # y[b,p] <= x[b,u], y[b,p] <= x[b,v]
    for b in range(B):
        for pi, (u, v) in enumerate(req_pairs):
            yv = yvar(b, pi)
            add_ge([(1, xvar(b, u)), (-1, yv)], 0)
            add_ge([(1, xvar(b, v)), (-1, yv)], 0)
    # Every required pair covered: sum_b y[b,p] >= 1
    for pi in range(nP):
        add_ge([(1, yvar(b, pi)) for b in range(B)], 1)

    header = f"* #variable= {n_vars} #constraint= {len(lines)} #equal= 0 intsize= 32\n"
    p = OUT_DIR / f"{name}.opb"
    p.write_text(header + "\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return {"name": name, "sizes": sizes, "n_vars": n_vars, "n_constraints": len(lines)}


def main() -> None:
    configs = [
        ("cond_n3eq0_D_sep_44555555", [4, 4, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq0_D_same_35555555", [3, 5, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_34455555", [3, 4, 4, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_33555555", [3, 3, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_24555555", [2, 4, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_15555555", [1, 5, 5, 5, 5, 5, 5, 5]),
    ]
    for name, sizes in configs:
        print(export_branch_b_opb(name, sizes))


if __name__ == "__main__":
    main()
