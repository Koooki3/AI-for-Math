"""Generate 7 exact pseudo-Boolean (.opb) files for ALL 7 exhaustive subcases of R_Delta = 4 (Profile A, e = 0)
to run alongside the 6 Profile B (R_Delta = 2) OPB files under RoundingSat + VeriPB 3.0.2 on MLDA!
"""

from __future__ import annotations

from pathlib import Path
import certify_tier7_profileB_veripb as cpb


def build_opb_R4(name: str, u1_fixed: list[int], cnt_pos2: int, cnt_neg1: int) -> tuple[str, dict]:
    N = cpb.N
    TRIPLES = cpb.TRIPLES
    PAIRS = cpb.PAIRS
    PAIR_IDX = cpb.PAIR_IDX
    U1_VALS = cpb.U1_VALS
    U3_VALS = cpb.U3_VALS

    def v_x1(i: int, vi: int) -> int:
        return 1 + i * 4 + vi

    base_x3 = 1 + N * 4
    def v_x3(t: int, vi: int) -> int:
        return base_x3 + t * 4 + vi

    base_dp = base_x3 + len(TRIPLES) * 4
    def v_dp(p: int) -> int:
        return base_dp + p

    base_w3 = base_dp + len(PAIRS)
    def v_w3p(t: int) -> int:
        return base_w3 + 2 * t

    def v_w3n(t: int) -> int:
        return base_w3 + 2 * t + 1

    n_vars = base_w3 + 2 * len(TRIPLES) - 1
    lines: list[str] = []

    def add_eq(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{cpb.fmt_pb_terms(terms)} = {rhs} ;")

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{cpb.fmt_pb_terms(terms)} >= {rhs} ;")

    for i in range(N):
        add_eq([(1, v_x1(i, vi)) for vi in range(4)], 1)
        add_eq([(1, v_x1(i, U1_VALS.index(u1_fixed[i])))], 1)
    for t in range(len(TRIPLES)):
        add_eq([(1, v_x3(t, vi)) for vi in range(4)], 1)

    add_eq([(v, v_x3(t, vi)) for t in range(len(TRIPLES)) for vi, v in enumerate(U3_VALS) if v != 0], 18)
    add_eq([(1, v_x3(t, U3_VALS.index(2))) for t in range(len(TRIPLES))], cnt_pos2)
    add_eq([(1, v_x3(t, U3_VALS.index(-1))) for t in range(len(TRIPLES))], cnt_neg1)

    for i in range(N):
        terms = [(v, v_x1(i, vi)) for vi, v in enumerate(U1_VALS) if v != 0]
        for t_i, tri in enumerate(TRIPLES):
            if i in tri:
                for vi, v in enumerate(U3_VALS):
                    if v != 0:
                        terms.append((v, v_x3(t_i, vi)))
        add_eq(terms, 4)

    for p_i, (a, b) in enumerate(PAIRS):
        terms = []
        for t_i, tri in enumerate(TRIPLES):
            if a in tri and b in tri:
                for vi, v in enumerate(U3_VALS):
                    if v != 0:
                        terms.append((v, v_x3(t_i, vi)))
        terms.append((-2, v_dp(p_i)))
        add_eq(terms, 0)

    for t_i, (a, b, c) in enumerate(TRIPLES):
        terms = [
            (1, v_dp(PAIR_IDX[(a, b)])),
            (1, v_dp(PAIR_IDX[(a, c)])),
            (1, v_dp(PAIR_IDX[(b, c)])),
        ]
        for vi, v in enumerate(U3_VALS):
            if v != 0:
                terms.append((-v, v_x3(t_i, vi)))
        terms.append((-1, v_w3p(t_i)))
        terms.append((1, v_w3n(t_i)))
        add_eq(terms, 2)
        add_ge([(-1, v_w3p(t_i)), (-1, v_w3n(t_i))], -1)

    add_eq([(1, v_w3p(t_i)) for t_i in range(len(TRIPLES))] + [(-1, v_w3n(t_i)) for t_i in range(len(TRIPLES))], -105)

    neq = sum(1 for ln in lines if " = " in ln)
    header = f"* #variable= {n_vars} #constraint= {len(lines)} #equal= {neq} intsize= 32\n"
    return header + "\n".join(lines) + "\n", {"n_vars": n_vars, "n_constraints": len(lines)}


def main() -> None:
    out_dir = Path("projects/degree-sensitivity/work/tier7-pb")
    out_dir.mkdir(parents=True, exist_ok=True)
    specs = [
        ("profileA_R4_R1_4_R3_0_pos1_neg2", [1, -2] + [-1] * 9, 0, 0),
        ("profileA_R4_R1_4_R3_0_two_neg2", [-2, -2, 0, 0, 0] + [-1] * 6, 0, 0),
        ("profileA_R4_R1_2_R3_2_pos2", [-2, 0, 0] + [-1] * 8, 1, 0),
        ("profileA_R4_R1_2_R3_2_neg1", [-2, 0, 0] + [-1] * 8, 0, 1),
        ("profileA_R4_R1_0_R3_4_two_pos2", [0] + [-1] * 10, 2, 0),
        ("profileA_R4_R1_0_R3_4_pos2_neg1", [0] + [-1] * 10, 1, 1),
        ("profileA_R4_R1_0_R3_4_two_neg1", [0] + [-1] * 10, 0, 2),
    ]
    for name, u1_vec, c2, cm1 in specs:
        txt, meta = build_opb_R4(name, u1_vec, c2, cm1)
        (out_dir / f"{name}.opb").write_text(txt, encoding="utf-8")
        print(f"Wrote {name}.opb: vars={meta['n_vars']}, constraints={meta['n_constraints']}")


if __name__ == "__main__":
    main()
