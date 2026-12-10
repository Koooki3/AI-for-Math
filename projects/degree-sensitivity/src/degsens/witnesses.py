"""Exact verified baseline Boolean witnesses for Project A (DegreeSensitivity).

Every witness f: {0,1}^n -> {0,1} satisfies:
  f(0^n) = 0, f(e_i) = 1 for all i in [n], and deg_R(f) <= d.
"""
from __future__ import annotations

from mri.certificates import BooleanWitnessVerdict, inverse_mobius_int, verify_boolean_witness


def compose_truth_tables(outer_tt: list[int], n_out: int, inner_tt: list[int], n_in: int) -> list[int]:
    """Exact block composition (outer o inner) on n_out * n_in variables."""
    total_n = n_out * n_in
    in_mask_full = (1 << n_in) - 1
    out = [0] * (1 << total_n)
    for x in range(1 << total_n):
        y = 0
        tmp = x
        for block in range(n_out):
            if inner_tt[tmp & in_mask_full]:
                y |= 1 << block
            tmp >>= n_in
        out[x] = outer_tt[y]
    return out


def witness_1_1() -> tuple[int, int, list[int]]:
    """Trivial (n=1, d=1, s=1): f(x1) = x1."""
    return 1, 1, [0, 1]


def witness_3_2() -> tuple[int, int, list[int]]:
    """Exact (n=3, d=2, s=3): f(x) = x1+x2+x3 - x1x2 - x2x3 - x1x3 = [|x| in {1,2}]."""
    tt = [1 if mask.bit_count() in (1, 2) else 0 for mask in range(1 << 3)]
    return 3, 2, tt


def witness_6_3_kushilevitz() -> tuple[int, int, list[int]]:
    """Classic Kushilevitz (n=6, d=3, s=6) hemi-icosahedron Boolean function."""
    triangles = (
        (0, 1, 2),
        (0, 2, 3),
        (0, 3, 4),
        (0, 4, 5),
        (0, 5, 1),
        (1, 2, 4),
        (2, 3, 5),
        (3, 4, 1),
        (4, 5, 2),
        (5, 1, 3),
    )
    coeffs = [0] * (1 << 6)
    for i in range(6):
        coeffs[1 << i] = 1
    for i in range(6):
        for j in range(i + 1, 6):
            coeffs[(1 << i) | (1 << j)] = -1
    for a, b, c in triangles:
        coeffs[(1 << a) | (1 << b) | (1 << c)] = 1
    return 6, 3, inverse_mobius_int(coeffs, 6)


def witness_9_4() -> tuple[int, int, list[int]]:
    """Exact (n=9, d=4, s=9) via composition (3,2) o (3,2)."""
    n3, _, tt3 = witness_3_2()
    return 9, 4, compose_truth_tables(tt3, n3, tt3, n3)


def verify_all_baselines() -> dict[str, BooleanWitnessVerdict]:
    results: dict[str, BooleanWitnessVerdict] = {}
    for name, fn in (
        ("w_1_1", witness_1_1),
        ("w_3_2", witness_3_2),
        ("w_6_3_kushilevitz", witness_6_3_kushilevitz),
        ("w_9_4", witness_9_4),
    ):
        n, d, tt = fn()
        verdict = verify_boolean_witness(tt, n, claimed_max_degree=d)
        if not verdict.valid or verdict.sensitivity_origin != n or verdict.degree != d:
            raise AssertionError(f"Baseline {name} failed exact verification: {verdict}")
        results[name] = verdict
    return results
