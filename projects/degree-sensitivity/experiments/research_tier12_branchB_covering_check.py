"""CRITICAL PROBE: Does ANY 8-block covering hypergraph A on 12 isolated vertices I exist for:
  - Branch B + FAC ((0, 0, 8)): 8 blocks T_1..T_8 subset [14] of size 5, covering d1 and d2 (so sum |T cap I| <= 38),
    such that the uncovered pairs inside I form a MATCHING (WLOG subset of {(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)})?!
  - ALSO test WITHOUT FAC (sum |T cap I| <= 40, i.e., 8 blocks of size 5 inside I)!

Fixing the uncovered matching to be a subset of {(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)}
means EVERY non-matching pair (60 pairs!) MUST be covered by at least one of the 8 blocks!
Let's solve this exact symmetry-broken MILP for all possible block-size profiles in I!
"""

from __future__ import annotations

import itertools
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix


def test_block_sizes(sizes: list[int], time_limit: float = 15.0) -> dict:
    """Given 8 block sizes s_0 >= ... >= s_7 <= 5 inside I = {0..11},
    check if there exist 8 subsets T_b subset I of size s_b covering ALL 60 pairs
    of K_12 minus the perfect matching M = {(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)}!
    (Notice: any matching of size <= 6 is a subset of M up to relabeling of I,
     so covering all 60 non-M pairs is NECESSARY AND SUFFICIENT for uncovered pairs to form a matching!)
    """
    matching = {(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)}
    req_pairs = [p for p in itertools.combinations(range(12), 2) if p not in matching]
    assert len(req_pairs) == 60

    n_b = len(sizes)
    n_x = n_b * 12
    n_y = n_b * 60
    n_vars = n_x + n_y

    def x_id(b: int, v: int) -> int:
        return b * 12 + v

    def y_id(b: int, pi: int) -> int:
        return n_x + b * 60 + pi

    rows, cols, vals, lb, ub = [], [], [], [], []
    rid = 0

    def add_row(terms: list[tuple[int, float]], lo: float, hi: float) -> None:
        nonlocal rid
        for c, v in terms:
            rows.append(rid); cols.append(c); vals.append(v)
        lb.append(lo); ub.append(hi); rid += 1

    # Block sizes exact
    for b, s in enumerate(sizes):
        add_row([(x_id(b, v), 1.0) for v in range(12)], float(s), float(s))

    # Vertex degrees >= 3
    for v in range(12):
        add_row([(x_id(b, v), 1.0) for b in range(n_b)], 3.0, float(n_b))

    # y_{b, pi} <= x_{b, i}, y_{b, pi} <= x_{b, j}
    for b in range(n_b):
        for pi, (i, j) in enumerate(req_pairs):
            add_row([(y_id(b, pi), 1.0), (x_id(b, i), -1.0)], -np.inf, 0.0)
            add_row([(y_id(b, pi), 1.0), (x_id(b, j), -1.0)], -np.inf, 0.0)

    # Cover every one of the 60 required pairs!
    for pi in range(60):
        add_row([(y_id(b, pi), 1.0) for b in range(n_b)], 1.0, float(n_b))

    # Strong symmetry breaking on block 0 (WLOG contains 0, 2, 4, ...)
    # Wait: even better, WLOG block 0 (size s_0) contains vertex 0!
    add_row([(x_id(0, 0), 1.0)], 1.0, 1.0)
    # And WLOG vertex 0 is in blocks 0, 1, 2 (if all blocks of same size, wait: only safe if s_0=s_1=s_2, skip for generality)

    A = csc_matrix((vals, (rows, cols)), shape=(rid, n_vars))
    t0 = time.time()
    res = milp(
        c=np.zeros(n_vars),
        integrality=np.ones(n_vars),
        bounds=Bounds(np.zeros(n_vars), np.ones(n_vars)),
        constraints=LinearConstraint(A, lb, ub),
        options={"time_limit": time_limit, "disp": False},
    )
    dt = time.time() - t0
    status = "SAT" if res.status == 0 else ("UNSAT" if res.status == 2 else f"OTHER({res.status})")
    blocks = None
    uncovered = None
    if res.status == 0 and res.x is not None:
        blocks = [[v for v in range(12) if res.x[x_id(b, v)] > 0.5] for b in range(n_b)]
        uncovered = [
            p for p in itertools.combinations(range(12), 2)
            if not any(p[0] in blk and p[1] in blk for blk in blocks)
        ]
    return {"sizes": sizes, "sum": sum(sizes), "status": status, "elapsed": round(dt, 3), "blocks": blocks, "uncovered": uncovered}


def main() -> None:
    # All maximal profiles with sum <= 38 (FAC, D >= 2), plus sum = 39 (D=1), sum = 40 (D=0)!
    # Notice: if a profile with sum S is UNSAT, every smaller profile is UNSAT!
    # The maximal profiles for sum = 38 are:
    #   [5, 5, 5, 5, 5, 5, 5, 3]  (7 fives, 1 three -> L = 73, one block has both d1, d2)
    #   [5, 5, 5, 5, 5, 5, 4, 4]  (6 fives, 2 fours -> L = 72, two blocks have d1 and d2 separately)
    # For sum = 37: [5,5,5,5,5,5,4,3], [5,5,5,5,5,4,4,4]
    # For sum = 36: [5,5,5,5,5,5,3,3], [5,5,5,5,5,4,4,3], [5,5,5,5,4,4,4,4]
    profiles = [
        [5, 5, 5, 5, 5, 5, 5, 5],  # sum 40 (no FAC, D=0)
        [5, 5, 5, 5, 5, 5, 5, 4],  # sum 39 (D=1)
        [5, 5, 5, 5, 5, 5, 5, 3],  # sum 38 (FAC, D=2, same block)
        [5, 5, 5, 5, 5, 5, 4, 4],  # sum 38 (FAC, D=2, diff blocks)
        [5, 5, 5, 5, 5, 5, 4, 3],  # sum 37 (FAC, D=3)
        [5, 5, 5, 5, 5, 4, 4, 4],  # sum 37 (FAC, D=3)
        [5, 5, 5, 5, 5, 5, 3, 3],  # sum 36 (FAC, D=4)
        [5, 5, 5, 5, 5, 4, 4, 3],  # sum 36 (FAC, D=4)
        [5, 5, 5, 5, 4, 4, 4, 4],  # sum 36 (FAC, D=4)
    ]
    for p in profiles:
        r = test_block_sizes(p, time_limit=10.0)
        print(f"sizes={p} (sum={r['sum']}): {r['status']:8s} ({r['elapsed']:5.2f}s) uncovered={r['uncovered']}")
        if r["blocks"]:
            print(f"  blocks={r['blocks']}")


if __name__ == "__main__":
    main()
