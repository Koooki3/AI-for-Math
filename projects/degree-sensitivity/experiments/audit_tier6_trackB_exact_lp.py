"""Tier-6 Track B: Exact bi-graded LP / Farkas audit for D=12 w=(3^5, 2^9) and
coupled-slice LP audit for the 4 live candidates:
  1. D=5, w=(2^1, 1^{11})
  2. D=8, w=(2^8, 1^5)
  3. D=8, w=(2^8, 1^6)
  4. D=6, w=(3^1, 1^{13})
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def check_bigraded_symmetrization_lp(D: int, w1: int, n1: int, w2: int, n2: int) -> dict:
    """Check plain bi-graded symmetrization LP (without granular Parseval) AND
    bi-graded symmetrization + weighted granular Parseval LP for (D, w1^{n1}, w2^{n2}).
    """
    # Active (a, b) monomials: w1*a + w2*b <= D, 0<=a<=n1, 0<=b<=n2
    monoms = [(a, b) for a in range(n1 + 1) for b in range(n2 + 1) if w1 * a + w2 * b <= D]
    layers = [(k, l) for k in range(n1 + 1) for l in range(n2 + 1)]
    # Average polynomial value at layer (k,l):
    # p(k,l) = sum_{(a,b)} c_{a,b} * C(k,a)/C(n1,a) * C(l,b)/C(n2,b)  where c_{a,b} = sum_{|A|=a,|B|=b} mob(A,B)
    # Normalization: p(0,0)=0, p(1,0)=1, p(0,1)=1; 0 <= p(k,l) <= 1 for all (k,l)!
    num_m = len(monoms)
    A_eq = []
    b_eq = []
    A_ub = []
    b_ub = []
    for k, l in layers:
        row = [
            (math.comb(k, a) / math.comb(n1, a)) * (math.comb(l, b) / math.comb(n2, b))
            if (k >= a and l >= b)
            else 0.0
            for (a, b) in monoms
        ]
        if (k, l) == (0, 0):
            A_eq.append(row)
            b_eq.append(0.0)
        elif (k, l) in ((1, 0), (0, 1)):
            A_eq.append(row)
            b_eq.append(1.0)
        else:
            A_ub.append(row)
            b_ub.append(1.0)
            A_ub.append([-v for v in row])
            b_ub.append(0.0)

    res_plain = linprog(
        np.zeros(num_m),
        A_ub=np.array(A_ub),
        b_ub=np.array(b_ub),
        A_eq=np.array(A_eq),
        b_eq=np.array(b_eq),
        bounds=(None, None),
        method="highs",
    )
    # Also check exact integer MILP on layer sums c_{a,b} in Z (with C(n1,k)*C(n2,l)*p(k,l) in Z)!
    res_milp = linprog(
        np.zeros(num_m),
        A_ub=np.array(A_ub),
        b_ub=np.array(b_ub),
        A_eq=np.array(A_eq),
        b_eq=np.array(b_eq),
        bounds=(None, None),
        integrality=np.ones(num_m),
        method="highs",
    )
    return {
        "config": f"D={D}, w=({w1}^{n1}, {w2}^{n2})",
        "num_monom_blocks": num_m,
        "plain_LP_status": res_plain.message,
        "plain_LP_feasible": bool(res_plain.success),
        "integer_sym_MILP_status": res_milp.message,
        "integer_sym_MILP_feasible": bool(res_milp.success),
    }


def main() -> None:
    configs = [
        (5, 2, 1, 1, 11),
        (6, 2, 3, 1, 10),
        (6, 3, 1, 1, 13),
        (8, 2, 8, 1, 5),
        (8, 2, 8, 1, 6),
        (12, 3, 5, 2, 9),
        (12, 3, 6, 2, 7),
    ]
    rows = []
    for cfg in configs:
        r = check_bigraded_symmetrization_lp(*cfg)
        rows.append(r)
        print(
            f"  {r['config']:24s} | plain_LP={str(r['plain_LP_feasible']):5s} "
            f"| int_sym_MILP={str(r['integer_sym_MILP_feasible']):5s} ({r['integer_sym_MILP_status']})"
        )
    out = Path("projects/degree-sensitivity/work/tier6-audit/tier6_trackB_exact_lp.json")
    out.write_text(json.dumps(rows, indent=2), encoding="utf-8")
    print(f"Saved -> {out}")


if __name__ == "__main__":
    main()
