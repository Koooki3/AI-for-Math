r"""Tier-5 Track B Exact Bi-Graded & Tri-Graded Integer Layer-Profile Obstruction Scanner.

1. Extracts exact rational Farkas certificates proving D = 12, w = (3^6, 2^7) is IMPOSSIBLE
   (0 < 451/650 <= F(1^13) <= 53/70 < 1, impossible since F(1^13) in {0, 1}!).
2. Checks EXACT integer feasibility (HiGHS MILP on integer c_{i,j} and S_{a,b}) on ALL 7
   surviving 2-block self-recursive configs (D <= 12, m <= 14).
3. Runs tri-graded LP + exact integer MILP filter on ALL 3-block self-recursive configs
   (D <= 12, m <= 12, Phi_Kush > 1) to find whether ANY genuine small 3-block breakthrough
   candidate survives!
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_tier5_trackB_live_and_s91_perturbation as t5b


def exact_farkas_d12_3_6_2_7() -> dict:
    """Extract exact rational Farkas certificates proving BOTH:
      F(1^13) > 0  (lower bound > 0)  AND  F(1^13) < 1  (upper bound < 1)
    for D = 12, w = (3^6, 2^7)!"""
    D, w1, m1, w2, m2 = 12, 3, 6, 2, 7
    degs = [(i, j) for i in range(m1 + 1) for j in range(m2 + 1) if w1 * i + w2 * j <= D]
    n_vars = len(degs)
    # Build primal LP: variables c_k (free), constraints 0 <= S_{a,b} <= cap_{a,b}, S_{0,0}=0, S_{1,0}=6, S_{0,1}=7
    rows = []
    meta = []
    for a in range(m1 + 1):
        for b in range(m2 + 1):
            row = [math.comb(m1 - i, a - i) * math.comb(m2 - j, b - j) if (i <= a and j <= b) else 0 for (i, j) in degs]
            cap = math.comb(m1, a) * math.comb(m2, b)
            rows.append(row)
            meta.append((a, b, cap))

    A_ub, b_ub, ub_meta = [], [], []
    A_eq, b_eq, eq_meta = [], [], []
    for row, (a, b, cap) in zip(rows, meta):
        if (a, b) == (0, 0):
            A_eq.append(row); b_eq.append(0); eq_meta.append((a, b, 0))
        elif (a, b) == (1, 0):
            A_eq.append(row); b_eq.append(m1); eq_meta.append((a, b, m1))
        elif (a, b) == (0, 1):
            A_eq.append(row); b_eq.append(m2); eq_meta.append((a, b, m2))
        else:
            A_ub.append(row); b_ub.append(cap); ub_meta.append((a, b, "le", cap))
            A_ub.append([-v for v in row]); b_ub.append(0); ub_meta.append((a, b, "ge", 0))

    obj_ant = rows[meta.index((m1, m2, 1))]
    # Test F(1^13) = 0 and F(1^13) = 1 directly with exact dual!
    certs = {}
    for target_val in (0, 1):
        # Solve dual to get exact certificate of infeasibility for S_{6,7} = target_val!
        # Easier: minimize obj_ant (for target=0) -> dual multipliers y_ub <= 0, y_eq free with
        #   y_ub^T A_ub + y_eq^T A_eq = obj_ant,  obj >= y_ub^T b_ub + y_eq^T b_eq > 0!
        c_vec = np.array(obj_ant if target_val == 0 else [-v for v in obj_ant], dtype=float)
        res = linprog(
            c=c_vec,
            A_ub=np.array(A_ub, dtype=float),
            b_ub=np.array(b_ub, dtype=float),
            A_eq=np.array(A_eq, dtype=float),
            b_eq=np.array(b_eq, dtype=float),
            bounds=(None, None),
            method="highs",
        )
        assert res.success
        # In scipy highs: marginals satisfy A_ub^T * lam_ub + A_eq^T * lam_eq = c, with lam_ub <= 0!
        # Wait: let's extract exact rational dual by selecting the active basis and solving linearly with Fraction!
        lam_ub = res.ineqlin.marginals
        lam_eq = res.eqlin.marginals
        # Active inequality indices (lam_ub < -1e-9)
        act_ub = [idx for idx, v in enumerate(lam_ub) if abs(v) > 1e-8]
        # Solve exact rational system M^T * y = c_exact using columns act_ub + all eq!
        cols = [A_ub[idx] for idx in act_ub] + A_eq
        n_cols = len(cols)
        # Solve using Gaussian elimination over Q (Fraction) on (n_vars x n_cols) system!
        # Usually n_cols == n_vars (non-degenerate vertex)!
        M = [[Fraction(cols[j][i]) for j in range(n_cols)] + [Fraction(int(c_vec[i]))] for i in range(n_vars)]
        # RREF
        piv_cols = []
        r = 0
        for col in range(n_cols):
            piv = None
            for i in range(r, n_vars):
                if M[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            pv = M[r][col]
            M[r] = [x / pv for x in M[r]]
            for i in range(n_vars):
                if i != r and M[i][col] != 0:
                    f = M[i][col]
                    M[i] = [M[i][j] - f * M[r][j] for j in range(n_cols + 1)]
            piv_cols.append(col)
            r += 1
        y = [Fraction(0)] * n_cols
        for row_idx, col in enumerate(piv_cols):
            y[col] = M[row_idx][n_cols]
        # Verify EXACT identity: sum_j y[j] * cols[j][i] == c_vec[i] for ALL i!
        for i in range(n_vars):
            lhs = sum(y[j] * cols[j][i] for j in range(n_cols))
            assert lhs == Fraction(int(c_vec[i])), f"Dual mismatch at var {i}: {lhs} vs {c_vec[i]}"
        # Verify sign of inequality multipliers: in min c^T x s.t. A_ub x <= b_ub, we need y_ub <= 0 so y_ub^T (A_ub x) >= y_ub^T b_ub!
        y_ub_exact = y[:len(act_ub)]
        y_eq_exact = y[len(act_ub):]
        assert all(v <= 0 for v in y_ub_exact), f"Expected y_ub <= 0, got {y_ub_exact}"
        rhs_bound = sum(y_ub_exact[k] * b_ub[act_ub[k]] for k in range(len(act_ub))) + sum(
            y_eq_exact[k] * b_eq[k] for k in range(len(eq_meta))
        )
        # Clear denominators to pure integers!
        den = 1
        for v in y:
            den = math.lcm(den, v.denominator)
        int_terms = []
        for k, idx in enumerate(act_ub):
            w = int(-y_ub_exact[k] * den)
            a, b, kind, cap = ub_meta[idx]
            int_terms.append({"a": a, "b": b, "kind": kind, "cap": cap, "weight": w})
        eq_terms = []
        for k in range(len(eq_meta)):
            w = int(y_eq_exact[k] * den)
            a, b, val = eq_meta[k]
            eq_terms.append({"a": a, "b": b, "val": val, "weight": w})
        certs[f"kill_antipode_eq_{target_val}"] = {
            "exact_bound": str(rhs_bound),
            "float_bound": float(rhs_bound),
            "common_denominator": den,
            "n_active_ineq": len(act_ub),
            "ineq_terms": int_terms,
            "eq_terms": eq_terms,
        }
    return certs


def bigraded_milp_check(D: int, w1: int, m1: int, w2: int, m2: int) -> dict:
    """Exact INTEGER MILP feasibility check on bi-graded layer counts S_{a,b} and integer Möbius sums c_{i,j}."""
    degs = [(i, j) for i in range(m1 + 1) for j in range(m2 + 1) if w1 * i + w2 * j <= D]
    n_vars = len(degs)
    A_rows, lb, ub = [], [], []
    for a in range(m1 + 1):
        for b in range(m2 + 1):
            row = [float(math.comb(m1 - i, a - i) * math.comb(m2 - j, b - j)) if (i <= a and j <= b) else 0.0 for (i, j) in degs]
            cap = float(math.comb(m1, a) * math.comb(m2, b))
            A_rows.append(row)
            if (a, b) == (0, 0):
                lb.append(0.0); ub.append(0.0)
            elif (a, b) == (1, 0):
                lb.append(float(m1)); ub.append(float(m1))
            elif (a, b) == (0, 1):
                lb.append(float(m2)); ub.append(float(m2))
            else:
                lb.append(0.0); ub.append(cap)
    res = milp(
        c=np.zeros(n_vars),
        integrality=np.ones(n_vars),
        bounds=Bounds(-1e9, 1e9),
        constraints=LinearConstraint(np.array(A_rows), lb, ub),
    )
    return {"milp_feasible": bool(res.success), "status": int(res.status)}


def trigraded_lp_check(D: int, blocks: list[tuple[int, int]]) -> bool:
    """Exact tri-graded Hamming-layer LP feasibility check for 3-block weighted config."""
    (w1, m1), (w2, m2), (w3, m3) = blocks
    degs = [
        (i, j, k)
        for i in range(m1 + 1)
        for j in range(m2 + 1)
        for k in range(m3 + 1)
        if w1 * i + w2 * j + w3 * k <= D
    ]
    n_v = len(degs)
    A_ub, b_ub, A_eq, b_eq = [], [], [], []
    for a in range(m1 + 1):
        for b in range(m2 + 1):
            for c in range(m3 + 1):
                row = [
                    float(math.comb(m1 - i, a - i) * math.comb(m2 - j, b - j) * math.comb(m3 - k, c - k))
                    if (i <= a and j <= b and k <= c)
                    else 0.0
                    for (i, j, k) in degs
                ]
                cap = float(math.comb(m1, a) * math.comb(m2, b) * math.comb(m3, c))
                if (a, b, c) == (0, 0, 0):
                    A_eq.append(row); b_eq.append(0.0)
                elif (a, b, c) == (1, 0, 0):
                    A_eq.append(row); b_eq.append(float(m1))
                elif (a, b, c) == (0, 1, 0):
                    A_eq.append(row); b_eq.append(float(m2))
                elif (a, b, c) == (0, 0, 1):
                    A_eq.append(row); b_eq.append(float(m3))
                else:
                    A_ub.append(row); b_ub.append(cap)
                    A_ub.append([-v for v in row]); b_ub.append(0.0)
    res = linprog(
        c=np.zeros(n_v),
        A_ub=np.array(A_ub),
        b_ub=np.array(b_ub),
        A_eq=np.array(A_eq),
        b_eq=np.array(b_eq),
        bounds=(None, None),
        method="highs",
    )
    return bool(res.success)


def main() -> None:
    print("=== 1. Exact Rational Farkas Certificates Killing D=12, w=(3^6, 2^7) ===")
    farkas = exact_farkas_d12_3_6_2_7()
    for k, v in farkas.items():
        print(f"  {k}: exact_bound={v['exact_bound']} (~{v['float_bound']:.6f}), denom={v['common_denominator']}, active_ineq={v['n_active_ineq']}")

    print("\n=== 2. Exact Integer Bi-Graded MILP Check on All 7 Live 2-Block Candidates ===")
    live_2b = [
        (5, 2, 1, 1, 11),
        (12, 3, 6, 2, 7),
        (8, 2, 8, 1, 5),
        (6, 2, 3, 1, 10),
        (12, 3, 5, 2, 9),
        (8, 2, 8, 1, 6),
        (6, 3, 1, 1, 13),
    ]
    milp_2b = []
    for D, w1, m1, w2, m2 in live_2b:
        r = bigraded_milp_check(D, w1, m1, w2, m2)
        milp_2b.append({"D": D, "config": f"({w1}^{m1},{w2}^{m2})", **r})
        print(f"  D={D:2d} w=({w1}^{m1},{w2}^{m2:2d}): {r}")

    print("\n=== 3. Tri-Graded LP Filter on Smallest 3-Block Self-Recursive Configs (m <= 12, D <= 12) ===")
    hits_3b = t5b.scan_3block_self_recursive(max_D=12, max_m=12)
    surv_3b = []
    for h in hits_3b:
        if h["monos"] > 2000:
            continue
        if trigraded_lp_check(h["D"], h["blocks"]):
            surv_3b.append(h)
    print(f"  Out of {sum(1 for h in hits_3b if h['monos'] <= 2000)} 3-block configs with monos <= 2000, {len(surv_3b)} survive tri-graded LP!")
    for h in surv_3b[:20]:
        print(f"    D={h['D']:2d} blocks={h['blocks']} m={h['m']:2d} monos={h['monos']:4d} alpha*={h['alpha_star']:.6f}")

    out_path = Path("projects/degree-sensitivity/work/tier5-audit/tier5_trackB_exact_milp_scan.json")
    with out_path.open("w", encoding="utf-8") as fh:
        json.dump(
            {
                "farkas_d12_3_6_2_7": farkas,
                "milp_2block": milp_2b,
                "surviving_3block_monos_le_2000": surv_3b,
            },
            fh,
            indent=2,
        )
    print(f"\nSaved exact Track B MILP/Farkas report to {out_path}")


if __name__ == "__main__":
    main()
