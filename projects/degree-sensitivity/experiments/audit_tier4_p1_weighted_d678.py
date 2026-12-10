"""Tier-4 P1 Bounded Competitive Breakthrough Check on Small-m Weighted Compositions (D=6, 7, 8).

Checks the smallest-m LP-feasible breakthrough and record-improving weighted profiles:
  - D=8, w=(2^9, 1^2)   [m=11, self-recursive Phi_Kush = 1.0056 > 1 -> BREAKS KUSHILEVITZ!]
  - D=8, w=(2^9, 1^3)   [m=12, direct s=30 > 8^{log_3 6} = 29.73 -> BREAKS KUSHILEVITZ!]
  - D=8, w=(2^9, 1)     [m=10, s=28 > known D=8 LB 27]
  - D=8, w=(3^2, 2^4, 1^4) [m=10, s=28 > known D=8 LB 27]
  - D=7, w=(3, 2^4, 1^5) [m=10, s=23 > known D=7 LB 22]
  - D=6, w=(2^3, 1^10)  [m=13, direct s=19 > 6^{log_3 6} = 18.56 -> BREAKS KUSHILEVITZ!]

For each profile:
  1. Checks EXACT INTEGER block-symmetrized feasibility (HiGHS MILP over integer layer counts S_{k1, k2, ...})
     with exact degree-D annihilation (sum_{T: w(T) > D} hat{f}(T) = 0) and exact boundary conditions
     (f(0)=0, f(e_i)=1).
  2. For any integer-profile-feasible config with m <= 11 (2^m <= 2048), runs a bounded (15s) full exact
     HiGHS Boolean MILP on the full 2^m truth table (or Möbius-compressed basis) to test for a real
     breakthrough construction or exact infeasibility!
"""

from __future__ import annotations

import itertools
import json
import math
import time
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def exact_weighted_block_integer_check(weights: tuple[int, ...], D: int, time_limit: float = 10.0) -> dict:
    """Check if an integer-valued block-symmetrized truth table exists for weighted degree <= D.

    Blocks are grouped by distinct weight values (w_1, ..., w_B) with multiplicities (m_1, ..., m_B).
    Variable S[k_1, ..., k_B] in {0, ..., prod_b C(m_b, k_b)} is the sum of f(x) over block Hamming counts.
    Exact linear constraints:
      - S[0, ..., 0] = 0
      - S[e_b] = m_b for each block b (full sensitivity at 0)
      - For every multi-degree (d_1, ..., d_B) with sum_b d_b * w_b > D:
        the symmetrized multilinear coefficient sum_{k} prod_b (-1)^{d_b - k_b} C(m_b - k_b, d_b - k_b) ... = 0
        Equivalently, the symmetrized Walsh-Fourier coefficient at (d_1, ..., d_B) vanishes:
          sum_{k} S[k] * prod_b K_{d_b}(k_b; m_b) = 0 (since sum over all x of f(x) chi_T(x) = 0 for w(T) > D,
          and summing over all T with block-sizes d gives prod_b K_{d_b}(k_b; m_b) by Krawtchouk identity!).
        Wait: careful! For f(x) in {0, 1}, hat{f}(T) = 2^{-m} sum_x f(x) (-1)^{<x, T>}, which vanishes for ALL
        T with w(T) > D (since deg_w(f) <= D <=> hat{f}(T) = 0 for all w(T) > D)!
        Summing hat{f}(T) = 0 over all T having block-intersection sizes (d_1, ..., d_B) gives the EXACT
        integer linear equation:
          sum_{k_1=0}^{m_1} ... sum_{k_B=0}^{m_B} S[k] * prod_b K_{d_b}(k_b; m_b) = 0!
    """
    t0 = time.perf_counter()
    cnt = Counter(weights)
    distinct_w = sorted(cnt.keys(), reverse=True)
    block_m = [cnt[w] for w in distinct_w]
    B = len(distinct_w)

    # Precompute Krawtchouk K_d(k; m) as exact Python ints
    def krawtchouk(d: int, k: int, m: int) -> int:
        tot = 0
        for j in range(max(0, d - (m - k)), min(d, k) + 1):
            tot += ((-1) ** j) * math.comb(k, j) * math.comb(m - k, d - j)
        return tot

    K_tables = [
        [[krawtchouk(d, k, m_b) for k in range(m_b + 1)] for d in range(m_b + 1)]
        for m_b in block_m
    ]

    states = list(itertools.product(*(range(m_b + 1) for m_b in block_m)))
    st_idx = {st: i for i, st in enumerate(states)}
    n_vars = len(states)

    lb = np.zeros(n_vars, dtype=float)
    ub = np.array([math.prod(math.comb(block_m[b], st[b]) for b in range(B)) for st in states], dtype=float)

    # Boundary conditions: f(0) = 0, f(e_i) = 1
    zero_st = (0,) * B
    ub[st_idx[zero_st]] = 0.0
    for b in range(B):
        e_st = tuple(1 if j == b else 0 for j in range(B))
        lb[st_idx[e_st]] = float(block_m[b])
        ub[st_idx[e_st]] = float(block_m[b])

    # Weighted-degree annihilation equations: w(d) = sum_b d_b * w_b > D
    rows = []
    for d_vec in states:
        w_deg = sum(d_vec[b] * distinct_w[b] for b in range(B))
        if w_deg > D:
            row = np.array(
                [math.prod(K_tables[b][d_vec[b]][st[b]] for b in range(B)) for st in states],
                dtype=float,
            )
            # Normalize row by gcd to keep numerics crisp
            g = 0
            for val in row:
                g = math.gcd(g, abs(int(round(val))))
            if g > 1:
                row = row / g
            rows.append(row)

    A = np.vstack(rows)
    rhs = np.zeros(len(rows), dtype=float)
    c = np.zeros(n_vars, dtype=float)
    integrality = np.ones(n_vars, dtype=int)

    res = milp(
        c=c,
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A, rhs, rhs),
        options={"time_limit": time_limit, "presolve": True},
    )
    dt = time.perf_counter() - t0
    status_map = {0: "FEASIBLE", 1: "TIMEOUT", 2: "INFEASIBLE", 3: "UNBOUNDED"}
    st_str = status_map.get(res.status, f"STATUS_{res.status}")

    exact_ok = False
    sample_S = None
    if res.status == 0 and res.x is not None:
        S_int = [int(round(v)) for v in res.x]
        # Verify exact integer satisfaction!
        ok_bounds = all(int(lb[i]) <= S_int[i] <= int(ub[i]) for i in range(n_vars))
        ok_eq = True
        for d_vec in states:
            if sum(d_vec[b] * distinct_w[b] for b in range(B)) > D:
                s = sum(
                    S_int[idx] * math.prod(K_tables[b][d_vec[b]][st[b]] for b in range(B))
                    for idx, st in enumerate(states)
                )
                if s != 0:
                    ok_eq = False
                    break
        exact_ok = ok_bounds and ok_eq
        if exact_ok:
            sample_S = {str(st): S_int[i] for i, st in enumerate(states)}

    return {
        "weights": list(weights),
        "m": len(weights),
        "D": D,
        "sym_vars": n_vars,
        "eqs": len(rows),
        "status": st_str,
        "exact_int_verified": exact_ok,
        "time_s": round(dt, 4),
        "sample_S_count": len(sample_S) if sample_S else 0,
    }


def exact_full_boolean_milp_check(weights: tuple[int, ...], D: int, time_limit: float = 20.0) -> dict:
    """Bounded exact Boolean MILP on the Möbius-compressed basis for small m <= 11."""
    m = len(weights)
    assert m <= 11
    t0 = time.perf_counter()
    # Independent variables: f(T) for all T with w(T) <= D (since w(T) > D is uniquely determined by Möbius inversion!)
    # Wait: Möbius coefficient c_S(f) = sum_{A subseteq S} (-1)^{|S|-|A|} f(A) = 0 for all w(S) > D!
    # Directly impose f(x) in {0, 1} for all x in {0, 1}^m, with f(0)=0, f(e_i)=1,
    # and for every S with w(S) > D: sum_{A subseteq S} (-1)^{|S|-|A|} f(A) = 0!
    # Wait: even cleaner and sparser: for each S with w(S) > D of MINIMAL weight/size?
    # No, for m=10 (1024 vars) or m=11 (2048 vars), wait: how many sets S have w(S) > D?
    # Let's check using the Möbius-compressed basis: ONLY variables x_T for w(T) <= D, and for w(S) > D,
    # f(S) = sum_{A subset S, w(A) <= D} coeff(S, A) f(A) in {0, 1}!
    # Actually, computing Möbius elimination directly in exact integers:
    n_pts = 1 << m
    low_masks = []
    high_masks = []
    for mask in range(n_pts):
        w_sum = sum(weights[i] for i in range(m) if (mask >> i) & 1)
        if w_sum <= D:
            low_masks.append(mask)
        else:
            high_masks.append(mask)

    # Express every mask as linear combination of low_masks via DP over subset lattice:
    # c_S = sum_{A <= S} (-1)^{pop(S\A)} f(A) = 0  =>  f(S) = - sum_{A < S} (-1)^{pop(S\A)} f(A)
    low_idx = {mask: i for i, mask in enumerate(low_masks)}
    n_low = len(low_masks)
    expr = np.zeros((n_pts, n_low), dtype=np.int64)
    for mask in range(n_pts):
        if mask in low_idx:
            expr[mask, low_idx[mask]] = 1
        else:
            # Iterate strict submasks of mask
            acc = np.zeros(n_low, dtype=np.int64)
            sub = (mask - 1) & mask
            pm = mask.bit_count()
            while True:
                sign = -1 if ((pm - sub.bit_count()) & 1) else 1
                acc -= sign * expr[sub]
                if sub == 0:
                    break
                sub = (sub - 1) & mask
            expr[mask] = acc

    # Now variables are f_low in {0, 1}^{n_low} with f(0)=0, f(e_i)=1,
    # and for each high mask S, 0 <= expr[S] @ f_low <= 1 (exact integrality is automatic since expr is integer!)
    lb = np.zeros(n_low, dtype=float)
    ub = np.ones(n_low, dtype=float)
    ub[low_idx[0]] = 0.0
    for i in range(m):
        e_mask = 1 << i
        if e_mask in low_idx:
            lb[low_idx[e_mask]] = 1.0
            ub[low_idx[e_mask]] = 1.0

    A_high = expr[high_masks].astype(float)
    res = milp(
        c=np.zeros(n_low, dtype=float),
        integrality=np.ones(n_low, dtype=int),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_high, np.zeros(len(high_masks)), np.ones(len(high_masks))),
        options={"time_limit": time_limit, "presolve": True},
    )
    dt = time.perf_counter() - t0
    status_map = {0: "SAT_FOUND", 1: "TIMEOUT", 2: "INFEASIBLE", 3: "UNBOUNDED"}
    return {
        "weights": list(weights),
        "m": m,
        "D": D,
        "n_low_vars": n_low,
        "n_high_constraints": len(high_masks),
        "status": status_map.get(res.status, f"STATUS_{res.status}"),
        "time_s": round(dt, 4),
    }


def main() -> None:
    targets = [
        ("D8_selfrec_m11_KUSH", (2,) * 9 + (1,) * 2, 8),
        ("D8_direct_m12_KUSH", (2,) * 9 + (1,) * 3, 8),
        ("D8_rec_m10_s28_A", (2,) * 9 + (1,), 8),
        ("D8_rec_m10_s28_B", (3, 3, 2, 2, 2, 2, 1, 1, 1, 1), 8),
        ("D7_rec_m10_s23", (3, 2, 2, 2, 2, 1, 1, 1, 1, 1), 7),
        ("D6_direct_m13_KUSH", (2, 2, 2) + (1,) * 10, 6),
    ]
    results = []
    print("=== Tier-4 P1: Exact Integer Block-Symmetrized Screen (D=6, 7, 8) ===")
    for name, w, D in targets:
        r = exact_weighted_block_integer_check(w, D, time_limit=15.0)
        r["name"] = name
        print(
            f"  {name:22s}: m={r['m']:2d} D={D} sym_vars={r['sym_vars']:3d} "
            f"-> {r['status']:10s} (exact={r['exact_int_verified']}, {r['time_s']:.3f}s)"
        )
        if r["status"] == "FEASIBLE" and r["m"] <= 11:
            fb = exact_full_boolean_milp_check(w, D, time_limit=15.0)
            r["full_boolean_milp"] = fb
            print(
                f"     -> Full Boolean MILP (n_low={fb['n_low_vars']}, n_high={fb['n_high_constraints']}): "
                f"{fb['status']} ({fb['time_s']:.3f}s)"
            )
        results.append(r)

    out_path = Path("projects/degree-sensitivity/work/tier4-p1-weighted/weighted_d678_audit.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)
    print(f"\nSaved Tier-4 P1 audit to {out_path}")


if __name__ == "__main__":
    main()
