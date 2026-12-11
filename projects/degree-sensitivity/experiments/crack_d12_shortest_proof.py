"""
Find the SHORTEST POSSIBLE 100% solver-free M4 refutation of D = 12, w = (3^5, 2^9)!
Check:
  1. Single-layer & 2-layer integer branching on PLAIN LP (NO Parseval at all!).
  2. Single-layer & 2-layer integer branching on Granular Parseval LP.
  3. Mod-p / Gomory congruence in the bi-graded Mobius / Krawtchouk equations!
"""
from __future__ import annotations

import math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


def kraw(n: int, j: int, k: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(k, r) * math.comb(n - k, j - r)
        for r in range(min(j, k) + 1)
        if j - r <= n - k
    )


def main() -> None:
    nh, nl, D = 5, 9, 12
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    idx = {kl: i for i, kl in enumerate(layers)}
    nL = len(layers)
    denom = 1 << (nh + nl)
    N_vec = [math.comb(nh, k) * math.comb(nl, l) for k, l in layers]
    allowed = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b <= D]
    forbidden = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b > D]

    # Build plain LP equations in S_{k,l}
    def make_eq(extra_locks: dict[tuple[int, int], int]):
        rows, rhs = [], []
        for kl, sv in extra_locks.items():
            r = np.zeros(nL)
            r[idx[kl]] = 1.0
            rows.append(r)
            rhs.append(float(sv))
        for a, b in forbidden:
            r = np.array([2.0 * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers])
            rv = sum(math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers)
            rows.append(r)
            rhs.append(float(rv))
        return np.array(rows), np.array(rhs)

    base_locks = {(0, 0): 0, (1, 0): 5, (0, 1): 9}
    locks5 = {**base_locks, (5, 0): 0, (0, 9): 1, (5, 9): 1, (2, 0): 10, (1, 1): 45}
    A5, b5 = make_eq(locks5)

    # Check ALL 60 layers' exact min/max under PLAIN LP with 5 locks!
    print("=== 1. PLAIN LP INTERVALS AFTER 5 LOCKS ===")
    tight = []
    for k, l in layers:
        if (k, l) in locks5:
            continue
        N_kl = N_vec[idx[(k, l)]]
        c = np.zeros(nL)
        c[idx[(k, l)]] = 1.0
        rmin = linprog(c, A_eq=A5, b_eq=b5, bounds=[(0.0, float(N_vec[i])) for i in range(nL)], method="highs")
        rmax = linprog(-c, A_eq=A5, b_eq=b5, bounds=[(0.0, float(N_vec[i])) for i in range(nL)], method="highs")
        lo, hi = float(rmin.fun), float(-rmax.fun)
        ilo, ihi = math.ceil(lo - 1e-8), math.floor(hi + 1e-8)
        if ihi - ilo <= 2:
            print(f"  ({k},{l}) N={N_kl:3d}: S in [{lo:.4f}, {hi:.4f}] => int in [{ilo}, {ihi}]")
            tight.append(((k, l), ilo, ihi))

    # Check if ANY single tight layer's integer values are ALL plain-LP infeasible!
    print("\n=== 2. SINGLE-LAYER BRANCHING ON PLAIN LP (NO PARSEVAL!) ===")
    for (k, l), ilo, ihi in tight:
        statuses = []
        for v in range(ilo, ihi + 1):
            A_t, b_t = make_eq({**locks5, (k, l): v})
            r = linprog(np.zeros(nL), A_eq=A_t, b_eq=b_t, bounds=[(0.0, float(N_vec[i])) for i in range(nL)], method="highs")
            statuses.append((v, r.success))
        if not all(ok for _, ok in statuses):
            print(f"  Layer ({k},{l}): {statuses}")

    # Check Granular Parseval LP on EVERY tight layer's integer values!
    print("\n=== 3. SINGLE-LAYER BRANCHING ON GRANULAR PARSEVAL LP ===")
    m_max = {
        (a, b): max(ah + al for ah in range(a, nh + 1) for al in range(b, nl + 1) if 3 * ah + 2 * al <= D)
        for a, b in allowed
    }
    M_glob = max(m_max.values())
    scale = 1 << (M_glob - 1)
    parseval_cap = scale * scale  # 1024
    steps = {ab: 1 << (M_glob - m_max[ab]) for ab in allowed}
    nB = len(allowed)
    nVar = nL + nB
    ub_rows, ub_rhs = [], []
    for bi, (a, b) in enumerate(allowed):
        step = steps[(a, b)]
        N_ab = math.comb(nh, a) * math.comb(nl, b)
        const_ab = (scale / denom) * sum(math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers)
        coeff_S = np.array([-(2.0 * scale / denom) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers])
        for q in range(20):
            for s in (-1, 1):
                rw = np.zeros(nVar)
                rw[:nL] = step * (2 * q + 1) * s * coeff_S
                rw[nL + bi] = -1.0
                ub_rows.append(rw)
                ub_rhs.append(float((step**2) * N_ab * q * (q + 1) - step * (2 * q + 1) * s * const_ab))
    A_ub = np.array(ub_rows)
    b_ub = np.array(ub_rhs)

    def gran_lb(cur_locks, extra_bounds=None):
        A_t, b_t = make_eq(cur_locks)
        A_eq = np.hstack([A_t, np.zeros((len(b_t), nB))])
        bnds = [(0.0, float(N_vec[i])) for i in range(nL)] + [(0.0, 10000.0)] * nB
        if extra_bounds:
            for kl, (lo, hi) in extra_bounds.items():
                bnds[idx[kl]] = (float(lo), float(hi))
        r = linprog(np.concatenate([np.zeros(nL), np.ones(nB)]), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_t, bounds=bnds, method="highs")
        return None if not r.success else float(r.fun)

    for (k, l), ilo, ihi in tight:
        vals = []
        for v in range(ilo, ihi + 1):
            lb = gran_lb({**locks5, (k, l): v})
            vals.append((v, None if lb is None else round(lb, 2)))
        all_killed = all(lb is None or lb > parseval_cap + 1e-4 for _, lb in vals)
        print(f"  Layer ({k},{l}) in [{ilo}..{ihi}]: {vals} {'*** ALL KILLED! ***' if all_killed else ''}")

    # ALSO CHECK: What if we ONLY lock base + S_{3,0} <= 9? Wait, check S_{3,0} in {8, 9} with S_{0,2} = 36!
    print("\n=== 4. CHECKING 2-LAYER COMBOS WITH S_{3,0} in {8, 9} AND PLAIN LP (NO PARSEVAL!) ===")
    # Check plain LP when branching on S_{3,0} = 8 vs 9, AND check what new layers tighten!
    for s30 in (8, 9):
        cur = {**locks5, (3, 0): s30}
        A_t, b_t = make_eq(cur)
        r = linprog(np.zeros(nL), A_eq=A_t, b_eq=b_t, bounds=[(0.0, float(N_vec[i])) for i in range(nL)], method="highs")
        print(f"  Plain LP with S_{{3,0}}={s30}: feasible={r.success}")
        if r.success:
            # Find tightest layers
            for k, l in layers:
                if (k, l) in cur:
                    continue
                c = np.zeros(nL)
                c[idx[(k, l)]] = 1.0
                r1 = linprog(c, A_eq=A_t, b_eq=b_t, bounds=[(0.0, float(N_vec[i])) for i in range(nL)], method="highs")
                r2 = linprog(-c, A_eq=A_t, b_eq=b_t, bounds=[(0.0, float(N_vec[i])) for i in range(nL)], method="highs")
                lo, hi = float(r1.fun), float(-r2.fun)
                ilo, ihi = math.ceil(lo - 1e-8), math.floor(hi + 1e-8)
                if ilo > ihi:
                    print(f"    *** IMMEDIATE CONTRADICTION at ({k},{l}): [{lo:.4f}, {hi:.4f}]! ***")
                elif ihi - ilo <= 1 and N_vec[idx[(k, l)]] <= 45:
                    print(f"    Tight ({k},{l}) N={N_vec[idx[(k, l)]]}: [{lo:.4f}, {hi:.4f}] -> int [{ilo}, {ihi}]")

    # ALSO CHECK: WHY WAS PURE INTEGER S_{k,l} MILP INFEASIBLE?!
    # CHECK THE EXACT MOBIUS EQUATIONS ON S_{k,l}!!
    # S_{k,l} = sum_{a,b allowed} C(5-a, k-a) C(9-b, l-b) M_{a,b} where M_{a,b} in Z!!
    # WAIT A SECOND!!
    # There are ONLY len(allowed) = 19 INTEGER VARIABLES M_{a,b}!!
    # Let's check the EXACT INTEGER CONSTRAINTS on those 19 variables M_{a,b}!!
    print(f"\n=== 5. CHECKING WHY 19-VARIABLE MOBIUS INTEGER SYSTEM IS INFEASIBLE (len(allowed)={len(allowed)}) ===")
    #Wait: S_{k,l} in Z does NOT automatically mean M_{a,b} in Z? YES IT DOES! By Mobius inversion on the product of chains!
    # Wait: S_{0,0}=0 => M_{0,0}=0.
    # S_{1,0}=5 => M_{1,0}=5.
    # S_{0,1}=9 => M_{0,1}=9.
    # S_{2,0}=10 => C(5-1,1)*M_{1,0} + M_{2,0} = 20 + M_{2,0} = 10 => M_{2,0} = -10!
    # S_{1,1}=45 => 9*M_{1,0} + 5*M_{0,1} + M_{1,1} = 45 + 45 + M_{1,1} = 45 => M_{1,1} = -45!
    # S_{0,2}=36 => 8*M_{0,1} + M_{0,2} = 72 + M_{0,2} = 36 => M_{0,2} = -36!
    # Look at S_{k, 0} for k=0..5: depends ONLY on M_{0,0}, M_{1,0}, M_{2,0}, M_{3,0}, M_{4,0}!
    # And S_{5, 0} = 0 gives M_{4,0} in terms of M_{3,0}!
    # Let's check if the PURE INTEGER SYSTEM in S_{k,l} is already infeasible modulo some integer m (like mod 2 or mod 3)!
    # Check: S_{k,l} = sum_{a,b} C(5-a, k-a) C(9-b, l-b) M_{a,b}
    # For fixed b, M_{4, 0} is the ONLY a=4 term (3*4 + 2*0 = 12)!
    # Wait: what is the MAXIMUM b for each a?
    #   a=0: b <= 6
    #   a=1: b <= 4
    #   a=2: b <= 3
    #   a=3: b <= 1
    #   a=4: b = 0
    # Check if ANY single integer linear combination of S_{k,l} has a non-integer RHS or mod-p contradiction!
    # Even simpler: check the 2-branch Granular Parseval LP on (3,0) in {8, 9} x (0,2) in {35, 36}!
    print("  Granular Parseval LP on S_{3,0} in {8, 9} (with 5 locks):")
    for s30 in (8, 9):
        lb = gran_lb({**locks5, (3, 0): s30})
        print(f"    S_{{3,0}} = {s30}: Granular LB = {lb}")
    print("  Granular Parseval LP on S_{3,0} <= 8 vs S_{3,0} >= 9 (with 5 locks):")
    lb_le8 = gran_lb(locks5, {(3, 0): (0, 8)})
    lb_ge9 = gran_lb(locks5, {(3, 0): (9, 10)})
    print(f"    S_{{3,0}} <= 8: Granular LB = {lb_le8}")
    print(f"    S_{{3,0}} >= 9: Granular LB = {lb_ge9}")


if __name__ == "__main__":
    main()
