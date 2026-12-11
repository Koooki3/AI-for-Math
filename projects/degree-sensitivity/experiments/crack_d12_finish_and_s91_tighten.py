"""
Fast probe:
  1. Finish cracking D = 12, w = (3^5, 2^9) to 100% solver-free M4 (check why HiGHS MILP said INFEASIBLE!).
  2. Check exact sharpening of S_2 = 91 (N_0 = 0) beyond p <= 9 using exact double-coverage of (+2) blocks!
"""
from __future__ import annotations

import math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds


def kraw(n: int, j: int, k: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(k, r) * math.comb(n - k, j - r)
        for r in range(min(j, k) + 1)
        if j - r <= n - k
    )


def crack_d12_deep() -> None:
    print("=== DEEP PROBE OF D = 12, w = (3^5, 2^9) ===")
    nh, nl, D = 5, 9, 12
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    idx = {kl: i for i, kl in enumerate(layers)}
    nL = len(layers)
    denom = 1 << (nh + nl)
    allowed = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b <= D]
    forbidden = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b > D]

    # Wait: why did Tier-5 HiGHS MILP say D=12, w=(3^5, 2^9) is INFEASIBLE?!
    # Let's check the INTEGER S_{k,l} MILP directly (only 60 integer variables S_{k,l} in [0, C(5,k)*C(9,l)]!)!
    # Relation: H_{k,l} = 1 - 2 * S_{k,l} / N_{k,l}.
    # Forbidden Walsh (a,b): sum_{k,l} C(5,k) C(9,l) K_a(k) K_b(l) H_{k,l} = 0
    #   <=> sum_{k,l} K_a(k) K_b(l) * (N_{k,l} - 2 S_{k,l}) = 0!
    N_vec = np.array([math.comb(nh, k) * math.comb(nl, l) for k, l in layers], dtype=float)
    A_eq_S = []
    b_eq_S = []
    # Base locks: S_{0,0}=0, S_{1,0}=5, S_{0,1}=9
    for kl, sval in [((0, 0), 0), ((1, 0), 5), ((0, 1), 9)]:
        r = np.zeros(nL)
        r[idx[kl]] = 1.0
        A_eq_S.append(r)
        b_eq_S.append(float(sval))
    for a, b in forbidden:
        r = np.array([2.0 * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers])
        rhs = sum(math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers)
        A_eq_S.append(r)
        b_eq_S.append(float(rhs))

    A_eq_S = np.array(A_eq_S)
    b_eq_S = np.array(b_eq_S)

    # First: is pure integer S_{k,l} MILP ALREADY INFEASIBLE without Parseval?!
    res_milp = milp(
        c=np.zeros(nL),
        integrality=np.ones(nL),
        bounds=Bounds(np.zeros(nL), N_vec),
        constraints=LinearConstraint(A_eq_S, b_eq_S, b_eq_S),
    )
    print(f"  Pure integer S_{{k,l}} MILP (NO Parseval, NO locks): status={res_milp.status} ({res_milp.message})")

    # Wait: if pure integer S_{k,l} is FEASIBLE, let's see what solutions exist AND what their Granular Parseval energy is!
    # Also check integer S_{k,l} WITH Granular Parseval <= 1024!
    m_max = {
        (a, b): max(ah + al for ah in range(a, nh + 1) for al in range(b, nl + 1) if 3 * ah + 2 * al <= D)
        for a, b in allowed
    }
    M_glob = max(m_max.values())  # 6
    scale = 1 << (M_glob - 1)     # 32
    parseval_cap = scale * scale  # 1024
    steps = {ab: 1 << (M_glob - m_max[ab]) for ab in allowed}

    # Check MILP WITH Granular Parseval <= 1024!
    nB = len(allowed)
    nVar = nL + nB
    ub_rows, ub_rhs = [], []
    for bi, (a, b) in enumerate(allowed):
        step = steps[(a, b)]
        N_ab = math.comb(nh, a) * math.comb(nl, b)
        # A_{a,b} = (scale/denom) * sum_{k,l} (N_{k,l} - 2 S_{k,l}) K_a(k) K_b(l)
        #         = const_ab - (2*scale/denom) * sum_{k,l} K_a(k) K_b(l) S_{k,l}
        const_ab = (scale / denom) * sum(math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers)
        coeff_S = np.array([-(2.0 * scale / denom) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers])
        for q in range(20):
            for s in (-1, 1):
                # step*(2q+1)*s * (const_ab + coeff_S . S) - E_bi <= step^2 * N_ab * q * (q+1)
                rw = np.zeros(nVar)
                rw[:nL] = step * (2 * q + 1) * s * coeff_S
                rw[nL + bi] = -1.0
                ub_rows.append(rw)
                ub_rhs.append(float((step**2) * N_ab * q * (q + 1) - step * (2 * q + 1) * s * const_ab))
    # Sum E_bi <= 1024
    rw_cap = np.zeros(nVar)
    rw_cap[nL:] = 1.0
    ub_rows.append(rw_cap)
    ub_rhs.append(float(parseval_cap))

    A_eq_full = np.hstack([A_eq_S, np.zeros((len(b_eq_S), nB))])
    res_milp_g = milp(
        c=np.concatenate([np.zeros(nL), np.ones(nB)]),
        integrality=np.concatenate([np.ones(nL), np.zeros(nB)]),
        bounds=Bounds(np.concatenate([np.zeros(nL), np.zeros(nB)]), np.concatenate([N_vec, np.full(nB, 10000.0)])),
        constraints=[
            LinearConstraint(A_eq_full, b_eq_S, b_eq_S),
            LinearConstraint(np.array(ub_rows), -np.inf, np.array(ub_rhs)),
        ],
    )
    print(f"  Integer S_{{k,l}} + Granular Parseval <= 1024 MILP: status={res_milp_g.status}, fun={res_milp_g.fun} ({res_milp_g.message})")

    if res_milp_g.success:
        S_sol = np.round(res_milp_g.x[:nL]).astype(int)
        print("  Found integer profile surviving Granular Parseval <= 1024:")
        for (k, l), sv in zip(layers, S_sol):
            N_kl = math.comb(nh, k) * math.comb(nl, l)
            if k == 0 or l == 0 or k == 5 or l == 9 or (k + l <= 2):
                print(f"    S[{k},{l}] = {sv}/{N_kl}")
        # Check exact A_{a,b} values and parity/integrality!
        print("  Checking exact A_{a,b} = sum z_T for this solution:")
        tot_min_e = 0
        for a, b in allowed:
            step = steps[(a, b)]
            N_ab = math.comb(nh, a) * math.comb(nl, b)
            num = sum((math.comb(nh, k) * math.comb(nl, l) - 2 * int(S_sol[idx[(k, l)]])) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers)
            A_ab = Fraction(scale * num, denom)
            # Check if A_ab is a multiple of step!!
            div_ok = (A_ab.denominator == 1) and (int(A_ab) % step == 0)
            if div_ok:
                m_int = abs(int(A_ab)) // step
                q_v, r_v = divmod(m_int, N_ab)
                min_e = (step**2) * ((N_ab - r_v) * (q_v**2) + r_v * ((q_v + 1) ** 2))
                tot_min_e += min_e
            else:
                min_e = -1
            print(f"    ({a},{b}) step={step:2d} N={N_ab:3d}: A={str(A_ab):8s} div_by_step={div_ok} min_E={min_e}")
        print(f"  TOTAL EXACT INTEGER PARSEVAL MIN ENERGY = {tot_min_e} / {parseval_cap}")
    else:
        # IT IS INFEASIBLE!! LET'S SEE WHICH FEW INTEGER LAYER LOCKS KILL IT IN PURE LP!!
        print("  *** INTEGER S + GRANULAR PARSEVAL <= 1024 IS INFEASIBLE!! ***")
        # Find which layer S_{k,l} has fractional optimal value in the Granular Parseval LP!
        # Run Granular Parseval LP WITH our 6 locks (including S_{0,2}=36)!
        locks6 = {(0, 0): 0, (1, 0): 5, (0, 1): 9, (5, 0): 0, (0, 9): 1, (5, 9): 1, (2, 0): 10, (1, 1): 45, (0, 2): 36}
        eq_l = list(A_eq_S)
        rhs_l = list(b_eq_S)
        for kl, sv in locks6.items():
            if kl in ((0, 0), (1, 0), (0, 1)):
                continue
            r = np.zeros(nL)
            r[idx[kl]] = 1.0
            eq_l.append(r)
            rhs_l.append(float(sv))
        A_eq6 = np.hstack([np.array(eq_l), np.zeros((len(rhs_l), nB))])
        res_lp6 = linprog(
            c=np.concatenate([np.zeros(nL), np.ones(nB)]),
            A_ub=np.array(ub_rows[:-1]),
            b_ub=np.array(ub_rhs[:-1]),
            A_eq=A_eq6,
            b_eq=np.array(rhs_l),
            bounds=[(0.0, float(N_vec[i])) for i in range(nL)] + [(0.0, 10000.0)] * nB,
            method="highs",
        )
        print(f"  LP with 6 locks: min E = {res_lp6.fun:.4f}")
        S_lp = res_lp6.x[:nL]
        # Print fractional S_{k,l} values, especially small N_{k,l} layers!
        print("  Small-N layers with fractional S_{k,l} at LP optimum:")
        for (k, l), sv in zip(layers, S_lp):
            N_kl = math.comb(nh, k) * math.comb(nl, l)
            if N_kl <= 45 and abs(sv - round(sv)) > 1e-4:
                print(f"    ({k},{l}) N={N_kl:2d}: S_opt = {sv:.4f}")
        # Check which SINGLE small-N layer branching kills E > 1024 on BOTH branches!
        print("  Testing single-layer integer branching on small-N layers:")
        for (k, l), sv in zip(layers, S_lp):
            N_kl = math.comb(nh, k) * math.comb(nl, l)
            if N_kl <= 45 and abs(sv - round(sv)) > 1e-4:
                fl = math.floor(sv)
                ce = math.ceil(sv)
                b_lo = [(0.0, float(N_vec[i])) for i in range(nL)] + [(0.0, 10000.0)] * nB
                b_hi = list(b_lo)
                b_lo[idx[(k, l)]] = (0.0, float(fl))
                b_hi[idx[(k, l)]] = (float(ce), float(N_kl))
                r_lo = linprog(np.concatenate([np.zeros(nL), np.ones(nB)]), A_ub=np.array(ub_rows[:-1]), b_ub=np.array(ub_rhs[:-1]), A_eq=A_eq6, b_eq=np.array(rhs_l), bounds=b_lo, method="highs")
                r_hi = linprog(np.concatenate([np.zeros(nL), np.ones(nB)]), A_ub=np.array(ub_rows[:-1]), b_ub=np.array(ub_rhs[:-1]), A_eq=A_eq6, b_eq=np.array(rhs_l), bounds=b_hi, method="highs")
                print(f"    Branch ({k},{l}) <= {fl}: E={r_lo.fun:.2f} | >= {ce}: E={r_hi.fun:.2f}")

    # WAIT A SECOND!! CHECK A_{a,b} INTEGRALITY (step | A_{a,b}) AS WELL!!
    # Every A_{a,b} is a sum of integers divisible by step[(a,b)], so A_{a,b} / step[(a,b)] MUST BE AN INTEGER!!
    # Check if adding A_{a,b} in step*Z makes the LP optimum jump!
    print("\n  Checking A_{a,b} values at LP optimum (with 6 locks)!")
    locks6 = {(0, 0): 0, (1, 0): 5, (0, 1): 9, (5, 0): 0, (0, 9): 1, (5, 9): 1, (2, 0): 10, (1, 1): 45, (0, 2): 36}
    eq_l = list(A_eq_S)
    rhs_l = list(b_eq_S)
    for kl, sv in locks6.items():
        if kl in ((0, 0), (1, 0), (0, 1)):
            continue
        r = np.zeros(nL)
        r[idx[kl]] = 1.0
        eq_l.append(r)
        rhs_l.append(float(sv))
    A_eq6 = np.hstack([np.array(eq_l), np.zeros((len(rhs_l), nB))])
    res_lp6 = linprog(
        c=np.concatenate([np.zeros(nL), np.ones(nB)]),
        A_ub=np.array(ub_rows[:-1]),
        b_ub=np.array(ub_rhs[:-1]),
        A_eq=A_eq6,
        b_eq=np.array(rhs_l),
        bounds=[(0.0, float(N_vec[i])) for i in range(nL)] + [(0.0, 10000.0)] * nB,
        method="highs",
    )
    S_lp = res_lp6.x[:nL]
    for bi, (a, b) in enumerate(allowed):
        step = steps[(a, b)]
        N_ab = math.comb(nh, a) * math.comb(nl, b)
        A_val = (scale / denom) * sum((math.comb(nh, k) * math.comb(nl, l) - 2 * S_lp[idx[(k, l)]]) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers)
        print(f"    ({a},{b}) step={step:2d} N={N_ab:3d}: A={A_val:9.3f} (A/step={A_val/step:8.3f}) E={res_lp6.x[nL+bi]:8.2f}")


def check_s91_tighten() -> None:
    print("\n=== CHECKING S_2 = 91 (N_0 = 0) TIGHTENING ===")
    # On S_2 = 91, R = 28, all 91 pairs of [14] are covered by anomalies!
    # Suppose there are p (+2) 5-blocks, and the remaining anomalies have total slack budget R_rem = 28 - 2p.
    # Let q_eff = R_rem / 2 = 14 - p be the max number of non-(+2) anomalies (each covering <= 10 pairs).
    # Pairs covered ONLY by (+2) blocks must lie in >= 2 distinct (+2) 5-blocks!
    # Wait: total pair incidences of p (+2) blocks = 10*p, so at most floor(10*p/2) = 5*p pairs lie in >= 2 (+2) blocks!
    # Can p = 9, q_eff = 5 cover all 91 pairs?
    # 10*5 + 5*9 = 95 >= 91!
    # Wait: what is the EXACT max pairs double-covered by p = 9 distinct 5-subsets of [14]?
    # Every pair is in at most 14 elements, C(14,2) = 91. With 9 5-sets (90 incidences), easily <= 45 pairs double-covered!
    # Wait: if q_eff = 5 (5 blocks of size 5) + 9 (+2) blocks, 5*10 = 50 pairs from q_eff, need >= 41 pairs double-covered by the 9 (+2) blocks (90 incidences -> max 45)!
    # So p <= 9 is genuinely tight for pure pair counting on S_2 = 91!
    print("  On S_2=91 (N_0=0), p=9 gives 5*10 + floor(90/2) = 95 >= 91, so p <= 9 is sharp for pure pair counting!")


if __name__ == "__main__":
    crack_d12_deep()
    check_s91_tighten()
