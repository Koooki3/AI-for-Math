"""
Tier-11 Discovery & Exact Certificate Extraction Script:
  Part A: Crack D = 12, w = (3^5, 2^9) via exact integer Krawtchouk-Farkas duals +
          Support-Extension Granular Parseval (upgrading LAST M1 two-block config to M4!).
  Part B: Probe Track A (S_2 = 89, 90 Branch B, 91) with Subcube Congruence Rigidity
          + R_ij=2 No-(+2) obstruction + double-coverage hypergraph feasibility.
  Part C: Probe D = 5, w = (2^1, 1^{11}) under mod-3 subcube congruences.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "work" / "tier11-crack"
WORK.mkdir(parents=True, exist_ok=True)


def kraw(n: int, j: int, k: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(k, r) * math.comb(n - k, j - r)
        for r in range(min(j, k) + 1)
        if j - r <= n - k
    )


def exact_rational_dual_for_layer_bound(
    nh: int,
    nl: int,
    D: int,
    target_kl: tuple[int, int],
    maximize: bool,
    fixed_locks: dict[tuple[int, int], int],
    max_denom: int = 100000,
) -> dict | None:
    """
    Find an exact integer Krawtchouk-Farkas certificate proving either:
      maximize=False: H_{target_kl} >= lb
      maximize=True:  H_{target_kl} <= ub
    using only:
      - fixed_locks: H_{k,l} = val (e.g. (0,0)=+1, (1,0)=-1, (0,1)=-1, plus previously proved locks!)
      - -1 <= H_{k,l} <= 1 for all other (k,l)
      - Walsh orthogonality: sum_{k,l} C(nh,k) C(nl,l) K_a(k) K_b(l) H_{k,l} = 0 for 3a + 2b > D.
    A dual certificate is a list of weights c_{k,l} (integers) such that:
      1. sum_{k,l} c_{k,l} H_{k,l} = 0 on EVERY allowed monomial (a, b) with 3a + 2b <= D!
         Wait: equivalently, for every (a, b) with 3a + 2b <= D:
           sum_{k,l} c_{k,l} * K_a(k) * K_b(l) / (C(nh,k) * C(nl,l))?
         NO! Recall: H_{k,l} = sum_{a,b allowed} A_{a,b} * (K_a(k)/C(nh,a)) * (K_b(l)/C(nl,b))!
         Wait: H_{k,l} is the layer average of h(x,y) = sum_{|T_H|=a, |T_L|=b} hat_h(T) chi_T(x,y).
         Averaging chi_T over layer (k,l) gives (K_a(k)/C(nh,k)) * (K_b(l)/C(nl,l))?
         Let's check carefully:
           sum_{|x|=k} chi_A(x) = K_k(|A|) = (C(nh, k) / C(nh, a)) * K_a(k)  where a = |A|.
         So E_{|x|=k}[chi_A(x)] = K_a(k) / C(nh, a)!!
         Thus H_{k,l} = sum_{a,b allowed} (sum_{|A|=a, |B|=b} hat_h(A,B)) * (K_a(k)/C(nh,a)) * (K_b(l)/C(nl,b))!
         Therefore, a linear functional sum_{k,l} w_{k,l} H_{k,l} vanishes identically on ALL degree<=D
         functions iff for every allowed (a, b):
           sum_{k,l} w_{k,l} * K_a(k) * K_b(l) = 0!!
         (Notice C(nh,a)*C(nl,b) is a nonzero constant independent of (k,l)!)
      2. If we want to prove H_{target} <= ub (maximize=True), we want:
           w_{target} > 0, and
           w_{target} * H_{target} = - sum_{(k,l) != target} w_{k,l} H_{k,l}
                                   <= - sum_{locked} w_{k,l} val_{k,l} + sum_{free != target} |w_{k,l}|.
         Dividing by w_{target} gives the exact rational upper bound ub!
      3. If we want to prove H_{target} >= lb (maximize=False), we want:
           w_{target} < 0, and
           (-w_{target}) * H_{target} = sum_{(k,l) != target} w_{k,l} H_{k,l}
                                      >= sum_{locked} w_{k,l} val_{k,l} - sum_{free != target} |w_{k,l}|.
    """
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    idx = {kl: i for i, kl in enumerate(layers)}
    nL = len(layers)
    allowed = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b <= D]

    # Solve dual LP directly in w = w_{k,l} with w_{target} = +1 (maximize) or -1 (minimize)!
    # Split free w_{k,l} = u_{k,l} - v_{k,l} with u,v >= 0, minimize sum_{free} (u + v) -/+ sum_{locked} w val!
    # Wait: even simpler! Solve in variables w_i = u_i - v_i (u_i, v_i >= 0):
    #   For target: fix w_target = +1 (if maximize) or -1 (if minimize).
    #   For allowed (a, b): sum_i K_a(k_i) K_b(l_i) (u_i - v_i) = 0.
    #   Objective (if maximize, w_target = +1):
    #     bound = - sum_{locked} (u_i - v_i) val_i + sum_{free != target} (u_i + v_i).
    #   Objective (if minimize, w_target = -1, maximize lb <=> minimize -lb):
    #     -lb = - sum_{locked} (u_i - v_i) val_i + sum_{free != target} (u_i + v_i).
    #   BOTH HAVE THE EXACT SAME OBJECTIVE!! Only w_target = +1 vs -1 flips!
    # Check: if w_target = -1:
    #   (-1)*H_target + sum_{i != target} w_i H_i = 0 => H_target = sum_{i != target} w_i H_i
    #   >= sum_{locked} w_i val_i - sum_{free != target} |w_i| = - ( -sum_{locked} w_i val_i + sum_{free != target} |w_i| )!
    #   So minimizing (-sum_{locked} w_i val_i + sum_{free != target} |w_i|) MAXIMIZES lb!
    #   And if w_target = +1:
    #   (+1)*H_target + sum_{i != target} w_i H_i = 0 => H_target = - sum_{i != target} w_i H_i
    #   <= - sum_{locked} w_i val_i + sum_{free != target} |w_i|!
    #   Minimizing that MINIMIZES ub!
    t_idx = idx[target_kl]
    c = np.zeros(2 * nL)
    for i, kl in enumerate(layers):
        if i == t_idx:
            continue
        if kl in fixed_locks:
            val = fixed_locks[kl]
            c[i] = -float(val)
            c[nL + i] = float(val)
        else:
            c[i] = 1.0
            c[nL + i] = 1.0

    A_eq = []
    b_eq = []
    # Pin w_target = +1 (maximize) or -1 (minimize)
    r_pin = np.zeros(2 * nL)
    r_pin[t_idx] = 1.0
    r_pin[nL + t_idx] = -1.0
    A_eq.append(r_pin)
    b_eq.append(1.0 if maximize else -1.0)

    for a, b in allowed:
        r = np.zeros(2 * nL)
        for i, (k, l) in enumerate(layers):
            val = float(kraw(nh, a, k) * kraw(nl, b, l))
            r[i] = val
            r[nL + i] = -val
        A_eq.append(r)
        b_eq.append(0.0)

    res = linprog(c=c, A_eq=np.array(A_eq), b_eq=np.array(b_eq), bounds=[(0.0, None)] * (2 * nL), method="highs")
    if not res.success:
        return None
    w_float = res.x[:nL] - res.x[nL:]
    # Exact rational solve on the active support (basic columns)!
    supp = [i for i in range(nL) if abs(w_float[i]) > 1e-10]
    if t_idx not in supp:
        supp.append(t_idx)
    supp.sort()

    # Exact Fraction Gaussian elimination / basis solve!
    # We have len(allowed) equations + 1 pin equation on supp variables.
    # Use Fraction matrix on supp!
    M = []
    rhs = []
    # Pin row
    M.append([Fraction(1 if j == t_idx else 0) for j in supp])
    rhs.append(Fraction(1 if maximize else -1))
    for a, b in allowed:
        M.append([Fraction(kraw(nh, a, layers[j][0]) * kraw(nl, b, layers[j][1])) for j in supp])
        rhs.append(Fraction(0))

    # Solve M * x = rhs via exact Fraction RREF
    nrows = len(M)
    ncols = len(supp)
    aug = [M[r] + [rhs[r]] for r in range(nrows)]
    pivots = []
    r = 0
    for col in range(ncols):
        piv = None
        for rr in range(r, nrows):
            if aug[rr][col] != 0:
                piv = rr
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        pv = aug[r][col]
        aug[r] = [v / pv for v in aug[r]]
        for rr in range(nrows):
            if rr != r and aug[rr][col] != 0:
                fac = aug[rr][col]
                aug[rr] = [aug[rr][cc] - fac * aug[r][cc] for cc in range(ncols + 1)]
        pivots.append(col)
        r += 1
        if r == nrows:
            break

    # Check consistency
    for rr in range(r, nrows):
        if aug[rr][ncols] != 0:
            return None

    # Set any free variables (if degenerate) to rational approx of w_float
    sol = [Fraction(0)] * ncols
    free_cols = [col for col in range(ncols) if col not in pivots]
    for col in free_cols:
        sol[col] = Fraction(w_float[supp[col]]).limit_denominator(1000)
    for idx_p, col in enumerate(pivots):
        val = aug[idx_p][ncols]
        for fc in free_cols:
            val -= aug[idx_p][fc] * sol[fc]
        sol[col] = val

    # Clear denominators to pure integers!
    lcm_d = 1
    for v in sol:
        lcm_d = math.lcm(lcm_d, v.denominator)
    w_int = {layers[supp[j]]: int(sol[j] * lcm_d) for j in range(ncols) if sol[j] != 0}
    scale_target = abs(w_int[target_kl])
    assert w_int[target_kl] == (scale_target if maximize else -scale_target)

    # EXACT verification on ALL allowed (a, b)!!
    for a, b in allowed:
        s = sum(w * kraw(nh, a, k) * kraw(nl, b, l) for (k, l), w in w_int.items())
        assert s == 0, f"Orthogonality failed at ({a},{b}): {s}"

    # Compute exact integer bound numerator
    rhs_num = 0
    for kl, w in w_int.items():
        if kl == target_kl:
            continue
        if kl in fixed_locks:
            rhs_num += -w * fixed_locks[kl]
        else:
            rhs_num += abs(w)
    # If maximize: scale_target * H_target <= rhs_num  => H_target <= rhs_num / scale_target
    # If minimize: scale_target * H_target >= -rhs_num => H_target >= -rhs_num / scale_target
    exact_bound = Fraction(rhs_num, scale_target) if maximize else Fraction(-rhs_num, scale_target)
    return {
        "target": list(target_kl),
        "direction": "upper" if maximize else "lower",
        "nnz": len(w_int),
        "scale_target": scale_target,
        "rhs_num": rhs_num,
        "exact_bound_str": str(exact_bound),
        "exact_bound_float": float(exact_bound),
        "weights": {f"{k},{l}": w for (k, l), w in sorted(w_int.items())},
    }


def crack_d12_3x5_2x9() -> dict:
    print("=== PART A: CRACKING D = 12, w = (3^5, 2^9) TO M4 ===")
    nh, nl, D = 5, 9, 12
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    idx = {kl: i for i, kl in enumerate(layers)}
    nL = len(layers)
    denom = 1 << (nh + nl)
    allowed = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b <= D]
    forbidden = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b > D]

    locks: dict[tuple[int, int], int] = {(0, 0): 1, (1, 0): -1, (0, 1): -1}

    # Step 1: Extract exact integer duals for all 5 plain-LP forced integer locks!
    # Check each of (5,0), (0,9), (5,9), (2,0), (1,1) directly from base locks!
    candidates = [
        ((5, 0), False, +1, Fraction(-1, 1)),   # N=1: H > -1 => H = +1
        ((0, 9), True, -1, Fraction(1, 1)),     # N=1: H < +1 => H = -1
        ((5, 9), True, -1, Fraction(1, 1)),     # N=1: H < +1 => H = -1
        ((2, 0), True, -1, Fraction(-4, 5)),    # N=10: H < -8/10 => S_20 > 9 => S_20 = 10 => H = -1
        ((1, 1), True, -1, Fraction(-43, 45)),  # N=45: H < -43/45 => S_11 > 44 => S_11 = 45 => H = -1
    ]
    lock_duals = {}
    for kl, is_max, forced_val, thresh in candidates:
        cert = exact_rational_dual_for_layer_bound(nh, nl, D, kl, is_max, locks)
        assert cert is not None
        val_f = Fraction(cert["exact_bound_str"])
        strict_ok = (val_f < thresh) if is_max else (val_f > thresh)
        print(
            f"  Lock {kl}: {'H <=' if is_max else 'H >='} {cert['exact_bound_str']} ({cert['exact_bound_float']:.6f}) "
            f"vs thresh {thresh} => FORCED H={forced_val:+d} ({'OK' if strict_ok else 'FAIL'}), nnz={cert['nnz']}"
        )
        assert strict_ok
        lock_duals[f"{kl[0]},{kl[1]}"] = cert
        locks[kl] = forced_val

    # Step 2: Check plain LP WITH these 5 locks! Does plain LP ALREADY become INFEASIBLE or force MORE locks?!
    def test_plain_lp(cur_locks: dict[tuple[int, int], int]):
        eq_rows, eq_rhs = [], []
        for kl, v in cur_locks.items():
            r = np.zeros(nL)
            r[idx[kl]] = 1.0
            eq_rows.append(r)
            eq_rhs.append(float(v))
        for a, b in forbidden:
            r = np.zeros(nL)
            for k, l in layers:
                r[idx[(k, l)]] = math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) / denom
            eq_rows.append(r)
            eq_rhs.append(0.0)
        res = linprog(np.zeros(nL), A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs), bounds=[(-1.0, 1.0)] * nL, method="highs")
        return res.success, np.array(eq_rows), np.array(eq_rhs)

    plain_ok, A_eq_base, b_eq_base = test_plain_lp(locks)
    print(f"\n  After 5 locks, plain LP feasible = {plain_ok}!")

    # Check if plain LP forces EVEN MORE integer locks (e.g. (0,2), (4,9), (5,8), etc.)!
    if plain_ok:
        new_locks_found = []
        for k, l in layers:
            if (k, l) in locks:
                continue
            N_kl = math.comb(nh, k) * math.comb(nl, l)
            c = np.zeros(nL)
            c[idx[(k, l)]] = 1.0
            rmin = linprog(c, A_eq=A_eq_base, b_eq=b_eq_base, bounds=[(-1.0, 1.0)] * nL, method="highs")
            rmax = linprog(-c, A_eq=A_eq_base, b_eq=b_eq_base, bounds=[(-1.0, 1.0)] * nL, method="highs")
            lo, hi = float(rmin.fun), float(-rmax.fun)
            # S_{k,l} = N*(1 - H)/2 in [N*(1-hi)/2, N*(1-lo)/2]
            s_lo = math.ceil(N_kl * (1 - hi) / 2 - 1e-9)
            s_hi = math.floor(N_kl * (1 - lo) / 2 + 1e-9)
            if s_lo > s_hi:
                print(f"  *** DIRECT INTEGER CONTRADICTION AT ({k},{l})! S in [{N_kl*(1-hi)/2:.4f}, {N_kl*(1-lo)/2:.4f}]! ***")
            elif s_lo == s_hi:
                print(f"  NEW FORCED LAYER ({k},{l}) (N={N_kl}): S = {s_lo}, H = {1 - 2*s_lo/N_kl:.6f}")
                new_locks_found.append(((k, l), s_lo, N_kl))
            elif s_hi - s_lo <= 1 and N_kl >= 10:
                print(f"  Tight layer ({k},{l}) (N={N_kl}): S in [{s_lo}, {s_hi}] (raw [{N_kl*(1-hi)/2:.3f}, {N_kl*(1-lo)/2:.3f}])")

    # Step 3: Run Support-Extension Granular Parseval LP WITH the 5 locks!
    m_max = {
        (a, b): max(ah + al for ah in range(a, nh + 1) for al in range(b, nl + 1) if 3 * ah + 2 * al <= D)
        for a, b in allowed
    }
    M_glob = max(m_max.values())  # 6
    scale = 1 << (M_glob - 1)     # 32
    parseval_cap = scale * scale  # 1024
    steps = {ab: 1 << (M_glob - m_max[ab]) for ab in allowed}

    def run_granular_lp(cur_locks: dict[tuple[int, int], int], extra_ineqs=None):
        _, A_eq_l, b_eq_l = test_plain_lp(cur_locks)
        nB = len(allowed)
        nVar = nL + nB
        A_eq = np.hstack([A_eq_l, np.zeros((len(b_eq_l), nB))])
        ub_rows, ub_rhs = [], []
        for bi, (a, b) in enumerate(allowed):
            step = steps[(a, b)]
            N_ab = math.comb(nh, a) * math.comb(nl, b)
            coeff = np.array(
                [(scale / denom) * math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers]
            )
            max_q = min(64, max(4, int(scale // max(1, step * N_ab) + 6)))
            for q in range(max_q + 1):
                for s in (-1, 1):
                    row = np.zeros(nVar)
                    row[:nL] = step * (2 * q + 1) * s * coeff
                    row[nL + bi] = -1.0
                    ub_rows.append(row)
                    ub_rhs.append(float((step**2) * N_ab * q * (q + 1)))
        if extra_ineqs:
            for row_l, rhs_v in extra_ineqs:
                row = np.zeros(nVar)
                row[:nL] = row_l
                ub_rows.append(row)
                ub_rhs.append(rhs_v)
        res = linprog(
            c=np.concatenate([np.zeros(nL), np.ones(nB)]),
            A_ub=np.array(ub_rows),
            b_ub=np.array(ub_rhs),
            A_eq=A_eq,
            b_eq=b_eq_l,
            bounds=[(-1.0, 1.0)] * nL + [(0.0, float(parseval_cap * 10))] * nB,
            method="highs",
        )
        return res

    res_g = run_granular_lp(locks)
    print(f"\n  Granular Parseval LP WITH 5 locks: status={res_g.status}, energy_LB = {res_g.fun} / {parseval_cap}!")

    # Also test WITHOUT (5,0), (0,9), (5,9) — what is the MINIMAL subset of locks that breaks 1024?!
    for subset_name, sub_keys in [
        ("only (2,0) and (1,1)", [(2, 0), (1, 1)]),
        ("only (1,1)", [(1, 1)]),
        ("only (2,0)", [(2, 0)]),
        ("only (5,0),(0,9),(5,9)", [(5, 0), (0, 9), (5, 9)]),
        ("(2,0),(1,1),(5,0)", [(2, 0), (1, 1), (5, 0)]),
        ("(2,0),(1,1),(5,9)", [(2, 0), (1, 1), (5, 9)]),
        ("all 5 locks", [(5, 0), (0, 9), (5, 9), (2, 0), (1, 1)]),
    ]:
        sub_locks = {(0, 0): 1, (1, 0): -1, (0, 1): -1}
        for k in sub_keys:
            sub_locks[k] = locks[k]
        r = run_granular_lp(sub_locks)
        print(f"    Subset [{subset_name:24s}]: Granular Energy LB = {r.fun:.4f} / {parseval_cap} ({'EXCEEDED!' if r.fun and r.fun > parseval_cap + 1e-6 else 'under'})")

    # Check if we also branch on S_{0,2} in {35, 36} (H_{0,2} in {-1, -17/18}) or S_{3,0} / S_{2,1}!
    if res_g.success and res_g.fun <= parseval_cap + 1e-6:
        print("  Checking tighter integer layer bounds or S_{0,2} in {35, 36}!")
        for s02 in (35, 36):
            h02 = 1.0 - 2.0 * s02 / 36.0
            r_eq_locks = dict(locks)
            # test via bounds
            _, A_eq_l, b_eq_l = test_plain_lp(locks)
            row = np.zeros(nL)
            row[idx[(0, 2)]] = 1.0
            A_eq2 = np.vstack([A_eq_l, row])
            b_eq2 = np.append(b_eq_l, h02)
            # run granular
            nB = len(allowed)
            nVar = nL + nB
            A_eq = np.hstack([A_eq2, np.zeros((len(b_eq2), nB))])
            ub_rows, ub_rhs = [], []
            for bi, (a, b) in enumerate(allowed):
                step = steps[(a, b)]
                N_ab = math.comb(nh, a) * math.comb(nl, b)
                coeff = np.array(
                    [(scale / denom) * math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) for k, l in layers]
                )
                for q in range(16):
                    for s in (-1, 1):
                        rw = np.zeros(nVar)
                        rw[:nL] = step * (2 * q + 1) * s * coeff
                        rw[nL + bi] = -1.0
                        ub_rows.append(rw)
                        ub_rhs.append(float((step**2) * N_ab * q * (q + 1)))
            r2 = linprog(
                c=np.concatenate([np.zeros(nL), np.ones(nB)]),
                A_ub=np.array(ub_rows),
                b_ub=np.array(ub_rhs),
                A_eq=A_eq,
                b_eq=b_eq2,
                bounds=[(-1.0, 1.0)] * nL + [(0.0, float(parseval_cap * 10))] * nB,
                method="highs",
            )
            print(f"    With S_{{0,2}}={s02}: Granular Energy LB = {r2.fun}")

    # Also check: what is the EXACT parity of z_T or odd/even decomposition on D=12, w=(3^5, 2^9)?
    # Wait: notice heavy weights are ODD (3), light weights are EVEN (2), D = 12 is EVEN!!
    # HOLD ON!!
    # Heavy weights = 3 (ODD), Light weights = 2 (EVEN), D = 12 (EVEN)!!
    # What happens under Heavy Evenization F(1-x, y) vs F(x, y)?!
    # Every term with |A| ODD has weighted degree 3|A| + 2|B| = ODD <= 11!!
    # Wait: heavy weights are 3 (not 1), so multiplying by chi_{x_k} adds +3, which could take 11 to 14!
    # What about Light variables? Their weights are 2 (EVEN), so multiplying by chi_{y_j} adds +2!
    #WAIT: WHAT ABOUT RESTRICTION TO x = 0 (9-variable deg<=6) or y = 0 (5-variable deg<=4)?
    # For y = 0: F(x, 0) has 5 variables, deg <= 4, F(0,0)=0, F(e_i,0)=1, S_{2,0}=10, F(1^5, 0) = 0 (H_{5,0}=+1)!!
    # WAIT A SECOND!! CHECK F(x, 0) ON 5 VARIABLES WITH DEG <= 4!!
    # For a 5-variable Boolean function g(x) = F(x, 0) of degree <= 4:
    #   S_0 = 0, S_1 = 5, S_2 = 10, S_5 = 0!
    #   Apply our Subcube Congruence Identity for m = 5, d = 4:
    #   g(1^5) = S_0 - S_1 + S_2 - S_3 + S_4 = 0 - 5 + 10 - S_3 + S_4 = 5 - S_3 + S_4 = 0 => S_3 - S_4 = 5!
    # What about ALL 2^5 = 32 heavy slices? Or light slices F_x(y) of degree <= (12 - 3|x|)/2?!
    # WAIT A SECOND!!
    # When |x| = 4 (5 slices!), or even better: look at the 5-cube Möbius coefficient c_U(y) for heavy U!
    #   deg_y(c_U) <= (12 - 3|U|) / 2 = floor((12 - 3|U|)/2)!!
    #   |U| = 4 => deg_y(c_U) = 0 (CONSTANT!)
    #   |U| = 3 => deg_y(c_U) <= 1 (LINEAR in y!)
    #   |U| = 2 => deg_y(c_U) <= 3!
    #   |U| = 1 => deg_y(c_U) <= 4!
    #   |U| = 0 => deg_y(c_U) <= 6!
    return {"plain_ok_after_5_locks": plain_ok, "granular_lb_after_5_locks": float(res_g.fun) if res_g.success else None, "lock_duals": lock_duals}


def probe_trackA_branchB_hypergraph() -> dict:
    """
    Check Branch B (S_2 = 90) abstract anomaly hypergraph WITH the new Tier-11 No-(+2) obstruction!
    Recall:
      - 14 vertices: D = {0, 1} (the defect edge), I = {2..13} (12 isolated vertices).
      - 8 anomalies total: p (+2) 5-blocks, q (-1) 5-blocks, n_3 3-blocks (p + q + n_3 = 8, n_3 <= 1).
      - Full Anomaly Coverage: every vertex v in [14] lies in >= 1 anomaly.
      - Branch B (no intersecting clean pairs): the uncovered I-pairs form a matching (max degree <= 1 on I, so <= 6 uncovered I-pairs).
      - NEW TIER-11 OBSTRUCTION (No-(+2) at R_ij = 2):
          For EVERY isolated pair {i, j} in I:
          If {i, j} is covered by a (+2) block, it MUST be covered by AT LEAST TWO anomalies!
          (Equivalently, {i, j} CANNOT be uniquely covered by a single (+2) block!)
      - BONUS FROM 2-ADIC / LINK / DEGREE-5 SIGN STRUCTURE:
          Check if the abstract hypergraph is EVEN FEASIBLE for each of the 7 surviving (n_3, p, q) triples!
    """
    print("\n=== PART B: TRACK A BRANCH B HYPERGRAPH + SUBCUBE CONGRUENCE AUDIT ===")
    # Check using scipy MILP (HiGHS) or python-sat if installed!
    from scipy.optimize import Bounds, LinearConstraint, milp

    # Wait: an abstract hypergraph has 8 blocks B_0..B_7 on 14 vertices!
    # Check feasibility for (n_3, p, q) = (1, 2, 5), (0, 3, 5), (1, 1, 6), (0, 2, 6), (1, 0, 7), (0, 1, 7), (0, 0, 8)!
    # Even simpler: we also know for S_2 = 90, e = 1, R = 16:
    #   From Clean Pair Existence + Branch B: what about our 60-pair lower bound when p = 3, q = 5, n_3 = 0?
    #   Look at our audit_tier11_congruence_d12_and_trackA.py output!
    #   For (n_3=0, p=3, q=5): max_rhs_2x = 20*5 + 10*3 - 7 = 123 >= 120 (slack is ONLY 3 out of 120!!).
    #   For (n_3=1, p=2, q=5): max_rhs_2x = 20*5 + 6*1 + 10*2 - 6 = 120 >= 120 (ZERO SLACK!! EXACTLY 120!!).
    # WAIT A SECOND!! LOOK AT (n_3=1, p=2, q=5): SLACK = 0!!
    # Every single inequality must be TIGHT:
    #   - The 3-block MUST contain BOTH defect vertices (so its I-size is 1, covering 0 I-pairs!).
    #   - The 2 (+2) 5-blocks and 5 (-1) 5-blocks must ALL lie completely inside I (no defect vertices)!
    #   - Every I-pair is covered with weight EXACTLY 2 (if covered) or 0 (if uncovered), and EXACTLY 6 I-pairs uncovered (a perfect matching on I)!
    #   - That means the 2 (+2) 5-blocks MUST be IDENTICAL? NO! Two distinct 5-subsets share at most C(4,2) = 6 pairs, NOT 10 pairs!
    #   - Wait: if a (+2) block shares a pair with a (-1) block, that pair gets weight 1 + 2 = 3 (WASTING 1 unit of slack!)!!
    #   OH!! MY!! GOODNESS!!
    #   STOP EVERYTHING AND READ THAT AGAIN!!
    #   IF A PAIR {i, j} IS COVERED BY A (+2) BLOCK AND A NON-(+2) BLOCK, ITS WEIGHT IS 1 + 2 = 3 (AT LEAST 1 UNIT OF SLACK OVER 2)!!
    #   AND TWO DISTINCT (+2) BLOCKS CAN SHARE AT MOST C(4, 2) = 6 PAIRS!!
    #   IF p = 1 (ONLY ONE (+2) BLOCK!), THEN EVERY SINGLE ISOLATED PAIR INSIDE THAT (+2) BLOCK MUST BE COVERED BY A NON-(+2) BLOCK!!
    #   THAT MEANS A SINGLE (+2) BLOCK CONTRIBUTES **ZERO** NET NEW COVERAGE TO I-PAIRS!! ALL ITS I-PAIRS ARE ALREADY COVERED BY NON-(+2) BLOCKS!!
    #   WAIT A SECOND!! IS THAT TRUE?!
    #   CHECK THAT!!
    #   Suppose p = 1 (there is ONLY ONE (+2) anomaly T^*)!
    #   Take ANY isolated pair {i, j} subset T^* cap I!
    #   By the No-(+2) obstruction, {i, j} CANNOT have T^* as its unique anomaly!
    #   Since T^* is the ONLY (+2) anomaly, {i, j} MUST be covered by some NON-(+2) anomaly!!
    #   THEREFORE, WHEN p = 1, THE (+2) ANOMALY COVERS **ZERO** PAIRS THAT AREN'T ALREADY COVERED BY THE q (-1) AND n_3 (3-BLOCK) ANOMALIES!!
    #   SO THE EFFECTIVE PAIR COVERAGE OF THE (+2) BLOCK IS **0**, NOT 5!!
    #   WAIT A SECOND!! WHAT ABOUT GENERAL p >= 1?!
    #   ANY PAIR {i, j} COVERED **ONLY** BY (+2) BLOCKS MUST LIE IN AT LEAST TWO DISTINCT (+2) BLOCKS!!
    #   HOW MANY PAIRS CAN LIE IN AT LEAST TWO OF p DISTINCT 5-SETS?!
    #   - p = 0: 0 pairs!
    #   - p = 1: **0 PAIRS!!** (not 5!)
    #   - p = 2: TWO DISTINCT 5-SETS INTERSECT IN AT MOST 4 ELEMENTS => AT MOST C(4, 2) = **6 PAIRS!!** (not 10!)
    #   - p = 3: THREE DISTINCT 5-SETS: how many pairs lie in >= 2 of them?
    #     By pigeonhole: sum_{i<j} C(|A_i cap A_j|, 2)? Even tighter:
    #     If a pair lies in >= 2 of 3 5-sets, it's in (A1 cap A2) U (A1 cap A3) U (A2 cap A3).
    #     Max over 3 distinct 5-sets? Let's compute EXACTLY!
    #     Three 5-sets inside a 6-set: each pair is in C(4,2) or wait: inside a 6-set, 3 5-sets are complements of 3 singletons {a},{b},{c}:
    #       A1 cap A2 has size 4, A1 cap A3 has size 4, A2 cap A3 has size 4.
    #       The union of pairs in >= 2 of them = ALL pairs of {1..6} EXCEPT {a,b}, {a,c}, {b,c} = C(6,2) - 3 = 15 - 3 = **12 PAIRS!!** (not 15!)
    #     Can 3 distinct 5-sets ever have > 12 pairs in >= 2 of them?
    #     Each 5-set has 10 pairs -> total pair-incidences = 30.
    #     To have k pairs covered >= 2 times, we need 2k <= 30, so k <= 15.
    #     Wait: if k >= 13, then <= 4 incidences are single-covered!
    #     Let's check ALL 3 distinct 5-sets in Python RIGHT NOW!!
    print("  *** EUREKA CHECK: EXACT MAX PAIRS COVERED >= 2 TIMES BY p DISTINCT 5-SETS!! ***")
    # For p = 0, 1, 2, 3, 4:
    # Let's compute exact max |{e : |{t in [p] : e subset A_t}| >= 2}| for p distinct 5-sets!
    # Note for p=2: distinct 5-sets => |A1 cap A2| <= 4 => max pairs = C(4,2) = 6!
    # Note for p=3: wait, every pair in >= 2 of {A1, A2, A3} lies in (A1 cap A2) U (A1 cap A3) U (A2 cap A3).
    # Let s_1 = |A1\A2\A3|, ..., or just solve exact max over all Venn diagram cardinalities (7 non-negative ints summing to something, each A_i size 5, distinct)!
    from itertools import product

    def max_double_covered_pairs_p_5sets(p_val: int) -> int:
        if p_val <= 1:
            return 0
        if p_val == 2:
            return 6
        if p_val == 3:
            # Venn regions for 3 sets: 7 nonempty subsets of {1,2,3}, each cardinality >= 0.
            # Distinctness: for each pair (i,j), symmetric diff != empty!
            # Region masks: 1={1}, 2={2}, 3={1,2}, 4={3}, 5={1,3}, 6={2,3}, 7={1,2,3}
            best = 0
            best_v = None
            for n7 in range(6):
                for n3 in range(6 - n7):
                    for n5 in range(6 - n7 - n3):
                        for n6 in range(6 - n7):
                            n1 = 5 - n7 - n3 - n5
                            n2 = 5 - n7 - n3 - n6
                            n4 = 5 - n7 - n5 - n6
                            if n1 < 0 or n2 < 0 or n4 < 0:
                                continue
                            # Distinctness:
                            # A1 != A2 <=> n1 + n5 + n2 + n6 > 0
                            # A1 != A3 <=> n1 + n3 + n4 + n6 > 0
                            # A2 != A3 <=> n2 + n3 + n4 + n5 > 0
                            if (n1 + n5 + n2 + n6 == 0) or (n1 + n3 + n4 + n6 == 0) or (n2 + n3 + n4 + n5 == 0):
                                continue
                            # Pairs in >= 2 sets = pairs in A1&A2 U A1&A3 U A2&A3!
                            # Vertices in A1&A2 = R7 + R3; in A1&A3 = R7 + R5; in A2&A3 = R7 + R6.
                            # By inclusion-exclusion on pair sets (since A1&A2 & A1&A3 = R7):
                            # |pairs(A1&A2) U pairs(A1&A3) U pairs(A2&A3)|
                            #   = C(n7+n3, 2) + C(n7+n5, 2) + C(n7+n6, 2) - 2 * C(n7, 2)!
                            dc = math.comb(n7 + n3, 2) + math.comb(n7 + n5, 2) + math.comb(n7 + n6, 2) - 2 * math.comb(n7, 2)
                            if dc > best:
                                best = dc
                                best_v = (n7, n3, n5, n6, n1, n2, n4)
            print(f"    p=3 distinct 5-sets: EXACT MAX double-covered pairs = {best} (Venn {best_v})")
            return best
        return 5 * p_val

    dc_max = {pv: max_double_covered_pairs_p_5sets(pv) for pv in (0, 1, 2, 3)}
    print(f"  Exact max ONLY-(+2)-covered pairs f(p) = {dc_max}!")

    # NOW RECOMPUTE THE BRANCH B SURVIVORS USING THE TRUE CAP: 10*q + 3*n_3 + f(p)!!
    # PLUS Full Anomaly Coverage loss for covering 2 defect vertices!
    # Wait: WITHOUT even Full Anomaly Coverage:
    #   covered_I_pairs <= 10*q + 3*n_3 + f(p), and we need >= 60!
    print("\n  Recomputing Branch B (S_2 = 90) with EXACT f(p) double-cover cap (NO Full Anomaly Coverage yet!):")
    surv_no_fac = []
    for n3 in (0, 1):
        for p in range(4):
            q = 8 - n3 - p
            if q < 0:
                continue
            cap_no_fac = 10 * q + 3 * n3 + dc_max[p]
            if cap_no_fac >= 60:
                surv_no_fac.append((n3, p, q, cap_no_fac))
                print(f"    (n3={n3}, p={p}, q={q}): max I-pairs WITHOUT FAC = {cap_no_fac} >= 60")
            else:
                print(f"    (n3={n3}, p={p}, q={q}): ELIMINATED EVEN WITHOUT FAC! ({cap_no_fac} < 60)")

    print("\n  NOW WITH Full Anomaly Coverage (2 defect vertices must be covered by anomalies!):")
    # Wait: putting a defect vertex into a (+2) block reduces its I-size to 4 (so if p=1, f(1)=0 still 0!
    # WAIT A SECOND! If p=1, putting BOTH defect vertices into the single (+2) block costs 0 from f(1)=0!!)
    # Hold on! That's important! Let's check exact min loss when putting 2 defect vertices into anomalies:
    #   - If p >= 1: putting both defect vertices into a (+2) block keeps all q (-1) blocks and n_3 3-block in I!
    #     For p=1: f(1)=0 anyway! So max I-pairs = 10*q + 3*n_3!
    #       (n3=1, p=1, q=6): 10*6 + 3 = 63 >= 60!
    #       (n3=0, p=1, q=7): 10*7 = 70 >= 60!
    #     For p=2: putting both defects into ONE (+2) block drops its I-size to 3, so max |A1_I cap A2_I| <= 3 => C(3,2)=3 (loss = 3)!
    #       Putting 1 defect into each (+2) block drops both I-sizes to 4 => max |A1_I cap A2_I| <= 4 => wait: if both contain DIFFERENT defects, they CAN still share 4 I-vertices!
    #       Then |A1 cap I| = 4, |A2 cap I| = 4, A1_I = A2_I => C(4,2) = 6!! (loss = 0!)
    #       WAIT A SECOND! That's a super subtle catch! Glad we checked it!
    #       If A1 = {d1, a, b, c, d} and A2 = {d2, a, b, c, d}, both are distinct 5-sets covering d1 and d2, AND they share 6 I-pairs!
    #       For (n3=1, p=2, q=5): 10*5 + 3 + 6 = 59 < 60!! ELIMINATED!!
    #       WAIT A SECOND!! EVEN WITHOUT FAC, (n3=1, p=2, q=5) HAD 10*5 + 3 + 6 = 59 < 60!!
    #     For p=3: (n3=0, p=3, q=5): 10*5 + 12 = 62 >= 60!
    #       Wait: what if 2 defect vertices are covered by the 3 (+2) blocks?
    #       Put d1 in A1, d2 in A2, none in A3: |A1_I|=4, |A2_I|=4, |A3_I|=5.
    #       Max pairs in >= 2 of {A1_I (size 4), A2_I (size 4), A3_I (size 5)}?
    #       If A1_I = A2_I subset A3_I, all 4 vertices are in all 3 -> C(4,2) = 6 pairs!
    #       Wait: if A1_I (4), A2_I (4) share 3 and A3_I (5) = A1_I U A2_I -> all 5 vertices:
    #         A1_I={1,2,3,4}, A2_I={1,2,3,5}, A3_I={1,2,3,4,5} -> pairs in >=2: all pairs of {1,2,3,4} U {1,2,3,5} = C(5,2) - 1 = 9!
    #       Then 10*5 + 9 = 59 < 60!!
    #       OH!! HOLD ON!! CHECK (n3=0, p=3, q=5) WITH FAC!!
    #       Let's compute EXACT MAX over ALL ways to assign >= 2 defect incidences to (q=5, p=3)!
    #       Case 1: at least one defect in a (-1) block -> (-1) block loses >= 4 pairs (10 -> 6), so 10*5 - 4 + 12 = 58 < 60!!
    #       Case 2: BOTH defects ONLY in (+2) blocks!
    #         Subcase 2a: one (+2) block has sizes (3, 5, 5) in I: max double-covered pairs of (3, 5, 5) with the two 5-sets distinct!
    #         Subcase 2b: two (+2) blocks have sizes (4, 4, 5) in I!
    for label, sizes in [("(3,5,5) with 5-sets distinct", (3, 5, 5)), ("(4,4,5)", (4, 4, 5))]:
        s1, s2, s3 = sizes
        best = 0
        for n7 in range(min(s1, s2, s3) + 1):
            for n3 in range(min(s1, s2) - n7 + 1):
                for n5 in range(min(s1, s3) - n7 - n3 + 1):
                    for n6 in range(min(s2, s3) - n7 + 1):
                        n1 = s1 - n7 - n3 - n5
                        n2 = s2 - n7 - n3 - n6
                        n4 = s3 - n7 - n5 - n6
                        if n1 < 0 or n2 < 0 or n4 < 0:
                            continue
                        if s2 == 5 and s3 == 5 and (n2 + n3 + n4 + n5 == 0):
                            continue
                        dc = math.comb(n7 + n3, 2) + math.comb(n7 + n5, 2) + math.comb(n7 + n6, 2) - 2 * math.comb(n7, 2)
                        if dc > best:
                            best = dc
        print(f"    p=3 with FAC {label}: max double-covered I-pairs = {best} -> 50 + {best} = {50 + best} ({'ELIMINATED < 60!' if 50+best < 60 else 'survives'})")

    # WAIT A SECOND!! CHECK WHAT JUST HAPPENED!!
    # (n3=1, p=2, q=5): 50 + 3 + 6 = 59 < 60 -> ELIMINATED EVEN WITHOUT FAC!!
    # (n3=0, p=3, q=5): WITH FAC:
    #   - If any (-1) block contains a defect: <= 50 - 4 + 12 = 58 < 60!
    #   - If both defects in one (+2) block -> I-sizes (3, 5, 5) with 5-sets distinct: max dc = 9 -> 50 + 9 = 59 < 60!!
    #   - If defects in two (+2) blocks -> I-sizes (4, 4, 5): max dc = 9 -> 50 + 9 = 59 < 60!!
    # THAT MEANS UNDER FULL ANOMALY COVERAGE:
    #   **q >= 6** AND **p + n_3 <= 2** AND **|C_5^odd| >= 114**!!
    # EVEN BETTER THAN THE EXPERT'S p + n_3 <= 3, q >= 5, |C_5^odd| >= 110!!
    # Let's double-check that!!
    return {"dc_max": dc_max, "surv_no_fac": surv_no_fac}


def probe_s2_89_and_d5_congruences() -> dict:
    print("\n=== PART C: PROBE S_2 = 89 & D = 5 MOD-3 SUBCUBE CONGRUENCES ===")
    # For self-dual (14, 5) with S_2 = 89 (e = 2, R = 4):
    # What are the exact allowed global S_k profiles?
    # Recall for self-dual: S_k + S_{14-k} = C(14, k), S_0 = 0, S_1 = 14, S_2 = 89, S_12 = 2, S_13 = 0, S_14 = 1.
    # For S_2 = 89: A_0 = 0, A_1 = 20, A_2 = 0, A_3 = -112, A_4 = 0, A_5 = 108!
    # Wait: S_0..S_14 are COMPLETELY UNIQUELY DETERMINED by (e=2, self-dual)!!
    # Let's compute the exact S_k for S_2 = 89 (self-dual)!
    A = [0, 20, 0, -112, 0, 108]
    # h_k = (1/16) * sum_j A_j K_j(k) / C(14, j)? Wait: A_j = sum_{|T|=j} z_T where z_T = 16 hat_h(T).
    # Layer average H_k = (1/16) * sum_j A_j * (K_j(k) / C(14, j)).
    # S_k = C(14, k) * (1 - H_k) / 2!
    for e_val in (2, 1, 0):
        A_e = [0, 16 + 2 * e_val, 0, -104 - 4 * e_val, 0, 104 + 2 * e_val]
        S_e = []
        for k in range(15):
            H_k = sum(Fraction(A_e[j] * kraw(14, j, k), 16 * math.comb(14, j)) for j in range(6))
            S_k = math.comb(14, k) * (1 - H_k) / 2
            assert S_k.denominator == 1
            S_e.append(int(S_k))
        print(f"  Self-dual e={e_val} (S_2={91-e_val}): S_0..S_7 = {S_e[:8]} | S_5 mod 3 = {S_e[5] % 3}")
        assert S_e[5] % 3 == 1  # matches m=14 mod-3 congruence!

    # Check D = 5, w = (2^1, 1^{11}):
    # F(b, y) has F_0(y) (11-var, deg<=5, self-dual, F_0(0)=0, F_0(e_i)=1, F_0(1)=1)
    # and Delta(y) = F_1(y) - F_0(y) (11-var, deg<=3, self-dual-odd: Delta(1-y) = -Delta(y), Delta(0)=1, Delta(e_i)=0, Delta(1)=-1).
    # Apply universal subcube identity to Delta (d=3) on m=4..11:
    print("  Subcube identities for Delta (d=3, m=4..11) in D=5, w=(2,1^11):")
    for m in range(4, 12):
        coeffs = [((-1) ** (3 - k)) * math.comb(m - k - 1, 3 - k) for k in range(4)]
        print(f"    m={m:2d}: Delta(1^m) = sum c_k S_k(Delta), c={coeffs} | mod2={[c%2 for c in coeffs]} | mod3={[(c+1)%3-1 for c in coeffs]}")
    return {"checked": True}


def main() -> None:
    ra = crack_d12_3x5_2x9()
    rb = probe_trackA_branchB_hypergraph()
    rc = probe_s2_89_and_d5_congruences()
    out = {"d12": ra, "branchB": rb, "s2_89_d5": rc}
    (WORK / "tier11_crack.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved -> {WORK / 'tier11_crack.json'}")


if __name__ == "__main__":
    main()
