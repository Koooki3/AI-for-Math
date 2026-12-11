"""
Extract the MINIMAL exact pure-integer M4 certificate chain proving:
  NO normalized completely sensitive Boolean function F : {0,1}^5 x {0,1}^9 -> {0,1}
  has weighted degree <= 12 under weights (3^5, 2^9)!

Chain (ONLY 4 exact integer duals, ZERO search, ZERO MILP!):
  1. Plain Krawtchouk dual: S_{3,0} <= 9.603 < 10  ==>  S_{3,0} <= 9
  2. Granular Parseval dual: S_{0,2} <= 35         ==>  E > 1024  ==>  S_{0,2} = 36
  3. Granular Parseval dual: S_{1,9} <= 2          ==>  E > 1024  ==>  S_{1,9} >= 3
  4. Granular Parseval dual: S_{3,0} <= 9 & S_{0,2} = 36 & S_{1,9} >= 3 ==> E > 1024!

Verify every single dual in exact arbitrary-precision Python integers!
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "work" / "tier11-d12"
WORK.mkdir(parents=True, exist_ok=True)

NH, NL, D = 5, 9, 12
LAYERS = [(k, l) for k in range(NH + 1) for l in range(NL + 1)]
IDX = {kl: i for i, kl in enumerate(LAYERS)}
NLAY = len(LAYERS)
DENOM = 1 << (NH + NL)  # 16384
N_VEC = [math.comb(NH, k) * math.comb(NL, l) for k, l in LAYERS]
ALLOWED = [(a, b) for a in range(NH + 1) for b in range(NL + 1) if 3 * a + 2 * b <= D]
FORBIDDEN = [(a, b) for a in range(NH + 1) for b in range(NL + 1) if 3 * a + 2 * b > D]


def kraw(n: int, j: int, k: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(k, r) * math.comb(n - k, j - r)
        for r in range(min(j, k) + 1)
        if j - r <= n - k
    )


# Precompute Support-Extension Granularity parameters for D=12, w=(3^5, 2^9)
M_MAX = {
    (a, b): max(ah + al for ah in range(a, NH + 1) for al in range(b, NL + 1) if 3 * ah + 2 * al <= D)
    for a, b in ALLOWED
}
M_GLOB = max(M_MAX.values())  # 6
SCALE = 1 << (M_GLOB - 1)     # 32
CAP = SCALE * SCALE           # 1024
STEPS = {ab: 1 << (M_GLOB - M_MAX[ab]) for ab in ALLOWED}


def extract_plain_upper_bound_dual(target_kl: tuple[int, int]) -> dict:
    """
    Find exact integer weights w_{k,l} on H_{k,l} (equivalently on L_{k,l} = N_{k,l}*H_{k,l} = N_{k,l} - 2*S_{k,l})
    such that:
      - sum_{k,l} w_{k,l} * K_a(k) * K_b(l) = 0 for ALL allowed (a, b)
      - w_{target} < 0 (since lower-bounding H_{target} <=> upper-bounding S_{target}!)
    Using H_{0,0}=1, H_{1,0}=-1, H_{0,1}=-1 and -1 <= H_{k,l} <= 1 for all others!
    """
    t_idx = IDX[target_kl]
    base_locks = {(0, 0): 1, (1, 0): -1, (0, 1): -1}
    # Minimize (-sum_{locked} w_i val_i + sum_{free != target} |w_i|) subject to w_target = -1, orthogonality!
    c = np.zeros(2 * NLAY)
    for i, kl in enumerate(LAYERS):
        if i == t_idx:
            continue
        if kl in base_locks:
            val = base_locks[kl]
            c[i] = -float(val)
            c[NLAY + i] = float(val)
        else:
            c[i] = 1.0
            c[NLAY + i] = 1.0
    A_eq, b_eq = [], []
    r_pin = np.zeros(2 * NLAY)
    r_pin[t_idx] = 1.0
    r_pin[NLAY + t_idx] = -1.0
    A_eq.append(r_pin)
    b_eq.append(-1.0)
    for a, b in ALLOWED:
        r = np.zeros(2 * NLAY)
        for i, (k, l) in enumerate(LAYERS):
            v = float(kraw(NH, a, k) * kraw(NL, b, l))
            r[i] = v
            r[NLAY + i] = -v
        A_eq.append(r)
        b_eq.append(0.0)
    res = linprog(c=c, A_eq=np.array(A_eq), b_eq=np.array(b_eq), bounds=[(0.0, None)] * (2 * NLAY), method="highs")
    assert res.success
    w_f = res.x[:NLAY] - res.x[NLAY:]
    supp = sorted({i for i in range(NLAY) if abs(w_f[i]) > 1e-10} | {t_idx})
    # Exact Fraction RREF on supp
    M = [[Fraction(1 if j == t_idx else 0) for j in supp]]
    rhs = [Fraction(-1)]
    for a, b in ALLOWED:
        M.append([Fraction(kraw(NH, a, LAYERS[j][0]) * kraw(NL, b, LAYERS[j][1])) for j in supp])
        rhs.append(Fraction(0))
    nrows, ncols = len(M), len(supp)
    aug = [M[r] + [rhs[r]] for r in range(nrows)]
    pivots = []
    r = 0
    for col in range(ncols):
        piv = next((rr for rr in range(r, nrows) if aug[rr][col] != 0), None)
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
    sol = [Fraction(0)] * ncols
    free_cols = [col for col in range(ncols) if col not in pivots]
    for col in free_cols:
        sol[col] = Fraction(w_f[supp[col]]).limit_denominator(1000)
    for idx_p, col in enumerate(pivots):
        val = aug[idx_p][ncols]
        for fc in free_cols:
            val -= aug[idx_p][fc] * sol[fc]
        sol[col] = val
    lcm_d = 1
    for v in sol:
        lcm_d = math.lcm(lcm_d, v.denominator)
    w_int = {LAYERS[supp[j]]: int(sol[j] * lcm_d) for j in range(ncols) if sol[j] != 0}
    # Verify exact orthogonality on all allowed (a, b)
    for a, b in ALLOWED:
        assert sum(w * kraw(NH, a, k) * kraw(NL, b, l) for (k, l), w in w_int.items()) == 0
    # Wait: in Lean we use layer-sum L(k, l) = sum_{|x|=k, |y|=l} h(x,y) = N_{k,l} * H_{k,l} = N_{k,l} - 2 S_{k,l}!
    # Notice: sum w_{k,l} H_{k,l} = sum (w_{k,l} / N_{k,l}) L_{k,l}!
    # Let's clear N_{k,l} denominators too so the certificate is PURE INTEGER weights c_{k,l} on L(k,l)!!
    # Wait: sum c_{k,l} L(k,l) = 0 iff for all allowed (a, b):
    #   sum_{k,l} c_{k,l} * N_{k,l} * K_a(k) * K_b(l) = 0!
    # Wait: w_{k,l} = c_{k,l} * N_{k,l}, so c_{k,l} = w_{k,l} / N_{k,l}. Multiply all by lcm_{kl in supp}(N_{kl}) / gcd!
    c_frac = {kl: Fraction(w, N_VEC[IDX[kl]]) for kl, w in w_int.items()}
    lcm_c = 1
    for v in c_frac.values():
        lcm_c = math.lcm(lcm_c, v.denominator)
    c_int = {kl: int(v * lcm_c) for kl, v in c_frac.items()}
    g = math.gcd(*(abs(v) for v in c_int.values()))
    c_int = {kl: v // g for kl, v in c_int.items()}

    # Verify exact orthogonality in L(k,l) form:
    #   sum c_{k,l} * N_{k,l} * K_a(k) * K_b(l) = 0  for all allowed (a, b)!
    for a, b in ALLOWED:
        assert sum(c * N_VEC[IDX[(k, l)]] * kraw(NH, a, k) * kraw(NL, b, l) for (k, l), c in c_int.items()) == 0

    # Compute exact bound on L_{target} = N_{target} - 2 S_{target}:
    #   (-c_target) * L_target = sum_{kl != target} c_{kl} L_{kl}
    #                         >= sum_{locked} c_{kl} * (N_{kl} * val_{kl}) - sum_{free != target} |c_{kl}| * N_{kl}!
    c_t = -c_int[target_kl]
    assert c_t > 0
    lb_num = 0
    for kl, cv in c_int.items():
        if kl == target_kl:
            continue
        N_kl = N_VEC[IDX[kl]]
        if kl in base_locks:
            lb_num += cv * N_kl * base_locks[kl]
        else:
            lb_num -= abs(cv) * N_kl
    # So c_t * L_target >= lb_num  <=>  c_t * (N_target - 2 S_target) >= lb_num
    # <=> 2 * c_t * S_target <= c_t * N_target - lb_num!
    N_t = N_VEC[t_idx]
    s_ub = Fraction(c_t * N_t - lb_num, 2 * c_t)
    print(f"  Dual 1 (Plain LP, L-weights): S_{target_kl} <= {s_ub} ({float(s_ub):.6f}), nnz={len(c_int)}")
    assert s_ub < 10
    return {
        "target": list(target_kl),
        "c_target_neg": c_t,
        "lb_num_L": lb_num,
        "S_upper_bound_str": str(s_ub),
        "S_upper_bound_float": float(s_ub),
        "nnz": len(c_int),
        "c_L_weights": {f"{k},{l}": cv for (k, l), cv in sorted(c_int.items())},
    }


def extract_granular_parseval_dual(name: str, layer_bounds_S: dict[tuple[int, int], tuple[int, int]]) -> dict:
    """
    Extract an EXACT pure-integer Support-Extension Granular Parseval certificate proving E > 1024!
    Specifically, we find:
      1. For each allowed block (a, b): an exact rational linear multiplier lambda_{a,b}
         satisfying a valid piecewise-linear lower bound:
           sum_{T in (a,b)} z_T^2 >= lambda_{a,b} * A_{a,b} - C_{a,b}
         How? Recall for any q >= 0, s in {-1, +1}, and any alpha in [0, 1]:
           if |lambda| <= step * (2q + 1), even simpler:
           for a convex combination of tangent lines (q, s), OR single tangent line!
         Actually, for ANY real lambda with sign s = sign(lambda) and step d = step[(a,b)]:
           u^2 - lambda * u = (d*m)^2 - lambda*(d*m) = d^2 * (m^2 - (lambda/d)*m).
           Since m is an INTEGER, min_{m in Z} (m^2 - r*m) is achieved at m = round(r/2)!!
           Specifically, let r = |lambda| / d >= 0, and k = floor((r + 1) / 2) = round(r/2) (wait: for m in Z,
           m^2 - r*m >= -(k*r - k^2) for ALL m in Z iff 2k - 1 <= r <= 2k + 1!!).
           CHECK THAT!!
           Let f(m) = m^2 - r*m + (k*r - k^2) = (m - k)*(m + k - r).
           For m >= k + 1: m - k >= 1 and m + k - r >= 2k + 1 - r >= 0 => f(m) >= 0!
           For m <= k - 1: m - k <= -1 and m + k - r <= 2k - 1 - r <= 0 => f(m) >= 0!
           For m = k: f(k) = 0!
           WHOA!! THAT SINGLE ONE-LINE IDENTITY WORKS FOR **EVERY** RATIONAL lambda WITHOUT EVEN CONVEX COMBINATIONS!!
           Let's double check:
             For ANY integer m, ANY integer k >= 0, ANY rational r with 2k - 1 <= r <= 2k + 1, and ANY s in {-1, +1}:
               (d*m)^2 >= (d * r * s) * (d * m) - d^2 * (k * r - k^2)!!
             Wait: multiply by denominator D_lam so everything is PURE INTEGERS!!
             Let L_ab = D_lam * lambda_{a,b} in Z (with s = sign(L_ab)).
             Then r = |L_ab| / (d * D_lam), and 2k - 1 <= r <= 2k + 1
             <=> (2k - 1) * d * D_lam <= |L_ab| <= (2k + 1) * d * D_lam!!
             And for EVERY integer m:
               D_lam * (d * m)^2 >= L_ab * (d * m) - d * (k * |L_ab| - d * D_lam * k^2)!!
             Summing over ALL N_{a,b} elements T in block (a, b):
               D_lam * sum_{T in (a,b)} z_T^2 >= L_ab * A_{a,b} - N_{a,b} * d * (k * |L_ab| - d * D_lam * k^2)!!
             THAT'S **EXACT** FOR EVERY SINGLE RATIONAL lambda_{a,b} — ZERO APPROXIMATION LOSS!!
      2. Then we express sum_{a,b} L_ab * A_{a,b} directly as a linear functional of L(k, l) = N_{k,l} - 2 S_{k,l}:
           Recall A_{a,b} = (SCALE / DENOM) * sum_{k,l} K_a(k) K_b(l) L(k, l)
         Wait: we can ALSO add ANY forbidden-block multiples (which vanish identically on F!)!
         That means we have FULL freedom to choose layer-sum weights c_{k,l} such that:
           sum_{k,l} c_{k,l} * L(k, l) = (DENOM / SCALE) * sum_{a,b allowed} L_{a,b} * A_{a,b}  (= 512 * sum L_{a,b} A_{a,b})
         Wait: in fact, from the LP primal in (S_{k,l}, E_b), the DUAL LP gives the exact optimal multipliers directly!
    """
    # Step 1: Solve primal Granular Parseval LP to verify E > 1024 and extract dual multipliers!
    bnds_S = [(0.0, float(N_VEC[i])) for i in range(NLAY)]
    # Base locks
    bnds_S[IDX[(0, 0)]] = (0.0, 0.0)
    bnds_S[IDX[(1, 0)]] = (5.0, 5.0)
    bnds_S[IDX[(0, 1)]] = (9.0, 9.0)
    for kl, (lo, hi) in layer_bounds_S.items():
        bnds_S[IDX[kl]] = (float(lo), float(hi))

    # Build L-space bounds: L = N - 2*S in [N - 2*hi, N - 2*lo]
    bnds_L = [(float(N_VEC[i] - 2 * hi), float(N_VEC[i] - 2 * lo)) for i, (lo, hi) in enumerate(bnds_S)]

    # Solve primal in (L_{k,l}, E_b) directly (cleaner!)
    nB = len(ALLOWED)
    nVar = NLAY + nB
    A_eq = []
    b_eq = []
    for a, b in FORBIDDEN:
        rw = np.zeros(nVar)
        for i, (k, l) in enumerate(LAYERS):
            rw[i] = float(kraw(NH, a, k) * kraw(NL, b, l))
        A_eq.append(rw)
        b_eq.append(0.0)
    A_ub, b_ub = [], []
    ub_meta = []
    for bi, (a, b) in enumerate(ALLOWED):
        step = STEPS[(a, b)]
        N_ab = math.comb(NH, a) * math.comb(NL, b)
        coeff_L = np.array([(SCALE / DENOM) * kraw(NH, a, k) * kraw(NL, b, l) for k, l in LAYERS])
        for q in range(18):
            for s in (-1, 1):
                rw = np.zeros(nVar)
                rw[:NLAY] = step * (2 * q + 1) * s * coeff_L
                rw[NLAY + bi] = -1.0
                A_ub.append(rw)
                b_ub.append(float((step**2) * N_ab * q * (q + 1)))
                ub_meta.append((bi, a, b, q, s))

    res = linprog(
        c=np.concatenate([np.zeros(NLAY), np.ones(nB)]),
        A_ub=np.array(A_ub),
        b_ub=np.array(b_ub),
        A_eq=np.array(A_eq),
        b_eq=np.array(b_eq),
        bounds=bnds_L + [(0.0, 10000.0)] * nB,
        method="highs",
    )
    assert res.success, f"{name}: LP failed!"
    print(f"\n  [{name}] Float Granular Parseval LB = {res.fun:.4f} / {CAP}")
    assert res.fun > CAP + 1e-3, f"{name}: did NOT exceed {CAP}!"

    # Extract dual variables from res.ineqlin.marginals and res.eqlin.marginals!
    # In scipy linprog (min c^T x s.t. A_ub x <= b_ub, A_eq x = b_eq, l <= x <= u):
    #   ineqlin.marginals <= 0, let mu = -ineqlin.marginals >= 0.
    #   Then for each block bi: sum_{q,s} mu_{bi,q,s} <= 1 (actually == 1 if E_bi > 0).
    #   The effective slope on A_{a,b} is:
    #     lambda_{a,b} = sum_{q,s} mu_{bi,q,s} * step * (2q + 1) * s !
    #   And the forbidden equality duals nu_{a,b} = -eqlin.marginals give the layer weights:
    #     w_L[i] = sum_{a,b allowed} lambda_{a,b} * (SCALE/DENOM) * K_a(k_i) K_b(l_i)
    #              + sum_{a,b forbidden} nu_{a,b} * K_a(k_i) K_b(l_i)
    #   So that sum_i w_L[i] * L_i = sum_{a,b allowed} lambda_{a,b} * A_{a,b} IDENTICALLY!
    #   WAIT A SECOND!!
    #   That means ALL WE NEED TO RATIONALIZE ARE THE 60 LAYER WEIGHTS w_L[i]!!
    #   HOLD ON!! READ THAT AGAIN!!
    #   For ANY choice of 60 PURE INTEGER layer weights W_{k,l} (approximating D_scale * w_L[i]):
    #     Compute the EXACT bi-graded Krawtchouk transform of W_{k,l} on the 19 ALLOWED blocks!
    #     Wait:
    #       L_{k,l} = (1 / SCALE) * sum_{a,b allowed} A_{a,b} * (N_{k,l} / N_{a,b}) * K_a(k) * K_b(l)!!
    #     CHECK THAT INVERSION FORMULA!!
    #       sum_{k,l} W_{k,l} L_{k,l}
    #         = (1 / SCALE) * sum_{a,b allowed} A_{a,b} * [ (1 / N_{a,b}) * sum_{k,l} W_{k,l} N_{k,l} K_a(k) K_b(l) ]!!
    #     WAIT A SECOND!! IS THAT TRUE FOR **EVERY** VECTOR OF 60 INTEGERS W_{k,l} — NO LINEAR SYSTEM TO SOLVE AT ALL?!?!
    #     YES!! BECAUSE FORBIDDEN A_{a,b} ARE ALREADY ZERO!!
    #     Let's double check the constant factor!
    #       Recall H_{k,l} = E_{k,l}[h] = (1/SCALE) * sum_{a,b} A_{a,b} * (K_a(k)/C(nh,a)) * (K_b(l)/C(nl,b)).
    #       And L_{k,l} = N_{k,l} * H_{k,l}.
    #       Therefore:
    #         sum_{k,l} W_{k,l} L_{k,l} = sum_{a,b allowed} [ (1 / (SCALE * N_{a,b})) * sum_{k,l} W_{k,l} N_{k,l} K_a(k) K_b(l) ] * A_{a,b}!!
    #     OH!! MY!! GOD!!
    #     THAT MEANS WE CAN JUST ROUND w_L[i] TO SMALL INTEGERS (e.g. multiply by D_W = 100 or 200 and round!!),
    #     COMPUTE THE EXACT RATIONAL lambda_{a,b} FOR EACH OF THE 19 ALLOWED BLOCKS DIRECTLY FROM W_{k,l},
    #     APPLY THE EXACT 1-LINE INTEGER QUADRATIC BOUND FOR EACH BLOCK,
    #     AND CHECK IF THE EXACT INTEGER LOWER BOUND ON 1024 * D_scale EXCEEDS 1024 * D_scale!!
    #     ZERO LINEAR SOLVER NEEDED FOR RATIONALIZATION, TINY INTEGERS, INSTANT 100% EXACT VERIFICATION!!

    mu = -res.ineqlin.marginals
    nu = -res.eqlin.marginals
    w_L = np.zeros(NLAY)
    for idx_u, (bi, a, b, q, s) in enumerate(ub_meta):
        if mu[idx_u] > 0:
            step = STEPS[(a, b)]
            for i, (k, l) in enumerate(LAYERS):
                w_L[i] += mu[idx_u] * step * (2 * q + 1) * s * (SCALE / DENOM) * kraw(NH, a, k) * kraw(NL, b, l)
    for idx_e, (a, b) in enumerate(FORBIDDEN):
        if abs(nu[idx_e]) > 0:
            for i, (k, l) in enumerate(LAYERS):
                w_L[i] += nu[idx_e] * kraw(NH, a, k) * kraw(NL, b, l)

    # Check exact float evaluation of w_L!
    # Try progressively larger integer scales M_W (e.g. 8, 16, 32, 64, 128, 256, 512, 1024) to get TINY pure integers!
    best_cert = None
    for M_W in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        W_int = [int(round(M_W * float(w))) for w in w_L]
        # Compute exact lower bound of sum_{k,l} W_int * L_{k,l} over bnds_L!
        # Since L_{k,l} in [lo_L, hi_L]:
        #   min(W * L) = W * lo_L if W >= 0 else W * hi_L!
        lhs_lb = 0
        for i, wi in enumerate(W_int):
            lo_i, hi_i = int(round(bnds_L[i][0])), int(round(bnds_L[i][1]))
            lhs_lb += wi * lo_i if wi >= 0 else wi * hi_i
        # Now compute exact lambda_{a,b} = (1 / (M_W * SCALE * N_ab)) * sum_{k,l} W_int[k,l] * N_{k,l} * K_a(k) * K_b(l)
        # Wait: sum W_int * L = sum_{a,b} [ (1 / (SCALE * N_ab)) * S_ab ] * A_{a,b}
        # Divide by M_W: (1/M_W) * sum W_int * L = sum_{a,b} lam_{a,b} * A_{a,b},
        # where lam_{a,b} = Fraction(S_ab, M_W * SCALE * N_ab).
        # For each (a,b), with step d = STEPS[(a,b)]:
        #   r = abs(lam) / d, k = floor((r + 1)/2) -> check 2k - 1 <= r <= 2k + 1!
        #   cost_ab = N_ab * d^2 * (k * r - k^2) = N_ab * d * (k * abs(lam) - d * k^2)!
        #   Exact Parseval LB = Fraction(lhs_lb, M_W) - sum_{a,b} cost_ab!!
        tot_cost = Fraction(0)
        block_info = []
        for a, b in ALLOWED:
            d = STEPS[(a, b)]
            N_ab = math.comb(NH, a) * math.comb(NL, b)
            S_ab = sum(W_int[i] * N_VEC[i] * kraw(NH, a, k) * kraw(NL, b, l) for i, (k, l) in enumerate(LAYERS))
            lam = Fraction(S_ab, M_W * SCALE * N_ab)
            r = abs(lam) / d
            # k = floor((r + 1)/2)
            k_int = int((r + 1) // 2)
            assert Fraction(2 * k_int - 1) <= r <= Fraction(2 * k_int + 1)
            cost_ab = N_ab * d * (k_int * abs(lam) - d * k_int * k_int)
            assert cost_ab >= 0
            tot_cost += cost_ab
            block_info.append((a, b, d, N_ab, S_ab, str(lam), k_int, str(cost_ab)))
        exact_E_lb = Fraction(lhs_lb, M_W) - tot_cost
        if exact_E_lb > CAP:
            nnz = sum(1 for w in W_int if w != 0)
            print(
                f"    *** EXACT INTEGER DUAL FOUND at M_W={M_W}: "
                f"E >= {exact_E_lb} ({float(exact_E_lb):.4f}) > {CAP} (nnz={nnz}, max|W|={max(abs(w) for w in W_int)})! ***"
            )
            best_cert = {
                "name": name,
                "layer_bounds_S": {f"{k},{l}": [lo, hi] for (k, l), (lo, hi) in layer_bounds_S.items()},
                "M_W": M_W,
                "nnz": nnz,
                "lhs_lb_scaled": lhs_lb,
                "exact_E_lb_str": str(exact_E_lb),
                "exact_E_lb_float": float(exact_E_lb),
                "W_int": {f"{k},{l}": W_int[i] for i, (k, l) in enumerate(LAYERS) if W_int[i] != 0},
                "blocks": block_info,
            }
            break
    assert best_cert is not None, f"{name}: failed to rationalize!"
    return best_cert


def main() -> None:
    print("=== EXTRACTING 4-DUAL PURE-INTEGER M4 PROOF OF D = 12, w = (3^5, 2^9) ===")
    d1 = extract_plain_upper_bound_dual((3, 0))
    d2 = extract_granular_parseval_dual("Dual2_S02_le_35", {(0, 2): (0, 35)})
    d3 = extract_granular_parseval_dual("Dual3_S19_le_2", {(1, 9): (0, 2)})
    d4 = extract_granular_parseval_dual("Dual4_final_kill", {(3, 0): (0, 9), (0, 2): (36, 36), (1, 9): (3, 5)})
    out = {"dual1_S30_le_9": d1, "dual2_S02_le_35": d2, "dual3_S19_le_2": d3, "dual4_final_kill": d4}
    out_path = WORK / "d12_3x5_2x9_exact_4duals.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nALL 4 EXACT PURE-INTEGER DUALS VERIFIED! Saved -> {out_path}")


if __name__ == "__main__":
    main()
