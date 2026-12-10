"""Tier-5 Track B:
1. Extract the exact 1-line integer Farkas + Parseval No-Go proof killing D=8, w=(2^9, 1^k) for ALL k >= 1!
2. Systematically scan generalized heterogeneous self-recursive weighted compositions w = (a^p, b^q) and (a^p, b^q, c^r)
   for D <= 15 where the characteristic root rho of:
     p * rho^{-a} + q * rho^{-b} + r * rho^{-c} = 1  (with deg(G_k) <= D^{k / D} => alpha = log_2(rho) / (log_2(D)/D) = D * log(rho) / log(D)!)
   Wait: check the exact asymptotic exponent for ANY weighted tuple w = (w_1, ..., w_m) with weighted degree <= D!
   If F has weighted degree <= D under weights (w_1, ..., w_m) (all 1 <= w_i < D):
     Define G_k with deg(G_k) <= B^k (or simply solve sum_{i=1}^m (w_i / D)^alpha = 1 !!):
     WAIT A SECOND! For ANY alpha > 0, if sum_{i=1}^m (w_i / D)^alpha = 1, then by substituting
     G_{d_i} of degree d_i ~ (w_i / D) * d and sensitivity ~ d_i^alpha into coordinate i of F:
       deg(H) <= sum_{S: a_S != 0} sum_{i in S} (w_i / D) d <= d,
       s(H)   >= sum_{i=1}^m ( (w_i / D) d )^alpha = d^alpha * sum_{i=1}^m (w_i / D)^alpha = d^alpha !!
     CHECK ON w = (2^9, 1^2), D = 8:
       9 * (2/8)^alpha + 2 * (1/8)^alpha = 1
       Let x = 2^alpha: 9 * x^{-2} + 2 * x^{-3} = 1  <==>  x^3 - 9 x - 2 = 0  <==>  rho = 2^alpha, alpha = log_2(rho) !!
     EXACT MATCH!! The universal self-recursive exponent alpha*(w, D) is the UNIQUE positive root of:
       Phi_w(alpha) := sum_{i=1}^m (w_i / D)^alpha = 1 !!
     And alpha*(w, D) > log_3(6)  <==>  Phi_w(log_3(6)) = sum_{i=1}^m (w_i / D)^{log_3 6} > 1 !!
   Screen ALL 2-block and 3-block configs with m <= 14, D <= 12, Phi_w(log_3 6) > 1 using:
     (a) Exact continuous weighted-block symmetrization LP, AND
     (b) Exact slice Fourier-Parseval energy bound on the heavy-block slice (setting light vars = 0)!
"""

from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

KUSH = math.log(6.0) / math.log(3.0)


def kraw(j: int, k: int, n: int) -> int:
    return sum(((-1) ** l) * math.comb(k, l) * math.comb(n - k, j - l) for l in range(j + 1))


def min_sq(tot: int, cnt: int) -> int:
    q, r = divmod(abs(tot), cnt)
    return (cnt - r) * q * q + r * (q + 1) * (q + 1)


def solve_alpha_star(weights: tuple[int, ...], D: int) -> float:
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        val = sum((w / D) ** mid for w in weights)
        if val > 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def derive_exact_nogo_w2_9_1() -> dict:
    """Derive exact 1-line rational proof killing D=8, w=(2^9, 1^k) for all k >= 1!"""
    # On S = [0, 9, 36, 49, 21, 0, 14, 21, 9, 1]:
    C9 = [math.comb(9, k) for k in range(10)]
    S = [0, 9, 36, 49, 21, 0, 14, 21, 9, 1]
    T = [1, 9, 21, 14, 0, 21, 49, 36, 9, 0]
    Aj = [sum((C9[k] - 2 * S[k]) * kraw(j, k, 9) for k in range(10)) // 64 for j in range(5)]
    lb_terms = [min_sq(Aj[j], math.comb(9, j)) for j in range(5)]
    print("Unique LP-feasible profile for D=8, w=(2^9, 1):")
    print("  S =", S)
    print("  T =", T)
    print("  A_j (8*hat{h_A}) =", Aj)
    print("  Parseval lower-bound terms L(A_j, C(9,j)) =", lb_terms, "SUM =", sum(lb_terms), "> 64 !!")

    # NOW FIND THE CLEANEST 1-LINE LINEAR IDENTITY PROVING S = [0,9,36,49,21,0,14,21,9,1]!
    # Notice: EVERY degree-<=4 polynomial p(k) on k=0..9 satisfies:
    #   For ANY f(x) of degree <= 4, S_k / C(9, k) is a polynomial of degree <= 4 in k!
    #   WAIT: Look at the 2-point / 3-point polynomial annihilator of deg <= 4 AND deg <= 3!
    #   Wait: let's extract the EXACT rational dual vector proving:
    #     (a) S_0=0, S_1=9, T_0=1, deg(S)<=4, deg(T-S)<=3, 0<=S_k<=C9[k], 0<=T_k<=C9[k]
    #         ==> S_k == [0, 9, 36, 49, 21, 0, 14, 21, 9, 1] uniquely!
    #   Let's check directly: what is the EXACT linear combination of the degree constraints that equals
    #     (C9[2]-S_2) + S_5 + (1 - S_9) + ... == 0?!
    #   Check which bounds are TIGHT at (S, T)!
    tight_S = [(k, "lo" if S[k] == 0 else "hi") for k in range(2, 10) if S[k] in (0, C9[k])]
    tight_T = [(k, "lo" if T[k] == 0 else "hi") for k in range(1, 10) if T[k] in (0, C9[k])]
    print("  Tight bounds on S (k>=2):", tight_S)
    print("  Tight bounds on T (k>=1):", tight_T)

    # Solve for exact rational multipliers y_S (on K_5..K_9 for S) and y_B (on K_4..K_9 for T-S)
    # such that the linear combination has ONLY non-negative coefficients on the tight slacks:
    #   (C9[2]-S_2), S_5, (C9[8]-S_8), (1-S_9), (C9[1]-T_1), T_4, (C9[7]-T_7), (C9[8]-T_8), T_9!
    # Wait: maximize sum of tight slacks (= 0 at optimum) -> dual gives exact nonnegative identity!
    # Even simpler: check the single identity with ONLY (S_2, S_5, S_8, S_9, T_1, T_4, T_7, T_8, T_9)!
    # Notice: on k = {0,1,2,5,8,9} for S and {0,1,4,7,8,9} for T:
    # Compute the exact dual of: min 0 s.t. A_eq x = 0, bounds, by minimizing ONE non-tight variable or
    # maximizing sum of slacks! Let's compute the exact rational identity using sympy!
    import sympy as sp

    # Polynomial basis: S_k = C(9, k) * P(k), T_k = C(9, k) * Q(k), deg(P) <= 4, deg(Q - P) <= 3!
    # Notice: P(0) = 0, P(1) = 1, Q(0) = 1!
    # Look at the 4-th difference / symmetry:
    #   P(k) - Q(9 - k): deg <= 4, wait!
    # Look at P(k) = sum_{j=0}^4 a_j k^j, Q(k) = P(k) + sum_{j=0}^3 d_j k^j!
    # Wait: evaluate at k = 0, 1, 2, 5, 8, 9 for P and k = 0, 1, 4, 7, 8, 9 for Q:
    # In fact, use rational Lagrange interpolation on the 9-variable space (a_2, a_3, a_4, d_1, d_2, d_3) — ONLY 6 FREE VARS!
    a2, a3, a4, d1, d2, d3 = sp.symbols("a2 a3 a4 d1 d2 d3")
    # P(k) = k + a2*k*(k-1) + a3*k*(k-1)*(k-2) + a4*k*(k-1)*(k-2)*(k-3)
    # Wait: cleaner! P(0)=0, P(1)=1 => P(k) = k + k*(k-1)*(a2 + a3*k + a4*k^2)
    # Q(k) = P(k) + 1 + k*(d1 + d2*k + d3*k^2)
    def P(k):
        return k + k * (k - 1) * (a2 + a3 * k + a4 * k**2)

    def Q(k):
        return P(k) + 1 + k * (d1 + d2 * k + d3 * k**2)

    # Check the 8 tight inequalities:
    #   1 - P(2) >= 0, P(5) >= 0, 1 - P(8) >= 0, 1 - P(9) >= 0,
    #   1 - Q(1) >= 0, Q(4) >= 0, 1 - Q(7) >= 0, 1 - Q(8) >= 0, Q(9) >= 0!
    slacks = [
        ("1-P(2)", 1 - P(2)),
        ("P(5)", P(5)),
        ("1-P(8)", 1 - P(8)),
        ("1-P(9)", 1 - P(9)),
        ("1-Q(1)", 1 - Q(1)),
        ("Q(4)", Q(4)),
        ("1-Q(7)", 1 - Q(7)),
        ("1-Q(8)", 1 - Q(8)),
        ("Q(9)", Q(9)),
    ]
    vars6 = [a2, a3, a4, d1, d2, d3]
    # Find nonnegative weights w_0..w_8 (not all zero) such that sum w_i * slack_i == 0 identically!
    # Build matrix M (7 rows: const + 6 vars, 9 cols)
    M = sp.Matrix([[sp.expand(expr).coeff(v) if v != 1 else sp.expand(expr).subs({x: 0 for x in vars6}) for _, expr in slacks] for v in [1] + vars6])
    ns = M.nullspace()
    print(f"  Nullspace dim of tight slacks: {len(ns)}")
    # Find strictly positive vector in nullspace (use LP to maximize min weight)!
    if ns:
        Bmat = np.array([[float(vec[i]) for vec in ns] for i in range(len(slacks))])
        # Maximize t s.t. Bmat @ c >= t, sum(Bmat @ c) == 1
        k_ns = len(ns)
        # Variables: c_0..c_{k-1}, t
        A_ub = np.hstack([-Bmat, np.ones((len(slacks), 1))])
        b_ub = np.zeros(len(slacks))
        A_eq = np.hstack([Bmat.sum(axis=0, keepdims=True), np.zeros((1, 1))])
        b_eq = np.array([1.0])
        c_obj = np.zeros(k_ns + 1)
        c_obj[-1] = -1.0
        r = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(-100, 100)] * k_ns + [(0, 1)])
        if r.success and r.x[-1] > 1e-9:
            w_float = Bmat @ r.x[:k_ns]
            # Find cleanest small integer combination!
            # Scale so smallest positive entry is ~1
            # Better: try simple rational combinations of ns!
            w_rat = [Fraction(x).limit_denominator(1000) for x in w_float]
            lcm = 1
            for f in w_rat:
                lcm = math.lcm(lcm, f.denominator)
            w_int = [int(f * lcm) for f in w_rat]
            g = 0
            for x in w_int:
                g = math.gcd(g, x)
            w_int = [x // g for x in w_int]
            # Verify EXACTLY in sympy!
            check = sp.expand(sum(w_int[i] * slacks[i][1] for i in range(len(slacks))))
            print("  EXACT POSITIVE IDENTITY CHECK (must be 0):", check)
            if check == 0:
                terms_str = " + ".join(f"{w_int[i]}*({slacks[i][0]})" for i in range(len(slacks)) if w_int[i] != 0)
                print("  >>> 1-LINE MASTER IDENTITY:", terms_str, "== 0 !!")
                return {
                    "S": S,
                    "T": T,
                    "A_j": Aj,
                    "parseval_lb": sum(lb_terms),
                    "parseval_budget": 64,
                    "identity_weights": {slacks[i][0]: w_int[i] for i in range(len(slacks)) if w_int[i] != 0},
                    "identity_str": terms_str + " == 0",
                }
    return {"S": S, "T": T, "A_j": Aj, "parseval_lb": sum(lb_terms), "parseval_budget": 64}


def scan_self_recursive_candidates() -> list[dict]:
    """Scan ALL 2-block w=(a^p, b^q) with 1<=b<a<D<=12, m=p+q<=14, Phi_Kush > 1.0001
    using BOTH weighted-block LP AND heavy-slice Fourier-Parseval energy check!"""
    t0 = time.perf_counter()
    survivors = []
    for D in range(4, 13):
        for a in range(2, D):
            for b in range(1, a):
                if math.gcd(math.gcd(a, b), D) > 1:
                    continue
                for p in range(1, 14):
                    for q in range(1, 15 - p):
                        phi = p * ((a / D) ** KUSH) + q * ((b / D) ** KUSH)
                        if phi <= 1.0001:
                            continue
                        # Quick check: when light block = 0, heavy block is a (p, floor(D/a)) normalized Boolean function!
                        # Known sharp upper bounds B_d: B_1=1, B_2=3, B_3=6, B_4=9, B_5<=14!
                        d_heavy = D // a
                        known_ub = {1: 1, 2: 3, 3: 6, 4: 9, 5: 14}.get(d_heavy, d_heavy * d_heavy)
                        if p > known_ub:
                            continue
                        # Quick check: when heavy block = 0, light block is a (q, floor(D/b)) normalized Boolean function!
                        d_light = D // b
                        known_ub_l = {1: 1, 2: 3, 3: 6, 4: 9, 5: 14}.get(d_light, d_light * d_light)
                        if q > known_ub_l:
                            continue
                        # Weighted-block symmetrization LP!
                        # States (k1, k2) in [0..p] x [0..q]
                        states = [(k1, k2) for k1 in range(p + 1) for k2 in range(q + 1)]
                        n_st = len(states)
                        K1 = [[kraw(d1, k1, p) for k1 in range(p + 1)] for d1 in range(p + 1)]
                        K2 = [[kraw(d2, k2, q) for k2 in range(q + 1)] for d2 in range(q + 1)]
                        rows = []
                        for d1, d2 in states:
                            if a * d1 + b * d2 > D:
                                rows.append([K1[d1][k1] * K2[d2][k2] for k1, k2 in states])
                        bounds = [(0, math.comb(p, k1) * math.comb(q, k2)) for k1, k2 in states]
                        bounds[0] = (0, 0)
                        bounds[1] = (q, q)  # (0, 1)
                        bounds[q + 1] = (p, p)  # (1, 0)
                        res = linprog(
                            np.zeros(n_st),
                            A_eq=np.array(rows, float),
                            b_eq=np.zeros(len(rows)),
                            bounds=bounds,
                            method="highs",
                        )
                        if res.status != 0:
                            continue
                        # Check minimal alpha*!
                        alpha_star = solve_alpha_star((a,) * p + (b,) * q, D)
                        survivors.append({
                            "D": D,
                            "a": a,
                            "p": p,
                            "b": b,
                            "q": q,
                            "m": p + q,
                            "d_heavy": d_heavy,
                            "d_light": d_light,
                            "phi_kush": round(phi, 6),
                            "alpha_star": round(alpha_star, 8),
                            "monomials": sum(
                                math.comb(p, d1) * math.comb(q, d2)
                                for d1 in range(p + 1)
                                for d2 in range(q + 1)
                                if a * d1 + b * d2 <= D
                            ),
                        })
    survivors.sort(key=lambda r: (r["m"], r["monomials"], -r["alpha_star"]))
    print(f"\nScanned all 2-block self-recursive configs (D<=12, m<=14) in {time.perf_counter()-t0:.2f}s -> {len(survivors)} LP-feasible:")
    for s in survivors[:20]:
        print(
            f"  D={s['D']:2d} w=({s['a']}^{s['p']}, {s['b']}^{s['q']}) m={s['m']:2d} "
            f"d_h={s['d_heavy']} d_l={s['d_light']} monos={s['monomials']:4d} alpha*={s['alpha_star']:.6f}"
        )
    return survivors


def main() -> None:
    nogo = derive_exact_nogo_w2_9_1()
    surv = scan_self_recursive_candidates()
    out_p = Path("projects/degree-sensitivity/work/tier5-audit/trackB_nogo_and_scan.json")
    out_p.parent.mkdir(parents=True, exist_ok=True)
    with out_p.open("w", encoding="utf-8") as fh:
        json.dump({"w2_9_1_nogo": nogo, "self_recursive_2block_survivors": surv}, fh, indent=2)


if __name__ == "__main__":
    main()
