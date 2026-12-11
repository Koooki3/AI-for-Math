#!/usr/bin/env python3
"""Tier-10 P0 Mathematical Investigation:
1. Independently verify the M_4 = -14 slice catalog (28 with F(0)=0, 7 with F(0)=1),
   the quadratic M_3(y) identity, P2 (>=3 U slices), P3 (all 5 U slices; evenized -> P3/U/V).
2. Deep anatomy of U = (1, 8, 16, 9, 1, 10, 14, 5, 0) (M = (1, 0, -12, 25, -14)):
   - Full 256-var LP vs S4 x S4 symmetrized LP vs MILP
   - Subcube restrictions around the unique weight-4 1-point {0,1,2,3}
   - Exact Walsh-Fourier spectrum (A_j, min_energy=56, R=8) & 2-adic / discrete-diff obstructions
   - Export pure-integer OPB for VeriPB 3.0.2 certification
3. Deep anatomy of P1 = (0, 8, 28, 33, 13, 2, 6, 5, 1) (M = (0, 8, -28, 33, -12), R = 2):
   - Check LP relaxation, symmetry/Walsh-slack R=2 structure, and search for a short elementary proof
     suitable for direct Lean 4 M4 formalization!
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

PROJ_ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = PROJ_ROOT / "work" / "tier10-d8"
OUT_DIR.mkdir(parents=True, exist_ok=True)

C8 = [math.comb(8, k) for k in range(9)]
N8 = [math.comb(8, j) for j in range(5)]


def kraw(n: int, b: int, ell: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(ell, r) * math.comb(n - ell, b - r)
        for r in range(b + 1)
        if 0 <= r <= ell and 0 <= b - r <= n - ell
    )


def L_int(A: int, N: int) -> int:
    q, r = divmod(abs(A), N)
    return (N - r) * q * q + r * (q + 1) * (q + 1)


A_CONST = [8 if j == 0 else 0 for j in range(5)]
A_MAT = [
    [sum(-2 * math.comb(8 - a, k - a) * kraw(8, j, k) for k in range(a, 9)) // 32 for a in range(5)]
    for j in range(5)
]


def audit_m4_neg14_catalog() -> dict:
    """Independently enumerate all Parseval-valid 8-var deg<=4 slice profiles with M_4 = -14."""
    m4 = -14
    cat_m0_0 = []
    cat_m0_1 = []
    for m0 in (0, 1):
        for s1 in range(9):
            m1 = s1 - 8 * m0
            for s2 in range(29):
                m2 = s2 - 28 * m0 - 7 * m1
                for s3 in range(57):
                    m3 = s3 - 56 * m0 - 21 * m1 - 6 * m2
                    M = [m0, m1, m2, m3, m4]
                    S = [sum(math.comb(8 - a, k - a) * M[a] for a in range(5) if k >= a) for k in range(9)]
                    if not all(0 <= S[k] <= C8[k] for k in range(9)):
                        continue
                    A = [A_CONST[j] + sum(A_MAT[j][a] * M[a] for a in range(5)) for j in range(5)]
                    lb = sum(L_int(A[j], N8[j]) for j in range(5))
                    if lb <= 64:
                        rec = {"M": M, "S": S, "A": A, "min_energy": lb}
                        if m0 == 0:
                            cat_m0_0.append(rec)
                        else:
                            cat_m0_1.append(rec)
    all_cat = cat_m0_0 + cat_m0_1
    m3_all = [r["M"][3] for r in all_cat]
    m3_0 = [r["M"][3] for r in cat_m0_0]
    m3_1 = [r["M"][3] for r in cat_m0_1]
    u_matches = [r for r in cat_m0_1 if r["M"][3] == 25]
    v_matches = [r for r in all_cat if r["M"][3] == 20]
    assert len(cat_m0_0) == 28 and len(cat_m0_1) == 7
    assert min(m3_0) == 22 and max(m3_0) == 36
    assert min(m3_1) == 20 and max(m3_1) == 25
    assert min(m3_all) == 20 and max(m3_all) == 36
    assert len(u_matches) == 1 and u_matches[0]["S"] == [1, 8, 16, 9, 1, 10, 14, 5, 0]
    assert len(v_matches) == 1 and v_matches[0]["S"] == [1, 6, 9, 4, 11, 30, 27, 8, 0]
    return {
        "count_m0_0": len(cat_m0_0),
        "count_m0_1": len(cat_m0_1),
        "m3_range_m0_0": [min(m3_0), max(m3_0)],
        "m3_range_m0_1": [min(m3_1), max(m3_1)],
        "m3_range_all": [min(m3_all), max(m3_all)],
        "U_profile": u_matches[0],
        "V_profile": v_matches[0],
        "cat_m0_1": cat_m0_1,
    }


def probe_u_anatomy() -> dict:
    """Probe U = (1, 8, 16, 9, 1, 10, 14, 5, 0):
    1. Symmetrized S_4 x S_4 LP (25 variables!)
    2. Full 256-var LP with X_{0,1,2,3}=1 and all other weight-4=0
    3. Full 256-var MILP + timing
    4. Check if LP with Walsh-slack R <= 8 is infeasible!
    5. Check 4-var and 5-var subcube Möbius consequences of X_{0,1,2,3}=1 and S_4=1!
    """
    U = [1, 8, 16, 9, 1, 10, 14, 5, 0]
    N = 256

    # --- (A) S_4 x S_4 symmetrized LP (variables p_{a, b} = E[f(x) | |x_L|=a, |x_R|=b], 0<=a,b<=4) ---
    # L = {0,1,2,3}, R = {4,5,6,7}
    idx25 = {(a, b): 5 * a + b for a in range(5) for b in range(5)}
    eq_A, eq_b = [], []
    # Layer sums sum_{a+b=k} C(4,a)C(4,b) p_{a,b} = U_k
    for k in range(9):
        row = np.zeros(25)
        for a in range(5):
            b = k - a
            if 0 <= b <= 4:
                row[idx25[(a, b)]] = math.comb(4, a) * math.comb(4, b)
        eq_A.append(row)
        eq_b.append(float(U[k]))
    # Degree <= 4: for every (u, v) with u + v >= 5 (0 <= u, v <= 4), Möbius coeff = 0!
    for u in range(5):
        for v in range(5):
            if u + v >= 5:
                row = np.zeros(25)
                for a in range(u + 1):
                    for b in range(v + 1):
                        sign = (-1) ** ((u + v) - (a + b))
                        row[idx25[(a, b)]] = sign * math.comb(u, a) * math.comb(v, b)
                eq_A.append(row)
                eq_b.append(0.0)
    lb25 = np.zeros(25)
    ub25 = np.ones(25)
    # Fixed weight-4 points: (4,0) -> 1, all other a+b=4 -> 0!
    lb25[idx25[(4, 0)]] = 1.0
    ub25[idx25[(4, 0)]] = 1.0
    for a in range(4):
        b = 4 - a
        lb25[idx25[(a, b)]] = 0.0
        ub25[idx25[(a, b)]] = 0.0
    # Also (0,0)=1, (1,0)=(0,1)=1, (4,4)=0
    for ab, val in [((0, 0), 1.0), ((1, 0), 1.0), ((0, 1), 1.0), ((4, 4), 0.0)]:
        lb25[idx25[ab]] = val
        ub25[idx25[ab]] = val

    res_sym = linprog(
        c=np.zeros(25),
        A_eq=np.array(eq_A),
        b_eq=np.array(eq_b),
        bounds=list(zip(lb25, ub25)),
        method="highs",
    )
    print(f"[U S4xS4 symmetrized LP] status={res_sym.status} success={res_sym.success} msg={res_sym.message}")
    if res_sym.success:
        p = res_sym.x.reshape(5, 5)
        print("  Symmetrized LP solution p[a, b] (sum over orbits):")
        for a in range(5):
            vals = [round(p[a, b] * math.comb(4, a) * math.comb(4, b), 4) for b in range(5)]
            print(f"    a={a}: {vals}")

    # --- (B) Check EXACT algebraic consequences of the 10 degree>=5 equations in S4 x S4! ---
    # Compute min and max of EACH orbit sum S_{a,b} = C(4,a)C(4,b) p_{a,b} in the 25-var LP!
    orbit_ranges = {}
    if res_sym.success:
        for a in range(5):
            for b in range(5):
                w = math.comb(4, a) * math.comb(4, b)
                c_vec = np.zeros(25)
                c_vec[idx25[(a, b)]] = w
                rmin = linprog(c_vec, A_eq=np.array(eq_A), b_eq=np.array(eq_b), bounds=list(zip(lb25, ub25)), method="highs")
                rmax = linprog(-c_vec, A_eq=np.array(eq_A), b_eq=np.array(eq_b), bounds=list(zip(lb25, ub25)), method="highs")
                orbit_ranges[f"{a},{b}"] = [round(float(rmin.fun), 4), round(float(-rmax.fun), 4), w]
        print("  Exact S4xS4 orbit sum ranges [min, max, capacity]:")
        for k, v in orbit_ranges.items():
            if v[0] > 0 or v[1] < v[2]:
                print(f"    S_{{{k}}}: [{v[0]}, {v[1]}] / {v[2]}")

    # --- (C) S4xS4 integer MILP on the 25 orbit sums S_{a,b} in Z! ---
    # Remember: for ANY Boolean function f, S_{a,b} = sum_{|x_L|=a, |x_R|=b} f(x) IS AN INTEGER in [0, C(4,a)C(4,b)]!
    # Wait: does the S4xS4 orbit-sum INTEGER system ALREADY fail?! Let's check!!
    A_int = np.array(eq_A)
    for a in range(5):
        for b in range(5):
            w = math.comb(4, a) * math.comb(4, b)
            A_int[:, idx25[(a, b)]] /= w
    lb_int = np.array([lb25[idx25[(a, b)]] * math.comb(4, a) * math.comb(4, b) for a in range(5) for b in range(5)])
    ub_int = np.array([ub25[idx25[(a, b)]] * math.comb(4, a) * math.comb(4, b) for a in range(5) for b in range(5)])
    res_sym_int = milp(
        c=np.zeros(25),
        integrality=np.ones(25),
        bounds=Bounds(lb_int, ub_int),
        constraints=LinearConstraint(A_int, np.array(eq_b), np.array(eq_b)),
    )
    print(f"[U S4xS4 25-var INTEGER orbit sums MILP] status={res_sym_int.status} success={res_sym_int.success} msg={res_sym_int.message}")
    if res_sym_int.success:
        S_ab = np.rint(res_sym_int.x).astype(int).reshape(5, 5)
        print("  Integer S4xS4 orbit sums S_{a,b}:")
        for a in range(5):
            print(f"    a={a}: {S_ab[a].tolist()}")

    # --- (D) Check 25-var S4xS4 + bi-graded Walsh-Fourier Parseval energy! ---
    # For U, A = [A0, A1, A2, A3, A4] has min_energy = 56 (slack = 8).
    # In S4 x S4, EVERY Walsh block (u, v) has sum_{T in (u,v)} z_T = A_{u,v} determined PURELY by S_{a,b}!
    # Let's enumerate ALL integer solutions S_{a,b} to the 25-var system and check their bi-graded Parseval energy!!
    # First find how many integer solutions S_{a,b} exist!
    # Let's check with a tiny MILP minimizing/maximizing or branching on the few free S_{a,b}!
    # Actually let's also run the full 256-var LP and MILP right here to confirm timing & status!
    t0 = time.time()
    eq256_A, eq256_b = [], []
    for k in range(9):
        row = np.zeros(N)
        for x in range(N):
            if x.bit_count() == k:
                row[x] = 1.0
        eq256_A.append(row)
        eq256_b.append(float(U[k]))
    for mask in range(N):
        if mask.bit_count() >= 5:
            row = np.zeros(N)
            # Möbius sum over submasks of mask
            sub = mask
            bc_m = mask.bit_count()
            while True:
                row[sub] = 1.0 if (bc_m - sub.bit_count()) % 2 == 0 else -1.0
                if sub == 0:
                    break
                sub = (sub - 1) & mask
            eq256_A.append(row)
            eq256_b.append(0.0)
    lb256 = np.zeros(N)
    ub256 = np.ones(N)
    lb256[0] = ub256[0] = 1.0
    for i in range(8):
        lb256[1 << i] = ub256[1 << i] = 1.0
    lb256[255] = ub256[255] = 0.0
    for x in range(N):
        if x.bit_count() == 4:
            v = 1.0 if x == 0b00001111 else 0.0
            lb256[x] = ub256[x] = v

    res256_lp = linprog(
        c=np.zeros(N),
        A_eq=np.array(eq256_A),
        b_eq=np.array(eq256_b),
        bounds=list(zip(lb256, ub256)),
        method="highs",
    )
    print(f"[U 256-var LP] status={res256_lp.status} success={res256_lp.success}")

    res256_milp = milp(
        c=np.zeros(N),
        integrality=np.ones(N),
        bounds=Bounds(lb256, ub256),
        constraints=LinearConstraint(np.array(eq256_A), np.array(eq256_b), np.array(eq256_b)),
    )
    print(f"[U 256-var MILP] status={res256_milp.status} success={res256_milp.success} elapsed={time.time()-t0:.2f}s msg={res256_milp.message}")

    # --- (E) WAIT A SECOND! Check EVERY 5-variable subcube containing {0,1,2,3}, or ANY 5-set T! ---
    # For T = {0,1,2,3,j} (j in {4,5,6,7}):
    #   sum_{A subseteq T} (-1)^{5-|A|} X_A = 0
    # Expand: X_T - (X_{0,1,2,3} + sum_{i<4} X_{T \ {i}}) + sum_{|A|=3, A subseteq T} X_A
    #         - sum_{|A|=2, A subseteq T} X_A + sum_{|A|=1, A subseteq T} X_A - X_empty = 0!
    # We KNOW X_{0,1,2,3} = 1, X_{T\{i}} = 0 for all i in {0,1,2,3}, X_1 = 5, X_0 = 1!
    # Also test: what is the MINIMUM integer Parseval energy over all S4 x S4 integer orbit-sum solutions?!
    # Let's enumerate ALL integer S_{a,b} solutions first via exact recursion/branching or check LP min R!
    return {
        "sym_lp_feasible": bool(res_sym.success),
        "sym_int_milp_feasible": bool(res_sym_int.success),
        "orbit_ranges": orbit_ranges,
        "full_256_lp_feasible": bool(res256_lp.success),
        "full_256_milp_feasible": bool(res256_milp.success),
    }


def probe_u_walsh_and_bigraded_parseval() -> dict:
    """Test whether S4 x S4 bi-graded integer Parseval energy ALONE refutes U!!"""
    U = [1, 8, 16, 9, 1, 10, 14, 5, 0]
    # Note: S4 x S4 has 25 orbit sums S_{a,b}, with 14 fixed/constrained!
    # Actually let's check how many integer solutions S_{a,b} exist to the 25-var linear system!
    # Known fixed S_{a,b}:
    #   (0,0)=1, (1,0)=4, (0,1)=4, (4,0)=1, (3,1)=(2,2)=(1,3)=(0,4)=0, (4,4)=0
    #   And layer sums k=2,3,5,6,7 + 10 Möbius equations (u+v >= 5)!
    # Let's solve the linear system symbolically in rational arithmetic to see the EXACT dimension of the affine space!
    from fractions import Fraction

    idx25 = {(a, b): 5 * a + b for a in range(5) for b in range(5)}
    rows = []
    # Fixed values
    fixed = {
        (0, 0): 1, (1, 0): 4, (0, 1): 4,
        (4, 0): 1, (3, 1): 0, (2, 2): 0, (1, 3): 0, (0, 4): 0,
        (4, 4): 0,
    }
    for (a, b), val in fixed.items():
        r = [Fraction(0)] * 26
        r[idx25[(a, b)]] = Fraction(1)
        r[25] = Fraction(val)
        rows.append(r)
    for k in (2, 3, 5, 6, 7):
        r = [Fraction(0)] * 26
        for a in range(5):
            b = k - a
            if 0 <= b <= 4:
                r[idx25[(a, b)]] = Fraction(1)
        r[25] = Fraction(U[k])
        rows.append(r)
    for u in range(5):
        for v in range(5):
            if u + v >= 5:
                r = [Fraction(0)] * 26
                for a in range(u + 1):
                    for b in range(v + 1):
                        sign = (-1) ** ((u + v) - (a + b))
                        w = math.comb(4, a) * math.comb(4, b)
                        r[idx25[(a, b)]] = Fraction(sign * math.comb(u, a) * math.comb(v, b), w)
                r[25] = Fraction(0)
                rows.append(r)

    # Row-reduce over Q
    mat = [r[:] for r in rows]
    pivots = []
    row_i = 0
    for col in range(25):
        piv = None
        for r in range(row_i, len(mat)):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[row_i], mat[piv] = mat[piv], mat[row_i]
        lv = mat[row_i][col]
        mat[row_i] = [x / lv for x in mat[row_i]]
        for r in range(len(mat)):
            if r != row_i and mat[r][col] != 0:
                f = mat[r][col]
                mat[r] = [mat[r][c] - f * mat[row_i][c] for c in range(26)]
        pivots.append(col)
        row_i += 1
    free_cols = [c for c in range(25) if c not in pivots]
    inv25 = {v: k for k, v in idx25.items()}
    print(f"[U S4xS4 exact RREF] rank={len(pivots)}/25, free_vars={[inv25[c] for c in free_cols]}")
    for r in range(row_i):
        pc = pivots[r]
        if any(mat[r][fc] != 0 for fc in free_cols):
            terms = [f"{mat[r][25]}"]
            for fc in free_cols:
                if mat[r][fc] != 0:
                    terms.append(f"+ ({-mat[r][fc]})*S{inv25[fc]}")
            print(f"  S{inv25[pc]} = " + " ".join(terms))
        elif inv25[pc] not in fixed:
            print(f"  LOCKED S{inv25[pc]} = {mat[r][25]}")

    # Enumerate ALL integer values of free_cols and check box bounds + bi-graded Parseval energy!
    # Use LP bounds for fast exact enumeration of free vars
    free_ranges = [range(math.comb(4, inv25[c][0]) * math.comb(4, inv25[c][1]) + 1) for c in free_cols]
    # Narrow S(4,3) mod 3 and known small caps: (3,2)<=8, (3,3)<=12, (4,1)<=4, (4,2)<=6, (4,3)<=4
    tight_caps = {(3, 2): 8, (3, 3): 12, (4, 1): 4, (4, 2): 6, (4, 3): 4}
    free_ranges = [range(min(tight_caps.get(inv25[c], 999), math.comb(4, inv25[c][0]) * math.comb(4, inv25[c][1])) + 1) for c in free_cols]

    from itertools import product

    valid_S = []
    for vals in product(*free_ranges):
        S_vec = [Fraction(0)] * 25
        for fc, v in zip(free_cols, vals):
            S_vec[fc] = Fraction(v)
        ok = True
        for r, pc in enumerate(pivots):
            val = mat[r][25] - sum(mat[r][fc] * S_vec[fc] for fc in free_cols)
            if val.denominator != 1:
                ok = False
                break
            a, b = inv25[pc]
            cap = math.comb(4, a) * math.comb(4, b)
            if not (0 <= val.numerator <= cap):
                ok = False
                break
            S_vec[pc] = val
        if ok:
            Si = {inv25[c]: int(S_vec[c]) for c in range(25)}
            # Compute bi-graded Walsh sums A_{u, v} = sum_{|T_L|=u, |T_R|=v} z_T (for u + v <= 4)!
            # Recall: 32 * A_{u,v} = sum_{a, b} (C(4,a)C(4,b) - 2 S_{a,b}) * K_u^{(4)}(a) * K_v^{(4)}(b)
            # Wait: sum_{|T_L|=u} chi_{T_L}(x_L) for |x_L|=a is kraw(4, u, a)!
            A_uv = {}
            min_E = 0
            div_ok = True
            for u in range(5):
                for v in range(5):
                    if u + v <= 4:
                        raw = 0
                        for a in range(5):
                            for b in range(5):
                                cap = math.comb(4, a) * math.comb(4, b)
                                raw += (cap - 2 * Si[(a, b)]) * kraw(4, u, a) * kraw(4, v, b)
                        if raw % 32 != 0:
                            div_ok = False
                        Auv = raw // 32
                        A_uv[(u, v)] = Auv
                        Nuv = math.comb(4, u) * math.comb(4, v)
                        min_E += L_int(Auv, Nuv)
            valid_S.append({"S_ab": {f"{a},{b}": Si[(a, b)] for a, b in sorted(Si)}, "min_E": min_E, "div_ok": div_ok, "A_uv": {f"{u},{v}": val for (u, v), val in A_uv.items()}})

    print(f"[U S4xS4 ALL integer orbit solutions]: total={len(valid_S)}")
    if valid_S:
        min_Es = [x["min_E"] for x in valid_S]
        print(f"  bi-graded Parseval min_E range: [{min(min_Es)}, {max(min_Es)}] (Parseval cap = 64!)")
        surv = [x for x in valid_S if x["min_E"] <= 64 and x["div_ok"]]
        print(f"  SURVIVING bi-graded Parseval (min_E <= 64): {len(surv)} / {len(valid_S)}")
        for x in surv[:10]:
            print("   surv:", x["min_E"], x["S_ab"])
    return {
        "n_free_vars": len(free_cols),
        "free_vars": [list(inv25[c]) for c in free_cols],
        "total_int_orbit_sols": len(valid_S),
        "min_bigraded_parseval": min(x["min_E"] for x in valid_S) if valid_S else None,
        "surviving_bigraded_parseval": sum(1 for x in valid_S if x["min_E"] <= 64 and x["div_ok"]),
        "samples": [x for x in valid_S if x["min_E"] <= 64 and x["div_ok"]][:5],
    }


def probe_p1_anatomy() -> dict:
    """Probe P1 = (0, 8, 28, 33, 13, 2, 6, 5, 1) (M = (0, 8, -28, 33, -12), A = (2, -10, -14, 18, 12), R = 2):
    Look for a SHORT elementary proof (e.g. via the 2 points in layer 5, or 1 point in layer 8,
    or R = 2 spectral classification, or S_5 x S_3 symmetrization from S_7 = 5)!
    """
    P1 = [0, 8, 28, 33, 13, 2, 6, 5, 1]
    # WAIT A SECOND!! Look at layer 7 of P1: S_7 = 5 out of 8!!
    # So WLOG f(1^8 - e_i) = 1 for i in {0,1,2,3,4} (size 5) and 0 for i in {5,6,7} (size 3)!!
    # That has S_5 x S_3 symmetry (6 x 4 = 24 orbits)!!
    # Let's check S_5 x S_3 RREF + bi-graded Parseval energy for P1 RIGHT NOW!!
    from fractions import Fraction
    from itertools import product

    idx24 = {(a, b): 4 * a + b for a in range(6) for b in range(4)}
    inv24 = {v: k for k, v in idx24.items()}
    rows = []
    # Fixed values for P1:
    # (0,0)=0, (1,0)=5, (0,1)=3, (2,0)=10, (1,1)=15, (0,2)=3, (5,3)=1, (4,3)=5, (5,2)=0!
    fixed = {
        (0, 0): 0,
        (1, 0): 5, (0, 1): 3,
        (2, 0): 10, (1, 1): 15, (0, 2): 3,
        (5, 3): 1,
        (4, 3): 5, (5, 2): 0,
    }
    for (a, b), val in fixed.items():
        r = [Fraction(0)] * 25
        r[idx24[(a, b)]] = Fraction(1)
        r[24] = Fraction(val)
        rows.append(r)
    for k in (3, 4, 5, 6):
        r = [Fraction(0)] * 25
        for a in range(6):
            b = k - a
            if 0 <= b <= 3:
                r[idx24[(a, b)]] = Fraction(1)
        r[24] = Fraction(P1[k])
        rows.append(r)
    for u in range(6):
        for v in range(4):
            if u + v >= 5:
                r = [Fraction(0)] * 25
                for a in range(u + 1):
                    for b in range(v + 1):
                        sign = (-1) ** ((u + v) - (a + b))
                        w = math.comb(5, a) * math.comb(3, b)
                        r[idx24[(a, b)]] = Fraction(sign * math.comb(u, a) * math.comb(v, b), w)
                r[24] = Fraction(0)
                rows.append(r)

    mat = [r[:] for r in rows]
    pivots = []
    row_i = 0
    for col in range(24):
        piv = None
        for r in range(row_i, len(mat)):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[row_i], mat[piv] = mat[piv], mat[row_i]
        lv = mat[row_i][col]
        mat[row_i] = [x / lv for x in mat[row_i]]
        for r in range(len(mat)):
            if r != row_i and mat[r][col] != 0:
                f = mat[r][col]
                mat[r] = [mat[r][c] - f * mat[row_i][c] for c in range(25)]
        pivots.append(col)
        row_i += 1
    free_cols = [c for c in range(24) if c not in pivots]
    print(f"[P1 S5xS3 exact RREF] rank={len(pivots)}/24, free_vars={[inv24[c] for c in free_cols]}")
    for r in range(row_i):
        pc = pivots[r]
        if inv24[pc] not in fixed and not any(mat[r][fc] != 0 for fc in free_cols):
            print(f"  LOCKED S{inv24[pc]} = {mat[r][24]}")
    free_ranges = [range(math.comb(5, inv24[c][0]) * math.comb(3, inv24[c][1]) + 1) for c in free_cols]
    valid_S = []
    for vals in product(*free_ranges):
        S_vec = [Fraction(0)] * 24
        for fc, v in zip(free_cols, vals):
            S_vec[fc] = Fraction(v)
        ok = True
        for r, pc in enumerate(pivots):
            val = mat[r][24] - sum(mat[r][fc] * S_vec[fc] for fc in free_cols)
            if val.denominator != 1:
                ok = False
                break
            a, b = inv24[pc]
            cap = math.comb(5, a) * math.comb(3, b)
            if not (0 <= val.numerator <= cap):
                ok = False
                break
            S_vec[pc] = val
        if ok:
            Si = {inv24[c]: int(S_vec[c]) for c in range(24)}
            min_E = 0
            div_ok = True
            for u in range(6):
                for v in range(4):
                    if u + v <= 4:
                        raw = 0
                        for a in range(6):
                            for b in range(4):
                                cap = math.comb(5, a) * math.comb(3, b)
                                raw += (cap - 2 * Si[(a, b)]) * kraw(5, u, a) * kraw(3, v, b)
                        if raw % 32 != 0:
                            div_ok = False
                        Auv = raw // 32
                        Nuv = math.comb(5, u) * math.comb(3, v)
                        min_E += L_int(Auv, Nuv)
            valid_S.append({"S_ab": {f"{a},{b}": Si[(a, b)] for a, b in sorted(Si)}, "min_E": min_E, "div_ok": div_ok})
    print(f"[P1 S5xS3 ALL integer orbit solutions]: total={len(valid_S)}")
    if valid_S:
        min_Es = [x["min_E"] for x in valid_S]
        surv = [x for x in valid_S if x["min_E"] <= 64 and x["div_ok"]]
        print(f"  bi-graded Parseval min_E range: [{min(min_Es)}, {max(min_Es)}] (cap=64), surviving={len(surv)}")
        for x in surv[:5]:
            print("   P1 surv:", x["min_E"], x["S_ab"])
    return {
        "n_free_vars": len(free_cols),
        "free_vars": [list(inv24[c]) for c in free_cols],
        "total_int_orbit_sols": len(valid_S),
        "min_bigraded_parseval": min(x["min_E"] for x in valid_S) if valid_S else None,
        "surviving_bigraded_parseval": sum(1 for x in valid_S if x["min_E"] <= 64 and x["div_ok"]),
        "samples": [x for x in valid_S if x["min_E"] <= 64 and x["div_ok"]][:5],
    }


def main() -> None:
    cat = audit_m4_neg14_catalog()
    print(
        f"M4=-14 catalog: m0=0 -> {cat['count_m0_0']} ({cat['m3_range_m0_0']}), "
        f"m0=1 -> {cat['count_m0_1']} ({cat['m3_range_m0_1']})"
    )
    u_anat = probe_u_anatomy()
    u_bigrad = probe_u_walsh_and_bigraded_parseval()
    p1_bigrad = probe_p1_anatomy()
    out = {
        "m4_neg14_catalog": cat,
        "U_anatomy": u_anat,
        "U_S4xS4_bigraded_parseval": u_bigrad,
        "P1_S5xS3_bigraded_parseval": p1_bigrad,
    }
    out_path = OUT_DIR / "tier10_u_and_p1_anatomy.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
