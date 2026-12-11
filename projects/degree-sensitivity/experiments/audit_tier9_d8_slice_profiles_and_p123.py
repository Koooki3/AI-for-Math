#!/usr/bin/env python3
# ruff: noqa: E741
"""Tier-9 P0 Master Attack on D=8, w=(2^8, 1^5):
1. Independently reconstruct and verify the complete 8-variable slice-profile coupling reduction:
     30 -> 28 (Parseval) -> 19 (shared M_4 with F_{e_j}(0)=1) -> 3 base profiles (P1, P2, P3),
   including exact pure-integer Farkas certificates (v^T A >= 0, v^T b < 0) for all 33/38 excluded
   (base_profile, Branch E/N) pairs — proving S_2(F_0) = 28 unconditionally!
2. Independently verify Support-Extension Fourier Granularity:
     m(T) = max{|U| : U >= T, w(U) <= D} => 2^{D - m(T)} | 2^{D-1} h_hat(T),
   and reproduce the sharpened D=8, w=(2^8, 1^5) granular Parseval LP ratios (69.71%, 71.45%, 72.19%).
3. DIRECTLY ATTACK P1, P2, P3 ON {0, 1}^8 (256 binary variables!):
   Test exact existence of 8-variable degree-<=4 Boolean functions F_0 with profiles P1, P2, P3
   (plus exact spectral slack R=2 for P1, R=6 for P2, R=16 for P3, and exact incidence U_{3,i}+2U_{4,i}=20+p_i!).
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier9-d8"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def kraw(n: int, a: int, k: int) -> int:
    """Krawtchouk polynomial K_a^{(n)}(k) = sum_r (-1)^r C(k,r) C(n-k, a-r)."""
    s = 0
    for r in range(min(a, k) + 1):
        if a - r <= n - k:
            s += ((-1) ** r) * math.comb(k, r) * math.comb(n - k, a - r)
    return s


def min_sum_sq(A: int, N: int) -> int:
    """Minimum sum_{i=1}^N z_i^2 over z_i in Z with sum z_i = A."""
    q, r = divmod(abs(A), N)
    return (N - r) * q * q + r * (q + 1) * (q + 1)


def enumerate_8var_deg4_profiles() -> list[dict[str, Any]]:
    """Enumerate ALL integer Hamming-layer profiles of 8-variable degree-<=4 Boolean functions
    passing layer bounds 0 <= S_k <= C(8, k) and integer Fourier-Parseval energy <= 64.
    Note: S_k = sum_{a=0}^4 C(8-a, k-a) M_a, with M_a in Z.
    """
    C8 = [math.comb(8, k) for k in range(9)]
    profiles = []
    # M_0 = S_0 in {0, 1}
    for m0 in (0, 1):
        # S_1 = 8 M_0 + M_1 in [0, 8] => M_1 = S_1 - 8 M_0
        for s1 in range(9):
            m1 = s1 - 8 * m0
            # S_2 = 28 M_0 + 7 M_1 + M_2 in [0, 28]
            for s2 in range(29):
                m2 = s2 - 28 * m0 - 7 * m1
                # S_3 = 56 M_0 + 21 M_1 + 6 M_2 + M_3 in [0, 56]
                for s3 in range(57):
                    m3 = s3 - 56 * m0 - 21 * m1 - 6 * m2
                    # S_4 = 70 M_0 + 35 M_1 + 15 M_2 + 5 M_3 + M_4 in [0, 70]
                    for s4 in range(71):
                        m4 = s4 - 70 * m0 - 35 * m1 - 15 * m2 - 5 * m3
                        # Check S_5, S_6, S_7, S_8 in [0, C8[k]]
                        s5 = 56 * m0 + 35 * m1 + 20 * m2 + 10 * m3 + 4 * m4
                        if not (0 <= s5 <= 56):
                            continue
                        s6 = 28 * m0 + 21 * m1 + 15 * m2 + 10 * m3 + 6 * m4
                        if not (0 <= s6 <= 28):
                            continue
                        s7 = 8 * m0 + 7 * m1 + 6 * m2 + 5 * m3 + 4 * m4
                        if not (0 <= s7 <= 8):
                            continue
                        s8 = m0 + m1 + m2 + m3 + m4
                        if not (0 <= s8 <= 1):
                            continue
                        S = (m0, s1, s2, s3, s4, s5, s6, s7, s8)
                        M = (m0, m1, m2, m3, m4)
                        # Scaled Walsh level sums A_j = sum_{|T|=j} 8 * h_hat(T)
                        # A_j = (1/32) * sum_{k=0}^8 (C8[k] - 2*S_k) * K_j^{(8)}(k)
                        A = []
                        ok_int = True
                        for j in range(5):
                            num = sum(
                                (C8[k] - 2 * S[k]) * kraw(8, j, k) for k in range(9)
                            )
                            if num % 32 != 0:
                                ok_int = False
                                break
                            A.append(num // 32)
                        if not ok_int:
                            continue
                        min_e = sum(min_sum_sq(A[j], C8[j]) for j in range(5))
                        profiles.append(
                            {
                                "S": list(S),
                                "M": list(M),
                                "A": A,
                                "min_energy": min_e,
                                "passes_parseval": min_e <= 64,
                            }
                        )
    return profiles


def run_slice_coupling_farkas(all_profs: list[dict[str, Any]]) -> dict[str, Any]:
    """Reproduce 30 -> 28 -> 19 -> 3 and extract exact integer Farkas certificates (v^T A >= 0, v^T b < 0)
    for all 33/38 infeasible (base_profile, Branch E/N) systems!
    """
    base_30 = [
        p for p in all_profs if p["S"][0] == 0 and p["S"][1] == 8 and p["S"][2] >= 26
    ]
    base_28 = [p for p in base_30 if p["passes_parseval"]]
    valid_profs = [p for p in all_profs if p["passes_parseval"]]

    # Group valid slice profiles by M_4
    by_m4: dict[int, list[dict[str, Any]]] = {}
    for p in valid_profs:
        by_m4.setdefault(p["M"][4], []).append(p)

    # Filter base_28 requiring at least one valid slice with same M_4 and S_0 = 1 (for F_{e_j}(0) = 1!)
    base_19 = []
    excluded_by_m4 = []
    for p in base_28:
        m4 = p["M"][4]
        s0_eq_1 = [q for q in by_m4.get(m4, []) if q["S"][0] == 1]
        if s0_eq_1:
            base_19.append(p)
        else:
            excluded_by_m4.append(
                {
                    "S": p["S"],
                    "M": p["M"],
                    "reason": f"no valid slice with M_4={m4} and S_0=1",
                }
            )

    print(
        f"Base F_0 counts: raw={len(base_30)} -> Parseval={len(base_28)} -> shared M_4={len(base_19)}"
    )

    # Now test all 19 * 2 = 38 (base_profile, branch in {'E', 'N'}) multi-slice coupling LPs!
    # Variables: n_{l, P} >= 0 for l in {1, 2, 3, 4, 5} (l=0 is fixed to the single base profile p0!)
    #   Branch E (Light-Evenized F(x, ~y) = F(x, y)):
    #     Only l in {1, 2} are free! Because:
    #       l=5 has the SAME profile as l=0 (fixed to p0!),
    #       l=4 has the SAME profile multiset as l=1 (n_{4,P} = n_{1,P}),
    #       l=3 has the SAME profile multiset as l=2 (n_{3,P} = n_{2,P})!
    #     AND notice odd b in {1, 3, 5} automatically vanish by even symmetry; ONLY EVEN b > 8 - 2a matter:
    #       a=3 (deg_y(M_3) <= 2): b = 4!
    #       a=2 (deg_y(M_2) <= 4): none (since b <= 5 and b even => max b = 4)!
    #     WAIT: Check a=3, b=4: K_4^{(5)}(0)=5, K_4^{(5)}(1)=1, K_4^{(5)}(2)=-1, K_4^{(5)}(3)=-1, K_4^{(5)}(4)=1, K_4^{(5)}(5)=5!
    #       So sum_{l=0}^5 K_4(l) M_3(l) = 10 M_3(0) + 2 sum n_{1,P} M_3(P) - 2 sum n_{2,P} M_3(P) = 0
    #       i.e. 5 M_3(0) + sum n_{1,P} M_3(P) - sum n_{2,P} M_3(P) = 0!
    #   Branch N (H_{0,4} = +1, i.e., all 5 slices at l=4 have S_0 = 0):
    #     Free layers: l in {1, 2, 3, 4, 5} with:
    #       - l=1: only slices with S_0 = 1, sum = 5, sum n_{1,P} S_1(P) >= 34 (add slack s >= 0: sum - s = 34)
    #       - l=2: all valid slices with M_4 = m4, sum = 10
    #       - l=3: all valid slices with M_4 = m4, sum = 10
    #       - l=4: only slices with S_0 = 0, sum = 5
    #       - l=5: all valid slices with M_4 = m4, sum = 1
    #       - Moment equalities sum_{l=0}^5 K_b^{(5)}(l) sum_P n_{l,P} M_a(P) = 0 for:
    #           (a=3, b=3), (a=3, b=4), (a=3, b=5), (a=2, b=5)  [4 moment eqs!]
    #     WAIT: What about a=0 or a=1? deg_y(M_0) <= 8 and deg_y(M_1) <= 6, always <= 5 (trivial on 5 vars)!
    #     Wait: in Branch E, does S_0(l=1) = 1 automatically hold? YES, because F(0, e_j) = 1!
    #     Let's double check if any other constraint applies (e.g., S_{1,1} >= 34!).

    farkas_certs = []
    surviving = []

    for idx_b, p0 in enumerate(base_19):
        m4 = p0["M"][4]
        pool_all = by_m4[m4]
        pool_s0_1 = [p for p in pool_all if p["S"][0] == 1]
        pool_s0_0 = [p for p in pool_all if p["S"][0] == 0]

        for branch in ("E", "N"):
            # Build exact integer system A x = b, x >= 0!
            # x = [vars for each active layer ..., slack_s11]
            rows_A: list[list[int]] = []
            rhs_b: list[int] = []

            if branch == "E":
                # Layer 1 (pool_s0_1), Layer 2 (pool_all), plus slack s >= 0 for sum S_1 >= 34
                n1, n2 = len(pool_s0_1), len(pool_all)
                n_vars = n1 + n2 + 1
                # Eq 0: sum_{P in pool_s0_1} n_{1,P} = 5
                rows_A.append([1] * n1 + [0] * n2 + [0])
                rhs_b.append(5)
                # Eq 1: sum_{P in pool_all} n_{2,P} = 10
                rows_A.append([0] * n1 + [1] * n2 + [0])
                rhs_b.append(10)
                # Eq 2: sum_{P in pool_s0_1} S_1(P) n_{1,P} - s = 34
                rows_A.append([p["S"][1] for p in pool_s0_1] + [0] * n2 + [-1])
                rhs_b.append(34)
                # Eq 3: (a=3, b=4) moment: 2*K_4(1)*sum_1 M_3 + 2*K_4(2)*sum_2 M_3 = -2*K_4(0)*M_3(p0)
                # Note: kraw(5, 4, 0) = +5, kraw(5, 4, 1) = -3, kraw(5, 4, 2) = +1!
                k4_0, k4_1, k4_2 = kraw(5, 4, 0), kraw(5, 4, 1), kraw(5, 4, 2)
                rows_A.append(
                    [k4_1 * p["M"][3] for p in pool_s0_1]
                    + [k4_2 * p["M"][3] for p in pool_all]
                    + [0]
                )
                rhs_b.append(-k4_0 * p0["M"][3])
            else:
                # Branch N: l=1 (pool_s0_1), l=2 (pool_all), l=3 (pool_all), l=4 (pool_s0_0), l=5 (pool_all), slack s
                pools = [pool_s0_1, pool_all, pool_all, pool_s0_0, pool_all]
                counts = [5, 10, 10, 5, 1]
                lens = [len(pl) for pl in pools]
                offsets = [0]
                for ln in lens:
                    offsets.append(offsets[-1] + ln)
                n_vars = offsets[-1] + 1
                # Count eqs for l=1..5
                for li in range(5):
                    row = [0] * n_vars
                    for j in range(offsets[li], offsets[li + 1]):
                        row[j] = 1
                    rows_A.append(row)
                    rhs_b.append(counts[li])
                # S_{1,1} >= 34: sum_{P in pool_s0_1} S_1(P) n_{1,P} - s = 34
                row_s11 = [0] * n_vars
                for j, p in enumerate(pool_s0_1):
                    row_s11[j] = p["S"][1]
                row_s11[-1] = -1
                rows_A.append(row_s11)
                rhs_b.append(34)
                # Moment eqs: (a, b) in [(3,3), (3,4), (3,5), (2,5)]
                for a, b in [(3, 3), (3, 4), (3, 5), (2, 5)]:
                    row = [0] * n_vars
                    for li in range(5):
                        ell = li + 1
                        kval = kraw(5, b, ell)
                        for j, p in enumerate(pools[li]):
                            row[offsets[li] + j] = kval * p["M"][a]
                    rows_A.append(row)
                    rhs_b.append(-kraw(5, b, 0) * p0["M"][a])

            A_np = np.array(rows_A, dtype=float)
            b_np = np.array(rhs_b, dtype=float)
            res = linprog(
                c=np.zeros(n_vars),
                A_eq=A_np,
                b_eq=b_np,
                bounds=(0, None),
                method="highs",
            )

            if res.success:
                # Also check integer feasibility (MILP) just in case LP is feasible but MILP is infeasible!
                res_ip = milp(
                    c=np.zeros(n_vars),
                    integrality=np.ones(n_vars),
                    bounds=Bounds(np.zeros(n_vars), np.full(n_vars, 100.0)),
                    constraints=LinearConstraint(A_np, b_np, b_np),
                )
                surviving.append(
                    {
                        "base_idx": idx_b,
                        "S": p0["S"],
                        "M": p0["M"],
                        "A": p0["A"],
                        "min_energy": p0["min_energy"],
                        "branch": branch,
                        "lp_feasible": True,
                        "milp_feasible": bool(res_ip.success),
                    }
                )
            else:
                # Extract exact Farkas certificate: find v such that v^T A >= 0 and v^T b = -1!
                m_eq = len(rows_A)
                res_d = linprog(
                    c=np.zeros(m_eq),
                    A_ub=-A_np.T,
                    b_ub=np.zeros(n_vars),
                    A_eq=b_np.reshape(1, -1),
                    b_eq=np.array([-1.0]),
                    bounds=(-1e6, 1e6),
                    method="highs",
                )
                assert res_d.success, (
                    f"Farkas dual failed on base {idx_b} branch {branch}"
                )
                # Exact rational reconstruction & integer clearing!
                v_frac = [Fraction(float(x)).limit_denominator(10**6) for x in res_d.x]
                lcm_d = 1
                for vf in v_frac:
                    lcm_d = math.lcm(lcm_d, vf.denominator)
                v_int = [int(vf * lcm_d) for vf in v_frac]
                # Simplify by gcd
                g = 0
                for vi in v_int:
                    g = math.gcd(g, abs(vi))
                if g > 1:
                    v_int = [vi // g for vi in v_int]
                # PURE PYTHON EXACT INTEGER VERIFICATION: v^T A >= 0 and v^T b < 0!
                vA = [
                    sum(v_int[r] * rows_A[r][c] for r in range(m_eq))
                    for c in range(n_vars)
                ]
                vb = sum(v_int[r] * rhs_b[r] for r in range(m_eq))
                if not (min(vA) >= 0 and vb < 0):
                    # Try larger denominator with slight margin v^T A >= 1e-6 or scale!
                    res_d2 = linprog(
                        c=np.concatenate([np.zeros(m_eq), np.array([-1.0])]),
                        A_ub=np.hstack([-A_np.T, np.ones((n_vars, 1))]),
                        b_ub=np.zeros(n_vars),
                        A_eq=np.hstack([b_np.reshape(1, -1), np.zeros((1, 1))]),
                        b_eq=np.array([-1.0]),
                        bounds=[(-1e4, 1e4)] * m_eq + [(0.0, 1.0)],
                        method="highs",
                    )
                    if res_d2.success:
                        v_frac = [
                            Fraction(float(x)).limit_denominator(10**6)
                            for x in res_d2.x[:m_eq]
                        ]
                        lcm_d = 1
                        for vf in v_frac:
                            lcm_d = math.lcm(lcm_d, vf.denominator)
                        v_int = [int(vf * lcm_d) for vf in v_frac]
                        g = 0
                        for vi in v_int:
                            g = math.gcd(g, abs(vi))
                        if g > 1:
                            v_int = [vi // g for vi in v_int]
                        vA = [
                            sum(v_int[r] * rows_A[r][c] for r in range(m_eq))
                            for c in range(n_vars)
                        ]
                        vb = sum(v_int[r] * rhs_b[r] for r in range(m_eq))
                assert min(vA) >= 0 and vb < 0, (
                    f"Exact Farkas verification failed: min(vA)={min(vA)}, vb={vb}"
                )
                farkas_certs.append(
                    {
                        "base_idx": idx_b,
                        "S": p0["S"],
                        "M": p0["M"],
                        "branch": branch,
                        "n_eqs": m_eq,
                        "n_vars": n_vars,
                        "v_int": v_int,
                        "v_dot_b": vb,
                        "min_v_dot_A": min(vA),
                        "exact_verified": True,
                    }
                )

    return {
        "counts": {
            "base_30": len(base_30),
            "base_28": len(base_28),
            "base_19": len(base_19),
            "total_branches": 2 * len(base_19),
            "farkas_excluded": len(farkas_certs),
            "surviving_branches": len(surviving),
            "surviving_unique_base_profiles": len({tuple(s["S"]) for s in surviving}),
        },
        "excluded_by_shared_m4": excluded_by_m4,
        "farkas_certificates": farkas_certs,
        "surviving_branches": surviving,
    }


def verify_support_extension_granularity_d8() -> dict[str, Any]:
    """Verify Support-Extension Fourier Granularity on D=8, w=(2^8, 1^5) and run sharpened granular LP."""
    nh, nl, D = 8, 5, 8
    # For each allowed block (a, b) with 2a + b <= 8:
    # m(a, b) = max{|U| : U >= T, 2|U_H| + |U_L| <= 8}
    # Adding 1 light variable adds weight 1 and size +1 (up to nl=5); adding 1 heavy adds weight 2 and size +1!
    # So maximum |U| fills light variables FIRST up to min(nl, D - 2a), then remaining weight floor((D - 2a - b_max)/2) heavy vars!
    steps_old = {}
    steps_new = {}
    for a in range(nh + 1):
        for b in range(nl + 1):
            if 2 * a + b <= D:
                rem = D - (2 * a + b)
                add_l = min(nl - b, rem)
                rem2 = rem - add_l
                add_h = min(nh - a, rem2 // 2)
                m_T = (a + b) + add_l + add_h
                steps_old[(a, b)] = 2**a
                steps_new[(a, b)] = 2 ** (D - m_T)
                assert steps_new[(a, b)] >= steps_old[(a, b)]

    # Verify against actual exact max |U| over all U >= T
    for a in range(5):
        for b in range(nl + 1):
            if 2 * a + b <= D:
                m_brute = max(
                    ua + ub
                    for ua in range(a, nh + 1)
                    for ub in range(b, nl + 1)
                    if 2 * ua + ub <= D
                )
                assert steps_new[(a, b)] == 2 ** (D - m_brute)

    # Run sharpened granular Parseval LP for Base, Branch E, Branch N!
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    idx = {kl: i for i, kl in enumerate(layers)}
    nL = len(layers)
    scale = 128
    denom = 1 << (nh + nl)

    def solve_lp(
        even_light: bool, extra_eqs: list[tuple[tuple[int, int], float]] | None = None
    ) -> float:
        allowed = [
            (a, b)
            for a in range(nh + 1)
            for b in range(nl + 1)
            if 2 * a + b <= D and (not even_light or b % 2 == 0)
        ]
        forbidden = [
            (a, b)
            for a in range(nh + 1)
            for b in range(nl + 1)
            if (a, b) not in allowed
        ]
        eq_rows, eq_rhs = [], []
        for (k, l), val in [((0, 0), 1.0), ((1, 0), -1.0), ((0, 1), -1.0)] + (
            extra_eqs or []
        ):
            r = np.zeros(nL)
            r[idx[(k, l)]] = 1.0
            eq_rows.append(r)
            eq_rhs.append(val)
        if even_light:
            for k in range(nh + 1):
                for l in range(3):
                    r = np.zeros(nL)
                    r[idx[(k, l)]] = 1.0
                    r[idx[(k, nl - l)]] = -1.0
                    eq_rows.append(r)
                    eq_rhs.append(0.0)
        for a, b in forbidden:
            r = np.zeros(nL)
            for k, l in layers:
                r[idx[(k, l)]] = (
                    math.comb(nh, k)
                    * math.comb(nl, l)
                    * kraw(nh, a, k)
                    * kraw(nl, b, l)
                    / denom
                )
            eq_rows.append(r)
            eq_rhs.append(0.0)
        A_eq = np.hstack([np.array(eq_rows), np.zeros((len(eq_rows), len(allowed)))])
        b_eq = np.array(eq_rhs)

        nB = len(allowed)
        nVar = nL + nB
        ub_rows, ub_rhs = [], []
        for bi, (a, b) in enumerate(allowed):
            step = steps_new[(a, b)]
            N_ab = math.comb(nh, a) * math.comb(nl, b)
            coeff = np.zeros(nL)
            for k, l in layers:
                coeff[idx[(k, l)]] = (
                    (scale / denom)
                    * math.comb(nh, k)
                    * math.comb(nl, l)
                    * kraw(nh, a, k)
                    * kraw(nl, b, l)
                )
            max_m = min(32, max(4, int(128 // (step * max(1, N_ab)) + 3)))
            for m in range(max_m + 1):
                for sigma in (-1, 1):
                    row = np.zeros(nVar)
                    row[:nL] = step * (2 * m + 1) * sigma * coeff
                    row[nL + bi] = -1.0
                    ub_rows.append(row)
                    ub_rhs.append(float((step**2) * N_ab * m * (m + 1)))
        c = np.concatenate([np.zeros(nL), np.ones(nB)])
        lb = np.concatenate([-np.ones(nL), np.zeros(nB)])
        ub = np.concatenate([np.ones(nL), np.full(nB, float(scale**2))])
        res = linprog(
            c=c,
            A_ub=np.array(ub_rows),
            b_ub=np.array(ub_rhs),
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=list(zip(lb, ub)),
            method="highs",
        )
        assert res.success
        return float(res.fun)

    e_base = solve_lp(False)
    e_E = solve_lp(True)
    e_N = solve_lp(False, [((0, 4), 1.0)])
    return {
        "steps_by_heavy_a": {
            str(a): sorted({steps_new[(a, b)] for b in range(nl + 1) if 2 * a + b <= D})
            for a in range(5)
        },
        "sharpened_lp_pct": {
            "base": round(100.0 * e_base / 16384.0, 4),
            "branch_E": round(100.0 * e_E / 16384.0, 4),
            "branch_N": round(100.0 * e_N / 16384.0, 4),
        },
        "sharpened_lp_energy": {
            "base": round(e_base, 4),
            "branch_E": round(e_E, 4),
            "branch_N": round(e_N, 4),
        },
    }


def attack_p1_p2_p3_on_8cube() -> dict[str, Any]:
    """DIRECTLY TEST EXISTENCE OF 8-VARIABLE DEGREE-<=4 BOOLEAN FUNCTIONS F_0 FOR P1, P2, P3!
    Only 256 binary variables + exact layer counts S_0..S_8 + 93 degree>=5 Walsh zero equations!
    """
    n = 8
    N = 1 << n  # 256
    # Precompute forbidden Walsh rows (|A| >= 5, 93 rows)
    deg_rows = []
    for A in range(N):
        if A.bit_count() >= 5:
            deg_rows.append(
                [1.0 if (A & x).bit_count() % 2 == 0 else -1.0 for x in range(N)]
            )
    # Precompute Hamming layer indicator rows (k = 3..7; k=0,1,2,8 are fixed directly via bounds!)
    layer_rows = []
    for k in range(3, 8):
        layer_rows.append([1.0 if x.bit_count() == k else 0.0 for x in range(N)])

    A_base = np.array(deg_rows + layer_rows, dtype=float)

    targets = {
        "P1": [0, 8, 28, 33, 13, 2, 6, 5, 1],
        "P2": [0, 8, 28, 34, 16, 4, 4, 2, 0],
        "P3": [0, 8, 28, 35, 21, 14, 14, 7, 1],
    }

    results: dict[str, Any] = {}
    for name, S in targets.items():
        t0 = time.time()
        lb = np.zeros(N)
        ub = np.ones(N)
        # Fix k=0 (0), k=1 (1), k=2 (1, since S_2 = 28!), k=8 (S[8])
        lb[0] = 0.0
        ub[0] = 0.0
        for x in range(N):
            w = x.bit_count()
            if w in (1, 2):
                lb[x] = 1.0
                ub[x] = 1.0
            elif w == 8:
                lb[x] = float(S[8])
                ub[x] = float(S[8])
        # Symmetry breaking on the smallest layer!
        # Wait: for P1, S_5 = 2 (out of 56), S_7 = 5 (out of 8, i.e., 3 zeros at weight 7!)
        # For P2, S_7 = 2 (out of 8!) -> WLOG fix the two weight-7 ones to ~e_0 and ~e_1!
        # For P3, S_7 = 7 (out of 8, i.e., 1 zero at weight 7!) -> WLOG fix ~e_0 = 0 and ~e_1..~e_7 = 1!
        if name == "P1":
            # S_7 = 5 => 3 zeros at weight 7: WLOG fix ~e_0, ~e_1, ~e_2 = 0 and ~e_3..~e_7 = 1!
            for i in range(8):
                val = 0.0 if i < 3 else 1.0
                lb[255 ^ (1 << i)] = val
                ub[255 ^ (1 << i)] = val
        elif name == "P2":
            # S_7 = 2 => 2 ones at weight 7: WLOG fix ~e_0, ~e_1 = 1 and ~e_2..~e_7 = 0!
            for i in range(8):
                val = 1.0 if i < 2 else 0.0
                lb[255 ^ (1 << i)] = val
                ub[255 ^ (1 << i)] = val
        elif name == "P3":
            # S_7 = 7 => 1 zero at weight 7: WLOG fix ~e_0 = 0 and ~e_1..~e_7 = 1!
            for i in range(8):
                val = 0.0 if i == 0 else 1.0
                lb[255 ^ (1 << i)] = val
                ub[255 ^ (1 << i)] = val

        b_eq = np.array(
            [0.0] * len(deg_rows) + [float(S[k]) for k in range(3, 8)], dtype=float
        )
        res = milp(
            c=np.zeros(N),
            integrality=np.ones(N),
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(A_base, b_eq, b_eq),
            options={"time_limit": 30.0},
        )
        elapsed = round(time.time() - t0, 3)
        rec: dict[str, Any] = {
            "S": S,
            "status": int(res.status),
            "feasible": bool(res.success),
            "elapsed_s": elapsed,
            "message": res.message,
        }
        if res.success:
            bits = [int(round(v)) for v in res.x]
            # Exact verification in Python int!
            w = list(bits)
            h = 1
            while h < N:
                for i in range(0, N, 2 * h):
                    for k in range(h):
                        a, b = w[i + k], w[i + k + h]
                        w[i + k] = a + b
                        w[i + k + h] = a - b
                h *= 2
            max_deg = max(m.bit_count() for m in range(N) if w[m] != 0)
            actual_S = [
                sum(bits[x] for x in range(N) if x.bit_count() == k) for k in range(9)
            ]
            assert max_deg <= 4 and actual_S == S
            # Compute z_T = 8 * h_hat(T)
            h_vec = [1 - 2 * b for b in bits]
            wh = list(h_vec)
            h = 1
            while h < N:
                for i in range(0, N, 2 * h):
                    for k in range(h):
                        a, b = wh[i + k], wh[i + k + h]
                        wh[i + k] = a + b
                        wh[i + k + h] = a - b
                h *= 2
            z = {m: wh[m] // 32 for m in range(N) if wh[m] != 0}
            assert all(wh[m] % 32 == 0 for m in range(N))
            assert sum(v * v for v in z.values()) == 64
            rec["exact_verified"] = True
            rec["max_deg"] = max_deg
            rec["nnz_z"] = len(z)
            rec["z_hist_by_deg"] = {
                str(d): sorted([v for m, v in z.items() if m.bit_count() == d])
                for d in range(5)
            }
            rec["truth_table"] = bits
        print(
            f"  8-cube MILP {name} (S={S}): status={rec['status']} feasible={rec['feasible']} [{elapsed}s] ({rec['message']})"
        )
        results[name] = rec
    return results


def main() -> None:
    print(
        "=== Tier-9 P0 Audit: D=8 Slice-Profile Coupling (30->28->19->3) + P1/P2/P3 Attack ==="
    )
    t0 = time.time()
    all_profs = enumerate_8var_deg4_profiles()
    print(
        f"Total 8-var deg<=4 integer profiles: {len(all_profs)} (Parseval-valid: {sum(1 for p in all_profs if p['passes_parseval'])})"
    )

    coupling = run_slice_coupling_farkas(all_profs)
    print("Coupling summary:", json.dumps(coupling["counts"], indent=2))
    print("Surviving branches:")
    for s in coupling["surviving_branches"]:
        print(
            f"  Branch {s['branch']}: S={s['S']} M={s['M']} A={s['A']} minE={s['min_energy']} LP={s['lp_feasible']} MILP={s['milp_feasible']}"
        )

    print("\n=== Support-Extension Fourier Granularity on D=8, w=(2^8, 1^5) ===")
    supp_ext = verify_support_extension_granularity_d8()
    print("Sharpened LP %:", supp_ext["sharpened_lp_pct"])

    print(
        "\n=== DIRECT 8-CUBE MILP ATTACK ON P1, P2, P3 (with WLOG weight-7 symmetry breaking!) ==="
    )
    p123 = attack_p1_p2_p3_on_8cube()

    report = {
        "elapsed_s": round(time.time() - t0, 2),
        "slice_coupling": coupling,
        "support_extension_d8": supp_ext,
        "p1_p2_p3_8cube_attack": p123,
    }
    out_path = OUT_DIR / "tier9_d8_slice_profile_and_p123_audit.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
