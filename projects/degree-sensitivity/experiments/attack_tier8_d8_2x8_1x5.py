#!/usr/bin/env python3
# ruff: noqa: E741
"""Tier-8 Deep Structural & Exact Attack on Track B Master Candidate D=8, w=(2^8, 1^5).

Key mathematical property (Dominance):
  Any normalized origin-sensitive F : {0,1}^8 x {0,1}^k -> {0,1} with deg_{(2^8,1^k)}(F) <= 8
  and k >= 5 restricts (by setting y_6 = ... = y_k = 0) to a valid D=8, w=(2^8, 1^5) witness.
  Conversely:
    - Constructing D=8, w=(2^8, 1^5) gives recursive exponent alpha ~= 1.63267 > log_3(6) ~= 1.63093!
    - Refuting D=8, w=(2^8, 1^5) SIMULTANEOUSLY refutes (2^8, 1^5), (2^8, 1^6), and all k >= 5!

This script executes:
  1. Exact bi-graded Krawtchouk LP on all 54 layers (k in 0..8, l in 0..5):
     exact bounds on H_{k,l}, especially H_{2,0}, H_{1,1}, H_{0,4}, H_{8,0}, H_{0,5}, H_{8,5}.
  2. Light-Evenization Dichotomy:
     - Branch N: H_{0,4} = +1 (all 5 points (0, 1 - e_j) have F = 0) -> LP + Granular Parseval LP!
     - Branch E: Light-Evenized F(x, 1-y) = F(x, y) (lossless whenever exists j with F(0, 1-e_j)=1)
       -> LP + Granular Parseval LP + exact integer layer profile analysis!
  3. Exact rational Farkas duals for forced layer bounds (e.g., S_2(F_0) >= 26, sum F(e_i, e_j) >= 34).
  4. Fast symmetry-guided MILP witness search for (2^8, 1^k) across k = 1..5 to test BOTH
     existence (breakthrough witness!) and structural obstruction.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier8-d8"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def kraw(n: int, a: int, k: int) -> int:
    s = 0
    for r in range(min(a, k) + 1):
        if a - r <= n - k:
            s += ((-1) ** r) * math.comb(k, r) * math.comb(n - k, a - r)
    return s


def run_bigraded_lp(
    nh: int = 8,
    nl: int = 5,
    D: int = 8,
    wh: int = 2,
    wl: int = 1,
    even_light: bool = False,
    extra_eqs: list[tuple[tuple[int, int], float]] | None = None,
    use_granular_parseval: bool = False,
) -> dict[str, Any]:
    """Build and solve bi-graded LP (or Granular Parseval LP) on H_{k,l} in [-1, 1]."""
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    idx = {kl: i for i, kl in enumerate(layers)}
    nL = len(layers)

    # Allowed Walsh blocks (a, b)
    allowed_blocks = []
    forbidden_blocks = []
    for a in range(nh + 1):
        for b in range(nl + 1):
            is_allowed = (wh * a + wl * b <= D) and (not even_light or (b % 2 == 0))
            if is_allowed:
                allowed_blocks.append((a, b))
            else:
                forbidden_blocks.append((a, b))

    # Build Krawtchouk matrix M[(a,b), (k,l)] = C(nh,k)*C(nl,l) * K_a(k) * K_b(l) / 2^(nh+nl)
    # Note: sum_{k,l} C(nh,k)C(nl,l) K_a(k)K_b(l) H_{k,l} = 2^(nh+nl) * A_{a,b} / scale
    # With scale = 2^(D-1) = 128, z_T = 128 * h_hat(T) in 2^a * Z (for wh=2, wl=1, D=8),
    # A_{a,b} = sum_{|A|=a,|B|=b} z_{A,B} = (128 / 2^(nh+nl)) * sum_{k,l} C(nh,k)C(nl,l) K_a(k)K_b(l) H_{k,l}.
    # Wait: K_a(k) is sum_{|A|=a} chi_A(x) for fixed x of weight k!
    # Double check: sum_{|x|=k} sum_{|A|=a} chi_A(x) = C(nh,k) * K_a(k).
    # So sum_{A,B} sum_{x,y} h(x,y) chi_A(x) chi_B(y) = sum_{k,l} C(nh,k)C(nl,l) K_a(k)K_b(l) H_{k,l}.
    # Hence A_{a,b} = (scale / 2^(nh+nl)) * sum_{k,l} C(nh,k)C(nl,l) K_a(k)K_b(l) H_{k,l}.
    scale = 2 ** (D - 1)  # 128
    denom = 2 ** (nh + nl)  # 8192

    # Equality constraints on H_{k,l}:
    # 1. Normalization & origin sensitivity
    eq_rows = []
    eq_rhs = []

    def add_eq_layer(k: int, l: int, val: float) -> None:
        r = np.zeros(nL)
        r[idx[(k, l)]] = 1.0
        eq_rows.append(r)
        eq_rhs.append(val)

    add_eq_layer(0, 0, 1.0)
    add_eq_layer(1, 0, -1.0)
    add_eq_layer(0, 1, -1.0)

    if even_light:
        for k in range(nh + 1):
            for l in range((nl + 1) // 2):
                r = np.zeros(nL)
                r[idx[(k, l)]] = 1.0
                r[idx[(k, nl - l)]] = -1.0
                eq_rows.append(r)
                eq_rhs.append(0.0)

    if extra_eqs:
        for (k, l), val in extra_eqs:
            add_eq_layer(k, l, val)

    # Forbidden Walsh blocks: sum_{k,l} C(nh,k)C(nl,l) K_a(k)K_b(l) H_{k,l} = 0
    for a, b in forbidden_blocks:
        r = np.zeros(nL)
        for k, l in layers:
            r[idx[(k, l)]] = math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) / denom
        eq_rows.append(r)
        eq_rhs.append(0.0)

    A_eq = np.array(eq_rows, dtype=float)
    b_eq = np.array(eq_rhs, dtype=float)

    if not use_granular_parseval:
        # Check feasibility + bounds on key layers
        bounds = Bounds(-np.ones(nL), np.ones(nL))
        con = LinearConstraint(A_eq, b_eq, b_eq)
        res = milp(c=np.zeros(nL), bounds=bounds, constraints=con)
        if not res.success:
            return {"feasible": False, "status": int(res.status), "message": res.message}

        key_layers = [(2, 0), (1, 1), (0, 2), (0, 4), (0, 5), (7, 0), (8, 0), (8, 5), (2, 1), (3, 0)]
        layer_ranges = {}
        for k, l in key_layers:
            c_min = np.zeros(nL)
            c_min[idx[(k, l)]] = 1.0
            r_min = milp(c=c_min, bounds=bounds, constraints=con)
            r_max = milp(c=-c_min, bounds=bounds, constraints=con)
            layer_ranges[f"({k},{l})"] = [round(float(r_min.fun), 8), round(float(-r_max.fun), 8)]
        return {
            "feasible": True,
            "n_allowed_blocks": len(allowed_blocks),
            "layer_ranges": layer_ranges,
        }

    # Granular Parseval LP:
    # Variables: [H_{k,l} (nL), e_{a,b} (nB)]
    # For each allowed block (a, b): step s = 2^a, count N = C(nh,a)*C(nl,b).
    # Note: for even_light, does s stay 2^a? Yes, safe lower bound s = 2^a (check exactness below).
    # Granular convex hull of sum_{T in (a,b)} z_T^2 >= s*(2m+1)*sigma*A_{a,b} - s^2 * N * m*(m+1)
    # for m = 0..25, sigma in {-1, +1}.
    nB = len(allowed_blocks)
    nVar = nL + nB

    # Equality constraints padded with zeros for e_{a,b}
    A_eq_pad = np.hstack([A_eq, np.zeros((A_eq.shape[0], nB))])

    ineq_rows = []
    ineq_ub = []
    for bi, (a, b) in enumerate(allowed_blocks):
        step = 2 ** a
        N_ab = math.comb(nh, a) * math.comb(nl, b)
        # A_{a,b} = sum_{k,l} coeff_{k,l} H_{k,l}
        coeff = np.zeros(nL)
        for k, l in layers:
            coeff[idx[(k, l)]] = (scale / denom) * math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l)
        # Max possible |A_{a,b}| / (step * N_ab) <= 128 / step
        max_m = min(32, max(4, int(128 // (step * max(1, N_ab)) + 3)))
        for m in range(max_m + 1):
            for sigma in (-1, 1):
                # step*(2m+1)*sigma * A_{a,b} - e_{a,b} <= step^2 * N_ab * m * (m + 1)
                row = np.zeros(nVar)
                row[:nL] = step * (2 * m + 1) * sigma * coeff
                row[nL + bi] = -1.0
                ineq_rows.append(row)
                ineq_ub.append(float((step ** 2) * N_ab * m * (m + 1)))

    A_ub = np.array(ineq_rows, dtype=float)
    b_ub = np.array(ineq_ub, dtype=float)

    lb = np.concatenate([-np.ones(nL), np.zeros(nB)])
    ub = np.concatenate([np.ones(nL), np.full(nB, float(scale ** 2))])
    c_obj = np.concatenate([np.zeros(nL), np.ones(nB)])

    cons = [
        LinearConstraint(A_eq_pad, b_eq, b_eq),
        LinearConstraint(A_ub, -np.inf, b_ub),
    ]
    res = milp(c=c_obj, bounds=Bounds(lb, ub), constraints=cons)
    if not res.success:
        return {"feasible": False, "status": int(res.status), "message": res.message}

    H_sol = res.x[:nL]
    e_sol = res.x[nL:]
    parseval_cap = scale ** 2
    out: dict[str, Any] = {
        "feasible": True,
        "min_granular_energy": round(float(res.fun), 6),
        "parseval_cap": parseval_cap,
        "ratio": round(float(res.fun / parseval_cap), 6),
        "exceeds_cap": bool(res.fun > parseval_cap + 1e-6),
        "top_blocks": [
            {"block": list(allowed_blocks[i]), "energy": round(float(e_sol[i]), 3)}
            for i in np.argsort(-e_sol)[:8]
        ],
        "sol_key_layers": {
            f"({k},{l})": round(float(H_sol[idx[(k, l)]]), 6)
            for (k, l) in [(2, 0), (1, 1), (0, 2), (0, 4), (0, 5), (7, 0), (8, 0), (8, 5)]
        },
    }
    return out


def extract_exact_dual_H20_and_H11() -> dict[str, Any]:
    """Extract exact rational duals for H_{2,0} <= -6/7 and H_{1,1} <= -2/3 in D=8, w=(2^8, 1^5)."""
    nh, nl, D = 8, 5, 8
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    idx = {kl: i for i, kl in enumerate(layers)}
    nL = len(layers)

    # Basis of allowed Walsh polynomials evaluated on layers:
    # A function H_{k,l} satisfies all forbidden-block constraints iff
    # H_{k,l} = sum_{2a+b<=8} c_{a,b} * (K_a(k)/C(nh,a)) * (K_b(l)/C(nl,b)).
    # Equivalently, w_{k,l} is orthogonal to all allowed blocks iff
    # sum_{k,l} w_{k,l} * K_a(k) * K_b(l) = 0 for all 2a + b <= 8!
    # Wait: let's work with un-averaged layer sums L_{k,l} = C(nh,k)C(nl,l) H_{k,l}.
    # L_{k,l} = sum_{2a+b<=8} alpha_{a,b} * (krawSum(nh,a,k) * krawSum(nl,b,l))
    # where krawSum(n, a, k) = C(n,k) * K_a(k) / C(n,a) = sum_{|x|=k} chi_A(x) (for |A|=a)!
    def kraw_sum(n: int, a: int, k: int) -> int:
        # sum_{|x|=k} chi_A(x) = sum_r (-1)^r C(a, r) C(n-a, k-r)
        s = 0
        for r in range(min(a, k) + 1):
            if k - r <= n - a:
                s += ((-1) ** r) * math.comb(a, r) * math.comb(n - a, k - r)
        return s

    allowed = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 2 * a + b <= D]
    M_orth = np.zeros((len(allowed), nL), dtype=float)
    for bi, (a, b) in enumerate(allowed):
        for li, (k, l) in enumerate(layers):
            M_orth[bi, li] = kraw_sum(nh, a, k) * kraw_sum(nl, b, l)

    caps = np.array([math.comb(nh, k) * math.comb(nl, l) for k, l in layers], dtype=float)
    fixed = {(0, 0): 1.0, (1, 0): -8.0, (0, 1): -5.0}

    results = {}
    for target_name, target_kl in [("H20_le_neg6_7", (2, 0)), ("H11_le_neg2_3", (1, 1))]:
        # We want w in R^{nL} such that:
        #   M_orth @ w = 0
        #   w[target] = -1  =>  L[target] = sum_{kl != target} w[kl] L[kl]
        #   Minimize upper bound on L[target]: sum_{kl in fixed} w[kl]*L[kl] + sum_{kl free} |w[kl]| * cap[kl]
        # Split w = u - v (u, v >= 0) on free layers!
        t_idx = idx[target_kl]
        # Variables: w (nL), abs_w (nL)
        nVar = 2 * nL
        c_obj = np.zeros(nVar)
        for li, kl in enumerate(layers):
            if kl == target_kl:
                continue
            elif kl in fixed:
                c_obj[li] = fixed[kl]
            else:
                c_obj[nL + li] = caps[li]
                # Small tie-breaker for sparsity
                c_obj[nL + li] += 1e-6

        eq_A = np.zeros((len(allowed) + 1, nVar))
        eq_b = np.zeros(len(allowed) + 1)
        eq_A[:len(allowed), :nL] = M_orth
        eq_A[len(allowed), t_idx] = 1.0
        eq_b[len(allowed)] = -1.0

        # -abs_w <= w <= abs_w  =>  w - abs_w <= 0  and  -w - abs_w <= 0
        ub_rows = []
        ub_rhs = []
        for li in range(nL):
            r1 = np.zeros(nVar)
            r1[li] = 1.0
            r1[nL + li] = -1.0
            r2 = np.zeros(nVar)
            r2[li] = -1.0
            r2[nL + li] = -1.0
            ub_rows.extend([r1, r2])
            ub_rhs.extend([0.0, 0.0])

        res = milp(
            c=c_obj,
            bounds=Bounds(np.concatenate([np.full(nL, -1e6), np.zeros(nL)]), np.full(nVar, 1e6)),
            constraints=[
                LinearConstraint(eq_A, eq_b, eq_b),
                LinearConstraint(np.array(ub_rows), -np.inf, np.array(ub_rhs)),
            ],
        )
        w = res.x[:nL]
        # Identify nonzero support and solve exact rational system
        nz = [li for li in range(nL) if abs(w[li]) > 1e-7]
        # Exact rational reconstruction via Fraction limit_denominator
        frac_w = {layers[li]: Fraction(float(w[li])).limit_denominator(100000) for li in nz}
        # Verify exact orthogonality!
        max_orth_err = 0
        for a, b in allowed:
            val = sum(
                fw * kraw_sum(nh, a, k) * kraw_sum(nl, b, l)
                for (k, l), fw in frac_w.items()
            )
            if val != 0:
                max_orth_err += 1
        # Clear denominators
        lcm_d = 1
        for fw in frac_w.values():
            lcm_d = math.lcm(lcm_d, fw.denominator)
        int_w = {kl: int(fw * lcm_d) for kl, fw in frac_w.items()}
        # Compute exact bound on L[target]
        w_t = -int_w[target_kl]  # positive!
        rhs = 0
        for (k, l), wi in int_w.items():
            if (k, l) == target_kl:
                continue
            elif (k, l) in fixed:
                rhs += wi * int(fixed[(k, l)])
            else:
                rhs += abs(wi) * math.comb(nh, k) * math.comb(nl, l)
        exact_L_ub = Fraction(rhs, w_t)
        exact_H_ub = exact_L_ub / math.comb(nh, target_kl[0]) / math.comb(nl, target_kl[1])
        results[target_name] = {
            "exact_orth_errors": max_orth_err,
            "nnz": len(int_w),
            "target_weight": w_t,
            "exact_L_ub": str(exact_L_ub),
            "exact_H_ub": str(exact_H_ub),
            "weights": {f"({k},{l})": v for (k, l), v in sorted(int_w.items())},
        }
    return results


def test_symmetric_witness_milp(nh: int, nl: int, D: int = 8, light_sym: str = "full", heavy_sym: str = "full", time_limit: float = 15.0) -> dict[str, Any]:
    """Search for a symmetric Boolean witness F : {0,1}^nh x {0,1}^nl -> {0,1} via exact MILP.

    Groups:
      - light_sym="full": S_{nl} (depends only on |y| in 0..nl)
      - light_sym="C_nl": cyclic symmetry on nl light vars
      - heavy_sym="full": S_{nh} (depends only on |x| in 0..nh)
      - heavy_sym="C8": cyclic symmetry on 8 heavy vars (36 orbits of {0,1}^8)
      - heavy_sym="2x4": S_4 x S_4 on 4+4 heavy vars (25 orbits)
      - heavy_sym="Z2x4": Z_2^4 block symmetry
    """
    # Build orbits on {0,1}^nh and {0,1}^nl
    def get_orbits(n: int, mode: str) -> list[list[int]]:
        if mode == "full":
            orbs: dict[int, list[int]] = {}
            for mask in range(1 << n):
                w = mask.bit_count()
                orbs.setdefault(w, []).append(mask)
            return list(orbs.values())
        elif mode == "cyclic":
            seen = set()
            orbs_list = []
            for mask in range(1 << n):
                if mask in seen:
                    continue
                orb = []
                cur = mask
                for _ in range(n):
                    if cur not in seen:
                        seen.add(cur)
                        orb.append(cur)
                    cur = ((cur << 1) & ((1 << n) - 1)) | (cur >> (n - 1))
                orbs_list.append(orb)
            return orbs_list
        elif mode == "dihedral":
            seen = set()
            orbs_list = []
            for mask in range(1 << n):
                if mask in seen:
                    continue
                orb = []
                for rev in (False, True):
                    m0 = mask
                    if rev:
                        m0 = sum(((mask >> i) & 1) << (n - 1 - i) for i in range(n))
                    cur = m0
                    for _ in range(n):
                        if cur not in seen:
                            seen.add(cur)
                            orb.append(cur)
                        cur = ((cur << 1) & ((1 << n) - 1)) | (cur >> (n - 1))
                orbs_list.append(orb)
            return orbs_list
        elif mode == "2x4" and n == 8:
            orbs2: dict[tuple[int, int], list[int]] = {}
            for mask in range(1 << 8):
                w1 = (mask & 0xF).bit_count()
                w2 = (mask >> 4).bit_count()
                key = (min(w1, w2), max(w1, w2))
                orbs2.setdefault(key, []).append(mask)
            return list(orbs2.values())
        else:
            return [[m] for m in range(1 << n)]

    h_orbs = get_orbits(nh, heavy_sym)
    l_orbs = get_orbits(nl, light_sym)
    nH, nL = len(h_orbs), len(l_orbs)
    nVar = nH * nL

    # Map each mask to its orbit index
    h_map = np.zeros(1 << nh, dtype=int)
    for oi, orb in enumerate(h_orbs):
        for m in orb:
            h_map[m] = oi
    l_map = np.zeros(1 << nl, dtype=int)
    for oi, orb in enumerate(l_orbs):
        for m in orb:
            l_map[m] = oi

    # Compute FWHT-based Walsh coefficient rows for forbidden modes!
    # For a single forbidden mode (A, B) with 2|A| + |B| > D:
    # sum_{x, y} F(x, y) chi_A(x) chi_B(y) = sum_{oh, ol} F[oh, ol] * (sum_{x in oh} chi_A(x)) * (sum_{y in ol} chi_B(y)) = 0!
    # Precompute chi tables: H_chi[A, oh] = sum_{x in oh} (-1)^{popcount(x & A)}
    def build_chi_table(n: int, orbs: list[list[int]]) -> np.ndarray:
        N = 1 << n
        # Put 1 at each mask in orbit, run FWHT!
        mat = np.zeros((N, len(orbs)), dtype=np.int64)
        for oi, orb in enumerate(orbs):
            for m in orb:
                mat[m, oi] = 1
        # In-place FWHT along axis 0
        h = 1
        while h < N:
            for i in range(0, N, 2 * h):
                a = mat[i : i + h].copy()
                b = mat[i + h : i + 2 * h].copy()
                mat[i : i + h] = a + b
                mat[i + h : i + 2 * h] = a - b
            h *= 2
        return mat

    H_chi = build_chi_table(nh, h_orbs)  # (2^nh, nH)
    L_chi = build_chi_table(nl, l_orbs)  # (2^nl, nL)

    # Deduplicate forbidden rows using orbit representatives on A, B (same symmetry preserves Walsh orbits!)
    eq_rows = []
    for a_orb in h_orbs:
        A = a_orb[0]
        wa = A.bit_count()
        for b_orb in l_orbs:
            B = b_orb[0]
            wb = B.bit_count()
            if 2 * wa + wb > D:
                row = np.outer(H_chi[A], L_chi[B]).reshape(-1)
                if np.any(row != 0):
                    eq_rows.append(row.astype(float))

    # Fixed boundary conditions: F(0, 0) = 0, F(e_i, 0) = 1, F(0, e_j) = 1
    lb = np.zeros(nVar)
    ub = np.ones(nVar)

    def fix_pt(xm: int, ym: int, val: int) -> None:
        v = h_map[xm] * nL + l_map[ym]
        lb[v] = max(lb[v], float(val))
        ub[v] = min(ub[v], float(val))

    fix_pt(0, 0, 0)
    for i in range(nh):
        fix_pt(1 << i, 0, 1)
    for j in range(nl):
        fix_pt(0, 1 << j, 1)

    if np.any(lb > ub):
        return {"nh": nh, "nl": nl, "heavy_sym": heavy_sym, "light_sym": light_sym, "status": "TRIVIALLY_INFEASIBLE"}

    A_eq = np.array(eq_rows, dtype=float)
    b_eq = np.zeros(len(eq_rows), dtype=float)
    res = milp(
        c=np.zeros(nVar),
        integrality=np.ones(nVar),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_eq, b_eq, b_eq),
        options={"time_limit": time_limit},
    )
    return {
        "nh": nh,
        "nl": nl,
        "heavy_sym": heavy_sym,
        "light_sym": light_sym,
        "n_vars": nVar,
        "n_eqs": len(eq_rows),
        "success": bool(res.success),
        "status": int(res.status),
        "message": res.message,
    }


def main() -> None:
    print("=== Tier-8 P0 Deep Attack on D=8, w=(2^8, 1^5) ===")
    report: dict[str, Any] = {}

    # 1. Base bi-graded LP & Granular Parseval
    print("\n[1] Base bi-graded LP & Granular Parseval:")
    report["base_lp"] = run_bigraded_lp(even_light=False, use_granular_parseval=False)
    report["base_granular"] = run_bigraded_lp(even_light=False, use_granular_parseval=True)
    print("  Base LP ranges:", report["base_lp"]["layer_ranges"])
    print("  Base Granular energy:", report["base_granular"]["min_granular_energy"], "/", report["base_granular"]["parseval_cap"])

    # 2. Light-Evenization Dichotomy: Branch N (H_{0,4} = +1) vs Branch E (even_light=True)
    print("\n[2] Light-Evenization Dichotomy:")
    report["branch_N_H04_eq_1_lp"] = run_bigraded_lp(even_light=False, extra_eqs=[((0, 4), 1.0)], use_granular_parseval=False)
    report["branch_N_H04_eq_1_granular"] = run_bigraded_lp(even_light=False, extra_eqs=[((0, 4), 1.0)], use_granular_parseval=True)
    report["branch_E_even_light_lp"] = run_bigraded_lp(even_light=True, use_granular_parseval=False)
    report["branch_E_even_light_granular"] = run_bigraded_lp(even_light=True, use_granular_parseval=True)
    print("  Branch N (H_{0,4}=+1) LP feasible:", report["branch_N_H04_eq_1_lp"]["feasible"])
    if report["branch_N_H04_eq_1_granular"]["feasible"]:
        print("  Branch N Granular energy:", report["branch_N_H04_eq_1_granular"]["min_granular_energy"], "/ 16384")
    print("  Branch E (Light-Even) LP ranges:", report["branch_E_even_light_lp"]["layer_ranges"])
    print("  Branch E Granular energy:", report["branch_E_even_light_granular"]["min_granular_energy"], "/ 16384")

    # 3. Also test Branch E + antipodal corners H_{8,0} in {-1, +1}
    print("\n[3] Branch E split by F(1^8, 0) in {0, 1} (H_{8,0} in {+1, -1}):")
    report["branch_E_H80_pos1"] = run_bigraded_lp(even_light=True, extra_eqs=[((8, 0), 1.0)], use_granular_parseval=True)
    report["branch_E_H80_neg1"] = run_bigraded_lp(even_light=True, extra_eqs=[((8, 0), -1.0)], use_granular_parseval=True)
    print("  Branch E, F(1^8,0)=0 (H80=+1):", report["branch_E_H80_pos1"].get("min_granular_energy"), "feasible=", report["branch_E_H80_pos1"]["feasible"])
    print("  Branch E, F(1^8,0)=1 (H80=-1):", report["branch_E_H80_neg1"].get("min_granular_energy"), "feasible=", report["branch_E_H80_neg1"]["feasible"])

    # 4. Exact rational duals for H_{2,0} <= -6/7 and H_{1,1} <= -2/3
    print("\n[4] Exact Rational Duals for Forced Layer Bounds:")
    report["exact_duals"] = extract_exact_dual_H20_and_H11()
    for name, d in report["exact_duals"].items():
        print(f"  {name}: orth_err={d['exact_orth_errors']}, nnz={d['nnz']}, H_ub={d['exact_H_ub']}, L_ub={d['exact_L_ub']}")

    # 5. Symmetry-guided witness search across (2^8, 1^k) for k=1..5!
    print("\n[5] Symmetry-Guided Exact MILP Witness Search on (2^8, 1^k):")
    sym_tests = [
        (8, 5, "full", "full"),
        (8, 5, "2x4", "full"),
        (8, 5, "dihedral", "full"),
        (8, 5, "cyclic", "full"),
        (8, 5, "dihedral", "dihedral"),
        (8, 4, "dihedral", "full"),
        (8, 3, "dihedral", "full"),
        (8, 2, "dihedral", "full"),
        (8, 1, "dihedral", "full"),
    ]
    sym_results = []
    for nh, nl, hs, ls in sym_tests:
        r = test_symmetric_witness_milp(nh, nl, D=8, heavy_sym=hs, light_sym=ls, time_limit=10.0)
        sym_results.append(r)
        print(f"  (2^{nh}, 1^{nl}) [{hs} x {ls}] vars={r.get('n_vars')} -> status={r['status']} ({r.get('message', '')})")
    report["symmetric_milp_search"] = sym_results

    out_path = OUT_DIR / "tier8_d8_2x8_1x5_analysis.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
