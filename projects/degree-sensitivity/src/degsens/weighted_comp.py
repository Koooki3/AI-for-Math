"""Route A (P0): Weighted Boolean Composition Engine & Recursive Exponent Analyzer.

Given integer weights w = (w_0, ..., w_{m-1}) and weighted degree bound D,
searches for normalized outer Boolean functions F: {0,1}^m -> {0,1} with:
    F(0) = 0,  F(e_i) = 1 for all i in [m],
    mobius_coeff(F, S) = 0  for all S subseteq [m] with sum_{i in S} w_i > D.

Every found witness is independently verified in exact integer arithmetic via
`mri.certificates.verify_weighted_outer_witness` (M2_EXACT_CERTIFIED).
Any LP infeasibility can optionally be certified in exact `fractions.Fraction`
via Farkas duality (M2_EXACT_CERTIFIED); uncertified MILP infeasibility is
strictly tagged `SOLVER_REPORTED_INFEASIBLE` (M1_SOLVER_REPORTED).
"""
from __future__ import annotations

import math
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix

from mri.certificates import (
    WeightedOuterVerdict,
    beats_kushilevitz_exact,
    kushilevitz_rational_bracket_cert,
    mobius_transform_int,
    verify_exact_linear_dual_infeasibility,
    verify_weighted_outer_witness,
)

# Current verified best sensitivities s*(d) for normalized gadgets of degree <= d
# (updated 2026-12-10 with [Wei2026] (13,5) and [R2026] (22,7)):
KNOWN_BEST_SENS: dict[int, int] = {
    1: 1,
    2: 3,   # NAE_3
    3: 6,   # Kushilevitz
    4: 9,   # NAE_3 o NAE_3 (sharp)
    5: 13,  # [Wei2026] outerG9(NAE_3, NAE_3, 1^7)
    6: 18,  # K o NAE_3
    7: 22,  # [R2026] G8(K, K, NAE_3, NAE_3, 1^4)
    8: 27,  # NAE_3 o NAE_3 o NAE_3
    9: 36,  # K o K
}

# Verified upper bounds B_d <= U_d from [Wei2026] (2026-11-26)
KNOWN_UPPER_BOUNDS: dict[int, int] = {
    1: 1,
    2: 3,
    3: 6,
    4: 9,
    5: 14,
    6: 20,
    7: 28,
    8: 36,
    9: 46,
}


def r2026_outer_g8() -> tuple[list[int], tuple[int, ...], int]:
    """Return [R2026]'s 8-bit outer function yielding (22, 7) with weights (3,3,2,2,1,1,1,1)."""
    g_hex = 0x11180530F35FE7778111A355C533E7778111C533A355E7778111035F053F777E
    tt = [(g_hex >> i) & 1 for i in range(256)]
    return tt, (3, 3, 2, 2, 1, 1, 1, 1), 7


def load_wei_outer_g9(witnesses_lean_path: Path) -> tuple[list[int], tuple[int, ...], int]:
    """Parse [Wei2026]'s 9-bit `outerG9Tree` truth table from `Witnesses.lean`.

    `BoolTree.node lo hi` branches on `x 0` (MSB of leaf order = coordinate 0).
    We extract the 512 `true`/`false` leaves in order and convert from MSB-first
    index to standard LSB-first mask order (`bit i = coordinate i`).
    """
    import re

    text = witnesses_lean_path.read_text(encoding="utf-8")
    anchor = "def outerG9Tree : BoolTree 9 :="
    start = text.index(anchor)
    sub = text[start + len(anchor) :]
    # Stop at next top-level declaration
    m_end = re.search(r"\n(?:def |private |lemma |theorem |/--)", sub)
    body = sub[: m_end.start()] if m_end else sub
    raw_bits = [1 if tok == "true" else 0 for tok in re.findall(r"\b(?:true|false)\b", body)]
    if len(raw_bits) != 512:
        raise ValueError(f"Expected 512 bits for outerG9Tree, parsed {len(raw_bits)}")
    # Convert MSB-first index (bit 8 = x0, ..., bit 0 = x8) -> LSB-first mask (bit 0 = x0, ..., bit 8 = x8)
    tt = [0] * 512
    for msb_idx, val in enumerate(raw_bits):
        lsb_mask = 0
        for coord in range(9):
            if (msb_idx >> (8 - coord)) & 1:
                lsb_mask |= 1 << coord
        tt[lsb_mask] = val
    return tt, (2, 2, 1, 1, 1, 1, 1, 1, 1), 5


def maximal_monomials(truth_table: list[int], m: int) -> list[int]:
    """Return inclusion-maximal masks S with nonzero Mobius coefficient."""
    coeffs = mobius_transform_int(truth_table, m)
    nz = [mask for mask, c in enumerate(coeffs) if c != 0]
    # Sort descending by popcount so supersets come first
    nz.sort(key=lambda s: s.bit_count(), reverse=True)
    maximal: list[int] = []
    for s in nz:
        if not any((s & sup) == s for sup in maximal):
            maximal.append(s)
    return maximal


def exponent_for_weights(weights: np.ndarray, maximal_masks: list[int]) -> float:
    """Given positive weights w, compute unique alpha > 0 with sum_i (w_i / deg_w)^alpha = 1."""
    w = np.asarray(weights, dtype=np.float64)
    if np.any(w <= 0):
        return 0.0
    deg_w = 0.0
    for mask in maximal_masks:
        s = 0.0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            s += w[lsb.bit_length() - 1]
            tmp ^= lsb
        if s > deg_w:
            deg_w = s
    if deg_w <= 0.0:
        return 0.0
    r = w / deg_w
    if float(np.sum(r)) <= 1.0 + 1e-15:
        return 1.0
    # Monotone decreasing f(alpha) = sum r_i^alpha; solve f(alpha) = 1 by bisection
    lo, hi = 1.0, 2.5
    while float(np.sum(np.power(r, hi))) > 1.0 and hi < 10.0:
        hi *= 1.5
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if float(np.sum(np.power(r, mid))) > 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def optimize_recursive_weighted_exponent(
    truth_table: list[int],
    m: int,
    seed_weights: list[float] | None = None,
    restarts: int = 24,
) -> tuple[float, list[float]]:
    """Heuristic maximization of self-recursive weighted exponent alpha_wc(F) over w > 0.

    Returns (best_alpha, normalized_weights_with_deg_eq_1).
    """
    max_masks = maximal_monomials(truth_table, m)
    rng = np.random.default_rng(20261210)
    best_alpha = 0.0
    best_w = np.ones(m, dtype=np.float64)

    candidates: list[np.ndarray] = [np.ones(m, dtype=np.float64)]
    if seed_weights is not None:
        candidates.append(np.asarray(seed_weights, dtype=np.float64))
    for _ in range(restarts):
        candidates.append(rng.uniform(0.2, 3.0, size=m))

    for w0 in candidates:
        w = w0.copy()
        a = exponent_for_weights(w, max_masks)
        step = 0.25
        for _ in range(45):
            improved = False
            for i in range(m):
                for mult in (1.0 + step, 1.0 / (1.0 + step)):
                    w_try = w.copy()
                    w_try[i] *= mult
                    a_try = exponent_for_weights(w_try, max_masks)
                    if a_try > a + 1e-12:
                        w = w_try
                        a = a_try
                        improved = True
            if not improved:
                step *= 0.5
                if step < 1e-5:
                    break
        if a > best_alpha:
            best_alpha = a
            best_w = w

    # Normalize so deg_w(F) == 1
    deg_w = max(
        sum(best_w[i] for i in range(m) if (mask >> i) & 1)
        for mask in max_masks
    )
    return best_alpha, [float(x / deg_w) for x in best_w]


def best_discrete_gadget_substitution(
    truth_table: list[int],
    m: int,
    max_target_deg: int = 12,
    gadget_sens: dict[int, int] | None = None,
) -> list[dict[str, Any]]:
    """Find best discrete substitutions d_0..d_{m-1} in 1..9 into F up to degree max_target_deg."""
    gs = gadget_sens or KNOWN_BEST_SENS
    max_masks = maximal_monomials(truth_table, m)
    # Build constraints: for each mask S in max_masks, sum_{i in S} d_i <= D
    # Maximize sum_i s*(d_i) via small exact MILP over one-hot choices d_i in {1..max_d_in}
    d_choices = sorted(gs.keys())
    results: list[dict[str, Any]] = []
    for target_d in range(2, max_target_deg + 1):
        valid_d = [d for d in d_choices if d <= target_d]
        num_c = len(valid_d)
        nvars = m * num_c
        # Objective: maximize sum_{i, k} gs[valid_d[k]] * z_{i,k} -> minimize negative
        c = np.zeros(nvars, dtype=np.float64)
        for i in range(m):
            for k, dval in enumerate(valid_d):
                c[i * num_c + k] = -float(gs[dval])
        # Equality: sum_k z_{i,k} = 1 for each i
        a_eq = np.zeros((m, nvars), dtype=np.float64)
        for i in range(m):
            a_eq[i, i * num_c : (i + 1) * num_c] = 1.0
        # Inequality: for each S in max_masks, sum_{i in S} sum_k valid_d[k] * z_{i,k} <= target_d
        a_ub = np.zeros((len(max_masks), nvars), dtype=np.float64)
        for r, mask in enumerate(max_masks):
            for i in range(m):
                if (mask >> i) & 1:
                    for k, dval in enumerate(valid_d):
                        a_ub[r, i * num_c + k] = float(dval)
        res = milp(
            c=c,
            integrality=np.ones(nvars, dtype=int),
            bounds=Bounds(np.zeros(nvars), np.ones(nvars)),
            constraints=[
                LinearConstraint(a_eq, np.ones(m), np.ones(m)),
                LinearConstraint(a_ub, -np.inf * np.ones(len(max_masks)), target_d * np.ones(len(max_masks))),
            ],
            options={"time_limit": 2.0},
        )
        if res.success and res.x is not None:
            z = np.rint(res.x).astype(int).reshape(m, num_c)
            chosen_d = [valid_d[int(np.argmax(z[i]))] for i in range(m)]
            total_s = sum(gs[dval] for dval in chosen_d)
            actual_d = max(sum(chosen_d[i] for i in range(m) if (mask >> i) & 1) for mask in max_masks)
            if actual_d <= target_d:
                results.append(
                    {
                        "target_d": target_d,
                        "actual_d": actual_d,
                        "sensitivity": total_s,
                        "chosen_weights": chosen_d,
                        "exponent": math.log(total_s) / math.log(actual_d) if actual_d >= 2 else 0.0,
                        "beats_kushilevitz": beats_kushilevitz_exact(total_s, actual_d),
                        "beats_known_lb": total_s > gs.get(actual_d, 0),
                    }
                )
    return results


@dataclass
class WeightedSearchResult:
    weights: tuple[int, ...]
    max_wdeg: int
    composed_sens: int
    m: int
    symmetry_desc: str
    num_vars: int
    num_constraints: int
    status: str  # FOUND | LP_EXACT_INFEASIBLE | LP_SOLVER_INFEASIBLE | SOLVER_REPORTED_INFEASIBLE | TIME_LIMIT
    math_tier: str  # M2_EXACT_CERTIFIED | M1_SOLVER_REPORTED
    elapsed_sec: float
    verdict: WeightedOuterVerdict | None = None
    truth_table: list[int] | None = None
    beats_kushilevitz: bool = False
    rational_bracket: tuple[int, int] | None = None
    farkas_gap: str | None = None


def _compute_weight_orbits(m: int, generators: list[list[int]]) -> list[list[int]]:
    """Compute bitmask orbits on {0,1}^m under coordinate permutation generators."""
    n_states = 1 << m
    visited = bytearray(n_states)
    orbits: list[list[int]] = []
    if not generators:
        return [[x] for x in range(n_states)]
    for start in range(n_states):
        if visited[start]:
            continue
        comp = [start]
        visited[start] = 1
        head = 0
        while head < len(comp):
            cur = comp[head]
            head += 1
            for perm in generators:
                nxt = 0
                tmp = cur
                while tmp:
                    lsb = tmp & -tmp
                    bit = lsb.bit_length() - 1
                    nxt |= 1 << perm[bit]
                    tmp ^= lsb
                if not visited[nxt]:
                    visited[nxt] = 1
                    comp.append(nxt)
        comp.sort()
        orbits.append(comp)
    return orbits


def equal_weight_cyclic_generators(weights: tuple[int, ...], min_block_for_sym: int = 3) -> list[list[int]]:
    """Generate cyclic shift on each equal-weight block of size >= min_block_for_sym."""
    m = len(weights)
    by_w: dict[int, list[int]] = {}
    for idx, w in enumerate(weights):
        by_w.setdefault(w, []).append(idx)
    gens: list[list[int]] = []
    for indices in by_w.values():
        if len(indices) >= min_block_for_sym:
            perm = list(range(m))
            for k, idx in enumerate(indices):
                perm[idx] = indices[(k + 1) % len(indices)]
            gens.append(perm)
    return gens


def solve_weighted_outer_milp(
    weights: list[int] | tuple[int, ...],
    max_wdeg: int,
    *,
    time_limit_sec: float = 15.0,
    symmetry_generators: list[list[int]] | None = None,
    symmetry_desc: str = "NONE_FULL_SPACE",
    fixed_values: dict[int, int] | None = None,
    certify_lp_farkas: bool = False,
    gadget_sens: dict[int, int] | None = None,
) -> WeightedSearchResult:
    """Exact MILP (with optional LP Farkas pre-screen) for weighted-degree-<=D outer function F.

    Uses direct Mobius-vanishing equalities on binary truth-table variables y_T in {0, 1}:
        For every S with w(S) > max_wdeg:
            sum_{T subseteq S} (-1)^{|S| - |T|} y_T = 0.
    Boundary conditions: y_0 = 0, y_{e_i} = 1 for all i in [m].
    """
    t0 = time.perf_counter()
    w_tuple = tuple(int(w) for w in weights)
    m = len(w_tuple)
    gs = gadget_sens or KNOWN_BEST_SENS
    composed_s = sum(gs.get(w, w) for w in w_tuple)
    n_states = 1 << m

    # Precompute weighted degree of every mask
    mask_w = [0] * n_states
    for bit in range(m):
        wb = w_tuple[bit]
        step = 1 << bit
        for mask in range(step):
            mask_w[mask | step] = mask_w[mask] + wb

    gens = symmetry_generators or []
    orbits = _compute_weight_orbits(m, gens)
    mask_to_orb = [0] * n_states
    for oid, comp in enumerate(orbits):
        for x in comp:
            mask_to_orb[x] = oid

    # Determine fixed orbit values: y_0 = 0, y_{e_i} = 1, plus any user fixed_values
    orb_fixed: dict[int, int] = {mask_to_orb[0]: 0}
    for i in range(m):
        oid = mask_to_orb[1 << i]
        if oid in orb_fixed and orb_fixed[oid] != 1:
            raise ValueError("Symmetry mixes origin with unit vector")
        orb_fixed[oid] = 1
    if fixed_values:
        for mask, val in fixed_values.items():
            oid = mask_to_orb[mask]
            if oid in orb_fixed and orb_fixed[oid] != val:
                return WeightedSearchResult(
                    weights=w_tuple,
                    max_wdeg=max_wdeg,
                    composed_sens=composed_s,
                    m=m,
                    symmetry_desc=symmetry_desc,
                    num_vars=0,
                    num_constraints=0,
                    status="LP_EXACT_INFEASIBLE",
                    math_tier="M2_EXACT_CERTIFIED",
                    elapsed_sec=time.perf_counter() - t0,
                    farkas_gap="conflicting fixed values",
                )
            orb_fixed[oid] = int(val)

    free_orbs = [oid for oid in range(len(orbits)) if oid not in orb_fixed]
    orb_to_var = {oid: v for v, oid in enumerate(free_orbs)}
    nvars = len(free_orbs)

    # One Mobius-vanishing equality per orbit representative S with w(S) > max_wdeg
    # (when gens preserve weights, every mask in an orbit has the same weight).
    high_reps = [comp[0] for comp in orbits if mask_w[comp[0]] > max_wdeg]
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs_list: list[float] = []
    exact_rows: list[tuple[dict[int, int], int]] = []  # for optional Farkas check

    for s_mask in high_reps:
        s_pc = s_mask.bit_count()
        coeff_by_var: dict[int, int] = {}
        const_rhs = 0
        # Iterate over all submasks T subseteq S
        t = s_mask
        while True:
            sgn = 1 if ((s_pc - t.bit_count()) & 1) == 0 else -1
            oid = mask_to_orb[t]
            if oid in orb_fixed:
                const_rhs -= sgn * orb_fixed[oid]
            else:
                v = orb_to_var[oid]
                coeff_by_var[v] = coeff_by_var.get(v, 0) + sgn
            if t == 0:
                break
            t = (t - 1) & s_mask
        # Remove zero coefficients
        coeff_by_var = {v: c for v, c in coeff_by_var.items() if c != 0}
        if not coeff_by_var:
            if const_rhs != 0:
                return WeightedSearchResult(
                    weights=w_tuple,
                    max_wdeg=max_wdeg,
                    composed_sens=composed_s,
                    m=m,
                    symmetry_desc=symmetry_desc,
                    num_vars=nvars,
                    num_constraints=len(rhs_list) + 1,
                    status="LP_EXACT_INFEASIBLE",
                    math_tier="M2_EXACT_CERTIFIED",
                    elapsed_sec=time.perf_counter() - t0,
                    farkas_gap=f"0 = {const_rhs} at mask {s_mask}",
                )
            continue
        r_idx = len(rhs_list)
        for v, c in coeff_by_var.items():
            rows.append(r_idx)
            cols.append(v)
            vals.append(float(c))
        rhs_list.append(float(const_rhs))
        if certify_lp_farkas:
            exact_rows.append((coeff_by_var, const_rhs))

    nrows = len(rhs_list)
    if nvars == 0:
        # All variables fixed and all constraints satisfied!
        tt = [orb_fixed[mask_to_orb[x]] for x in range(n_states)]
        verdict = verify_weighted_outer_witness(tt, w_tuple, claimed_max_wdeg=max_wdeg)
        beats = beats_kushilevitz_exact(composed_s, max_wdeg) if verdict.valid else False
        br = kushilevitz_rational_bracket_cert(composed_s, max_wdeg) if beats else None
        return WeightedSearchResult(
            weights=w_tuple,
            max_wdeg=max_wdeg,
            composed_sens=composed_s,
            m=m,
            symmetry_desc=symmetry_desc,
            num_vars=0,
            num_constraints=nrows,
            status="FOUND" if verdict.valid else "SOLVER_REPORTED_INFEASIBLE",
            math_tier="M2_EXACT_CERTIFIED" if verdict.valid else "M1_SOLVER_REPORTED",
            elapsed_sec=time.perf_counter() - t0,
            verdict=verdict,
            truth_table=tt if verdict.valid else None,
            beats_kushilevitz=beats,
            rational_bracket=br,
        )

    a_eq = csc_matrix((vals, (rows, cols)), shape=(nrows, nvars))
    b_eq = np.array(rhs_list, dtype=np.float64)

    # Optional LP pre-screen (and exact Farkas certification if LP is infeasible!)
    if certify_lp_farkas and nrows > 0:
        lp_res = linprog(
            c=np.zeros(nvars, dtype=np.float64),
            A_eq=a_eq,
            b_eq=b_eq,
            bounds=(0.0, 1.0),
            method="highs",
        )
        if lp_res.status == 2:
            # Extract Farkas ray via auxiliary Phase-1 LP: min t s.t. A_eq x = b_eq, -t <= x <= 1+t
            # Wait: simpler direct Farkas LP:
            # Find y_eq, u >= 0 (upper bound dual), l >= 0 (lower bound dual) with
            # y_eq^T A_eq - l + u = 0,  y_eq^T b_eq + sum u <= -1  (equivalently, dual of feasible LP)
            # We compute it by solving: min sum_i s_i^+ + s_i^- s.t. A_eq x + s^+ - s^- = b_eq, 0 <= x <= 1.
            # Its dual eqlin.marginals gives y_eq directly!
            from scipy.sparse import eye, hstack

            a_p1 = hstack([a_eq, eye(nrows, format="csc"), -eye(nrows, format="csc")], format="csc")
            c_p1 = np.concatenate([np.zeros(nvars), np.ones(2 * nrows)])
            bnds_p1 = [(0.0, 1.0)] * nvars + [(0.0, None)] * (2 * nrows)
            p1 = linprog(c=c_p1, A_eq=a_p1, b_eq=b_eq, bounds=bnds_p1, method="highs")
            if p1.success and p1.fun > 1e-9 and p1.eqlin is not None and p1.eqlin.marginals is not None:
                # Dual of min c^T z s.t. A z = b is max y^T b s.t. y^T A <= c.
                # Verify -y_eq as Farkas ray (since verify_exact_linear_dual_infeasibility checks lhs_min > rhs)
                y_raw = p1.eqlin.marginals
                for sign in (1, -1):
                    y_frac = [Fraction(sign * float(val)).limit_denominator(10**6) for val in y_raw]
                    dense_a = []
                    dense_b = []
                    for row_dict, rhs_int in exact_rows:
                        r_vec = [Fraction(0)] * nvars
                        for v, c_int in row_dict.items():
                            r_vec[v] = Fraction(c_int)
                        dense_a.append(r_vec)
                        dense_b.append(Fraction(rhs_int))
                    ok, _, gap = verify_exact_linear_dual_infeasibility(
                        a_eq=dense_a,
                        b_eq=dense_b,
                        a_ub=[],
                        b_ub=[],
                        y_eq=y_frac,
                        y_ub=[],
                        var_lb=[Fraction(0)] * nvars,
                        var_ub=[Fraction(1)] * nvars,
                    )
                    if ok:
                        return WeightedSearchResult(
                            weights=w_tuple,
                            max_wdeg=max_wdeg,
                            composed_sens=composed_s,
                            m=m,
                            symmetry_desc=symmetry_desc,
                            num_vars=nvars,
                            num_constraints=nrows,
                            status="LP_EXACT_INFEASIBLE",
                            math_tier="M2_EXACT_CERTIFIED",
                            elapsed_sec=time.perf_counter() - t0,
                            farkas_gap=str(gap),
                        )
            return WeightedSearchResult(
                weights=w_tuple,
                max_wdeg=max_wdeg,
                composed_sens=composed_s,
                m=m,
                symmetry_desc=symmetry_desc,
                num_vars=nvars,
                num_constraints=nrows,
                status="LP_SOLVER_INFEASIBLE",
                math_tier="M1_SOLVER_REPORTED",
                elapsed_sec=time.perf_counter() - t0,
            )

    res = milp(
        c=np.zeros(nvars, dtype=np.float64),
        integrality=np.ones(nvars, dtype=int),
        bounds=Bounds(np.zeros(nvars), np.ones(nvars)),
        constraints=[LinearConstraint(a_eq, b_eq, b_eq)] if nrows > 0 else [],
        options={"time_limit": time_limit_sec},
    )
    elapsed = time.perf_counter() - t0

    if res.x is not None and res.status in (0, 1):
        x_int = np.rint(res.x).astype(int)
        tt = [0] * n_states
        for oid, comp in enumerate(orbits):
            val = orb_fixed[oid] if oid in orb_fixed else int(x_int[orb_to_var[oid]])
            for mask in comp:
                tt[mask] = val
        verdict = verify_weighted_outer_witness(tt, w_tuple, claimed_max_wdeg=max_wdeg)
        if verdict.valid and verdict.sensitivity_origin == m and tt[0] == 0:
            beats = beats_kushilevitz_exact(composed_s, max_wdeg)
            br = kushilevitz_rational_bracket_cert(composed_s, max_wdeg) if beats else None
            return WeightedSearchResult(
                weights=w_tuple,
                max_wdeg=max_wdeg,
                composed_sens=composed_s,
                m=m,
                symmetry_desc=symmetry_desc,
                num_vars=nvars,
                num_constraints=nrows,
                status="FOUND",
                math_tier="M2_EXACT_CERTIFIED",
                elapsed_sec=elapsed,
                verdict=verdict,
                truth_table=tt,
                beats_kushilevitz=beats,
                rational_bracket=br,
            )

    if res.status == 2:
        status_str = "SOLVER_REPORTED_INFEASIBLE"
    elif res.status == 1:
        status_str = "TIME_LIMIT"
    else:
        status_str = f"UNKNOWN_STATUS_{res.status}"

    return WeightedSearchResult(
        weights=w_tuple,
        max_wdeg=max_wdeg,
        composed_sens=composed_s,
        m=m,
        symmetry_desc=symmetry_desc,
        num_vars=nvars,
        num_constraints=nrows,
        status=status_str,
        math_tier="M1_SOLVER_REPORTED",
        elapsed_sec=elapsed,
    )


def enumerate_breakthrough_weight_profiles(
    target_d: int,
    *,
    min_m: int = 3,
    max_m: int = 10,
    min_sens: int | None = None,
    max_sens: int | None = None,
    gadget_sens: dict[int, int] | None = None,
) -> list[tuple[tuple[int, ...], int]]:
    """Enumerate sorted non-increasing integer weight tuples w (with w_i <= target_d - 1)
    achieving composed sensitivity >= min_sens (and <= max_sens if provided).
    """
    gs = gadget_sens or KNOWN_BEST_SENS
    allowed_w = sorted([w for w in gs if w < target_d], reverse=True)
    if min_sens is None:
        # Default: strictly exceed known lower bound for target_d (or Kushilevitz threshold)
        kush_thresh = int(math.floor(target_d ** (math.log(6.0) / math.log(3.0)))) + 1
        min_sens = min(gs.get(target_d, 0) + 1, kush_thresh)
    if max_sens is None:
        max_sens = KNOWN_UPPER_BOUNDS.get(target_d, 10**9)

    found: list[tuple[tuple[int, ...], int]] = []

    def _passes_restriction_bound(cur: list[int]) -> bool:
        # Exact theorem: restricting to coordinates with weight w_i > target_d / (r + 1)
        # forces unweighted degree <= r, so at most KNOWN_UPPER_BOUNDS[r] such coords can exist.
        for r, u_r in KNOWN_UPPER_BOUNDS.items():
            if r >= target_d:
                break
            cnt = sum(1 for x in cur if x * (r + 1) > target_d)
            if cnt > u_r:
                return False
        return True

    def dfs(start_idx: int, cur: list[int], cur_s: int) -> None:
        m = len(cur)
        # Exact necessary condition: if w_0 + w_1 > target_d, then Mobius coeff c_{0,1} = 0
        # forces F(e_0 + e_1) = F(e_0) + F(e_1) - F(0) = 2 not in {0, 1} -> impossible.
        if m >= 2 and cur[0] + cur[1] > target_d:
            return
        if not _passes_restriction_bound(cur):
            return
        if m >= min_m and min_sens <= cur_s <= max_sens:
            found.append((tuple(cur), cur_s))
        if m == max_m:
            return
        rem_slots = max_m - m
        for idx in range(start_idx, len(allowed_w)):
            w = allowed_w[idx]
            sw = gs[w]
            if cur_s + sw > max_sens:
                continue
            if cur_s + sw * rem_slots < min_sens:
                break
            cur.append(w)
            dfs(idx, cur, cur_s + sw)
            cur.pop()

    dfs(0, [], 0)
    # Sort by: (beats Kushilevitz desc, smaller m asc, higher sensitivity desc)
    found.sort(key=lambda item: (not beats_kushilevitz_exact(item[1], target_d), len(item[0]), -item[1], item[0]))
    return found
