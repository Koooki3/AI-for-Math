"""Group-invariant (orbit-compressed) exact MILP search for Boolean (n, d) witnesses.

Given a permutation group G <= S_n acting on coordinates {0, ..., n-1}:
  - Any G-invariant Boolean function f: {0,1}^n -> {0,1} is constant on G-orbits of {0,1}^n.
  - Its multilinear polynomial f(x) = sum_{S: |S|<=d} c_S prod_{i in S} x_i has c_S constant
    on G-orbits of subsets of size <= d, and c_S in Z.
  - Evaluating f(x) in {0, 1} on ONE representative per G-orbit of {0,1}^n is both necessary
    and sufficient for Booleanity everywhere on {0,1}^n.
  - Fixing f(0^n) = 0 and f(e_i) = 1 for all i forces c_empty = 0 and c_{i} = 1.

This compresses 2^n variables to (# orbits of size 2..d), enabling exact MILP discovery
(or exact impossibility proofs for that symmetry group) via HiGHS.
"""
from __future__ import annotations

import itertools
import time
from dataclasses import dataclass
from typing import Sequence

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

from mri.certificates import BooleanWitnessVerdict, verify_boolean_witness


def generate_group(n: int, generators: Sequence[Sequence[int]], max_size: int = 20000) -> list[tuple[int, ...]]:
    """Generate subgroup of S_n from permutation generators (0-indexed tuples)."""
    ident = tuple(range(n))
    seen: set[tuple[int, ...]] = {ident}
    queue: list[tuple[int, ...]] = [ident]
    gens = [tuple(g) for g in generators]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = tuple(cur[g[i]] for i in range(n))
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
                if len(seen) > max_size:
                    raise ValueError(f"Group size exceeded max_size={max_size}")
    return sorted(seen)


def permute_mask(mask: int, perm: tuple[int, ...]) -> int:
    """Apply coordinate permutation perm to bitmask: bit i moves to bit perm[i]."""
    out = 0
    m = mask
    while m:
        lsb = m & -m
        bit = lsb.bit_length() - 1
        out |= 1 << perm[bit]
        m ^= lsb
    return out


def compute_mask_orbits(n: int, generators: Sequence[tuple[int, ...]]) -> tuple[list[int], list[list[int]]]:
    """Partition 0..(2^n - 1) into G-orbits using generator BFS (O(|gens| * 2^n)).

    Accepts either a small list of generators (preferred, much faster) or the full group.
    Returns (orbit_id_of_mask, list_of_orbit_masks).
    """
    total = 1 << n
    orbit_id = [-1] * total
    orbits: list[list[int]] = []
    gens = list(generators)
    for m in range(total):
        if orbit_id[m] != -1:
            continue
        oid = len(orbits)
        orbit_id[m] = oid
        orb = [m]
        head = 0
        while head < len(orb):
            cur = orb[head]
            head += 1
            for g in gens:
                pm = permute_mask(cur, g)
                if orbit_id[pm] == -1:
                    orbit_id[pm] = oid
                    orb.append(pm)
        orb.sort()
        orbits.append(orb)
    return orbit_id, orbits


@dataclass(frozen=True)
class GroupSearchResult:
    group_name: str
    group_order: int
    n: int
    d: int
    num_value_orbits: int
    num_monomial_orbits: int
    status: str  # "FOUND", "INFEASIBLE", "TIMEOUT_OR_UNKNOWN"
    elapsed_sec: float
    verdict: BooleanWitnessVerdict | None = None
    truth_table: list[int] | None = None
    orbit_poly_coeffs: dict[int, int] | None = None


def search_group_invariant_witness(
    n: int,
    d: int,
    generators: Sequence[tuple[int, ...]],
    group_name: str,
    *,
    group_order: int | None = None,
    time_limit_sec: float = 30.0,
    layer_count_bounds: dict[int, tuple[int, int]] | None = None,
) -> GroupSearchResult:
    """Exact MILP search for a G-invariant Boolean witness (n, d) with f(0)=0, f(e_i)=1."""
    t0 = time.perf_counter()
    _, orbits = compute_mask_orbits(n, generators)
    g_order = group_order if group_order is not None else len(generators)

    # Identify monomial orbits (weight 2..d) and value orbits (weight >= 2)
    # Note: weight 0 has y=0, weight 1 orbits all have y=1 (since f(e_i)=1 for all i).
    mon_orbits: list[tuple[int, list[int]]] = []  # (weight, list of masks in orbit)
    val_orbits: list[tuple[int, int, int]] = []  # (orbit_idx, rep_mask, orbit_size)
    for oid, masks in enumerate(orbits):
        w = masks[0].bit_count()
        if 2 <= w <= d:
            mon_orbits.append((w, masks))
        if w >= 2:
            val_orbits.append((oid, masks[0], len(masks)))

    num_c = len(mon_orbits)
    num_y = len(val_orbits)
    total_vars = num_c + num_y

    # Build sparse equality matrix: for each value orbit row r (with rep x):
    #   sum_{j=0}^{num_c-1} (# masks S in mon_orbit j with S subseteq x) * c_j - y_r = -|x|
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs = np.zeros(num_y, dtype=np.float64)

    for r_idx, (_, rep, _) in enumerate(val_orbits):
        w_rep = rep.bit_count()
        rhs[r_idx] = -float(w_rep)
        # y_r term
        rows.append(r_idx)
        cols.append(num_c + r_idx)
        vals.append(-1.0)
        # c_j terms: only mon_orbits with weight <= w_rep can be subsets of rep
        for j, (mw, m_masks) in enumerate(mon_orbits):
            if mw > w_rep:
                continue
            cnt = 0
            for sm in m_masks:
                if (sm & rep) == sm:
                    cnt += 1
            if cnt:
                rows.append(r_idx)
                cols.append(j)
                vals.append(float(cnt))

    a_eq = csc_matrix((vals, (rows, cols)), shape=(num_y, total_vars))

    constraints = [LinearConstraint(a_eq, rhs, rhs)]

    # Optional layer count bounds from dual LP/Terwilliger analysis:
    # For weight k >= 2: lb <= sum_{val_orbits of weight k} |orbit| * y_r <= ub
    if layer_count_bounds:
        lb_rows: list[int] = []
        lb_cols: list[int] = []
        lb_vals: list[float] = []
        lb_lo: list[float] = []
        lb_hi: list[float] = []
        by_weight: dict[int, list[tuple[int, int]]] = {}
        for r_idx, (_, rep, osize) in enumerate(val_orbits):
            by_weight.setdefault(rep.bit_count(), []).append((r_idx, osize))
        r_cnt = 0
        for w, (lo, hi) in sorted(layer_count_bounds.items()):
            if w < 2 or w not in by_weight:
                continue
            for r_idx, osize in by_weight[w]:
                lb_rows.append(r_cnt)
                lb_cols.append(num_c + r_idx)
                lb_vals.append(float(osize))
            lb_lo.append(float(lo))
            lb_hi.append(float(hi))
            r_cnt += 1
        if r_cnt > 0:
            a_lay = csc_matrix((lb_vals, (lb_rows, lb_cols)), shape=(r_cnt, total_vars))
            constraints.append(LinearConstraint(a_lay, np.array(lb_lo), np.array(lb_hi)))

    # Tight safe bounds on integer monomial coefficients: |c_S| <= 2^{|S|} (trivial from Mobius inversion)
    lb = np.empty(total_vars, dtype=np.float64)
    ub = np.empty(total_vars, dtype=np.float64)
    for j, (mw, _) in enumerate(mon_orbits):
        bound_val = float(1 << mw)
        lb[j] = -bound_val
        ub[j] = bound_val
    lb[num_c:] = 0.0
    ub[num_c:] = 1.0

    integrality = np.ones(total_vars, dtype=int)
    res = milp(
        c=np.zeros(total_vars, dtype=np.float64),
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=constraints,
        options={"time_limit": time_limit_sec},
    )
    elapsed = time.perf_counter() - t0

    if res.success and res.x is not None:
        x_sol = np.rint(res.x).astype(int)
        # Reconstruct full truth table and verify independently with ZERO floating point!
        tt = [0] * (1 << n)
        for i in range(n):
            tt[1 << i] = 1
        for r_idx, (oid, _, _) in enumerate(val_orbits):
            yv = int(x_sol[num_c + r_idx])
            for m in orbits[oid]:
                tt[m] = yv
        verdict = verify_boolean_witness(tt, n, claimed_max_degree=d)
        if not verdict.valid or verdict.sensitivity_origin != n:
            return GroupSearchResult(
                group_name=group_name,
                group_order=g_order,
                n=n,
                d=d,
                num_value_orbits=len(orbits),
                num_monomial_orbits=num_c,
                status="VERIFICATION_FAILED",
                elapsed_sec=elapsed,
                verdict=verdict,
            )
        poly_map = {mon_orbits[j][1][0]: int(x_sol[j]) for j in range(num_c) if int(x_sol[j]) != 0}
        return GroupSearchResult(
            group_name=group_name,
            group_order=g_order,
            n=n,
            d=d,
            num_value_orbits=len(orbits),
            num_monomial_orbits=num_c,
            status="FOUND",
            elapsed_sec=elapsed,
            verdict=verdict,
            truth_table=tt,
            orbit_poly_coeffs=poly_map,
        )

    # SciPy milp / HiGHS status codes:
    # 0 = optimal, 1 = iteration/time limit, 2 = infeasible, 3 = unbounded.
    # NOTE: Without an independent branch-and-bound / VIPR certificate, HiGHS infeasibility
    # is strictly M1_SOLVER_REPORTED (never an M2/M3 mathematical proof).
    if res.status == 2:
        status_str = "SOLVER_REPORTED_INFEASIBLE"
    elif res.status == 1:
        status_str = "TIME_LIMIT"
    elif res.status == 3:
        status_str = "UNBOUNDED"
    else:
        status_str = f"UNKNOWN_STATUS_{res.status}"
    return GroupSearchResult(
        group_name=group_name,
        group_order=g_order,
        n=n,
        d=d,
        num_value_orbits=len(orbits),
        num_monomial_orbits=num_c,
        status=status_str,
        elapsed_sec=elapsed,
    )


def cyclic_group(n: int) -> list[tuple[int, ...]]:
    gen = tuple((i + 1) % n for i in range(n))
    return generate_group(n, [gen])


def dihedral_group(n: int) -> list[tuple[int, ...]]:
    rot = tuple((i + 1) % n for i in range(n))
    ref = tuple((n - 1 - i) % n for i in range(n))
    return generate_group(n, [rot, ref])


def psl2_mod_p_on_proj_line(p: int) -> list[tuple[int, ...]]:
    """PSL(2, p) acting 2-transitively (actually 3-transitive for PGL) on P^1(F_p) of size p+1."""
    # Point p represents infinity; 0..p-1 represent F_p
    inf = p
    gens: list[tuple[int, ...]] = []
    # x -> x + 1
    gens.append(tuple((x + 1) % p if x < p else inf for x in range(p + 1)))
    # x -> -1 / x
    inv_map = []
    for x in range(p + 1):
        if x == inf:
            inv_map.append(0)
        elif x == 0:
            inv_map.append(inf)
        else:
            inv_map.append((-pow(x, -1, p)) % p)
    gens.append(tuple(inv_map))
    return generate_group(p + 1, gens)


def agl1_mod_p(p: int) -> list[tuple[int, ...]]:
    """AGL(1, p) = {x -> a x + b mod p : a != 0}, 2-transitive of order p(p-1) on p points."""
    # Find primitive root mod p
    g = 2
    while len({pow(g, k, p) for k in range(1, p)}) < p - 1:
        g += 1
    trans = tuple((x + 1) % p for x in range(p))
    scale = tuple((g * x) % p for x in range(p))
    return generate_group(p, [trans, scale])


def wreath_product_blocks(block_size: int, num_blocks: int, inner_gens: Sequence[Sequence[int]], outer_gens: Sequence[Sequence[int]]) -> list[tuple[int, ...]]:
    """Direct/wreath-like group acting on num_blocks blocks of size block_size."""
    n = block_size * num_blocks
    gens: list[tuple[int, ...]] = []
    # Inner action on block 0 (coupled with outer transitivity generates full wreath product)
    for g in inner_gens:
        p = list(range(n))
        for i in range(block_size):
            p[i] = g[i]
        gens.append(tuple(p))
    # Outer action permuting blocks rigidly
    for og in outer_gens:
        p = [0] * n
        for b in range(num_blocks):
            nb = og[b]
            for i in range(block_size):
                p[b * block_size + i] = nb * block_size + i
        gens.append(tuple(p))
    return generate_group(n, gens)


def product_action_group(g1: Sequence[tuple[int, ...]], n1: int, g2: Sequence[tuple[int, ...]], n2: int) -> list[tuple[int, ...]]:
    """Direct product G1 x G2 acting on n1 * n2 grid points (i, j) -> i*n2 + j."""
    out: list[tuple[int, ...]] = []
    for p1, p2 in itertools.product(g1, g2):
        perm = [0] * (n1 * n2)
        for i in range(n1):
            for j in range(n2):
                perm[i * n2 + j] = p1[i] * n2 + p2[j]
        out.append(tuple(perm))
    return out
