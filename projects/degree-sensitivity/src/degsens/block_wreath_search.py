"""Block-Wreath Tensor-Compressed Exact MILP Search for Boolean (n, d) witnesses.

Searches for Boolean functions f: {0,1}^n -> {0,1} invariant under:
    (G wr S_k) x K
acting on k identical blocks of size b (with inner group G <= S_b, permuted by S_k)
plus an optional extra block of size m (with group K <= S_m), so n = k*b + m.

Crucially, this NEVER enumerates 2^n! All evaluations and exact integer verifications
occur directly on the compressed orbit tensor space, enabling exact search and exact
integer certification even for n = 24, 30, 37 (where 2^n > 10^11)!
"""
from __future__ import annotations

import itertools
import time
from dataclasses import dataclass
from typing import Sequence

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

from degsens.group_search import compute_mask_orbits
from mri.certificates import beats_kushilevitz_exact, sha256_obj, verify_boolean_witness


@dataclass(frozen=True)
class BlockOrbitModel:
    size: int
    orbits: list[list[int]]
    weights: list[int]
    eval_matrix: list[list[int]]  # E[u][v] = #{S in orbit v : S subseteq rep(u)}


def build_block_model(size: int, generators: Sequence[tuple[int, ...]]) -> BlockOrbitModel:
    """Compute single-block G-orbits and exact integer evaluation matrix E_G."""
    if size == 0:
        return BlockOrbitModel(size=0, orbits=[[0]], weights=[0], eval_matrix=[[1]])
    if not generators:
        generators = [tuple(range(size))]
    _, orbits = compute_mask_orbits(size, generators)
    weights = [orb[0].bit_count() for orb in orbits]
    m = len(orbits)
    mat = [[0] * m for _ in range(m)]
    for u in range(m):
        rep = orbits[u][0]
        wu = weights[u]
        for v in range(m):
            if weights[v] > wu:
                continue
            cnt = 0
            for sm in orbits[v]:
                if (sm & rep) == sm:
                    cnt += 1
            mat[u][v] = cnt
    return BlockOrbitModel(size=size, orbits=orbits, weights=weights, eval_matrix=mat)


def _distinct_perms(tup: tuple[int, ...]) -> list[tuple[int, ...]]:
    return sorted(set(itertools.permutations(tup)))


@dataclass(frozen=True)
class WreathSearchResult:
    label: str
    n: int
    d: int
    num_states: int
    num_monomial_orbits: int
    status: str  # "FOUND_EXACT_VERIFIED", "INFEASIBLE", "TIMEOUT", "VERIFICATION_FAILED"
    elapsed_sec: float
    beats_kushilevitz: bool = False
    exponent: float = 0.0
    cert_sha256: str | None = None
    monomial_coeffs: dict[str, int] | None = None
    state_values: list[int] | None = None


def search_wreath_witness(
    *,
    label: str,
    block_size: int,
    block_gens: Sequence[tuple[int, ...]],
    num_blocks: int,
    extra_size: int,
    extra_gens: Sequence[tuple[int, ...]],
    d: int,
    time_limit_sec: float = 30.0,
) -> WreathSearchResult:
    """Exact MILP search in (G wr S_k) x K orbit space without enumerating 2^n."""
    t0 = time.perf_counter()
    n = block_size * num_blocks + extra_size
    bm = build_block_model(block_size, block_gens)
    em = build_block_model(extra_size, extra_gens)

    # All states: sorted k-tuple of block orbit IDs + extra orbit ID
    block_states = list(itertools.combinations_with_replacement(range(len(bm.orbits)), num_blocks))
    extra_states = list(range(len(em.orbits)))
    states: list[tuple[tuple[int, ...], int]] = []
    state_weights: list[int] = []
    for bs in block_states:
        bw = sum(bm.weights[u] for u in bs)
        for es in extra_states:
            states.append((bs, es))
            state_weights.append(bw + em.weights[es])

    # Monomial orbits: weight 2..d (since w=0 => c=0, w=1 => c=1 forced by f(0)=0, f(e_i)=1!)
    mon_orbits: list[tuple[tuple[int, ...], int, int, list[tuple[int, ...]]]] = []
    for bv in block_states:
        bw = sum(bm.weights[v] for v in bv)
        if bw > d:
            continue
        perms = _distinct_perms(bv)
        for ev in extra_states:
            tw = bw + em.weights[ev]
            if 2 <= tw <= d:
                mon_orbits.append((bv, ev, tw, perms))

    # Value states with weight >= 2 (weight 0 fixed to 0, weight 1 fixed to 1)
    val_indices = [idx for idx, w in enumerate(state_weights) if w >= 2]
    num_c = len(mon_orbits)
    num_y = len(val_indices)
    total_vars = num_c + num_y

    # Build exact integer evaluation matrix A[state_row, mon_col]
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    exact_rows: list[list[tuple[int, int]]] = [[] for _ in range(num_y)]
    rhs = np.zeros(num_y, dtype=np.float64)

    e_b = bm.eval_matrix
    e_e = em.eval_matrix

    for r_idx, s_idx in enumerate(val_indices):
        bs, es = states[s_idx]
        w_s = state_weights[s_idx]
        rhs[r_idx] = -float(w_s)
        rows.append(r_idx)
        cols.append(num_c + r_idx)
        vals.append(-1.0)
        for j, (_, ev, mw, perms) in enumerate(mon_orbits):
            if mw > w_s:
                continue
            ev_val = e_e[es][ev]
            if ev_val == 0:
                continue
            acc = 0
            for pv in perms:
                prod = 1
                for r_b in range(num_blocks):
                    cell = e_b[bs[r_b]][pv[r_b]]
                    if cell == 0:
                        prod = 0
                        break
                    prod *= cell
                acc += prod
            if acc:
                total_coeff = acc * ev_val
                exact_rows[r_idx].append((j, total_coeff))
                rows.append(r_idx)
                cols.append(j)
                vals.append(float(total_coeff))

    a_eq = csc_matrix((vals, (rows, cols)), shape=(num_y, total_vars))
    lb = np.empty(total_vars, dtype=np.float64)
    ub = np.empty(total_vars, dtype=np.float64)
    for j, (_, _, mw, _) in enumerate(mon_orbits):
        bnd = float(1 << mw)
        lb[j] = -bnd
        ub[j] = bnd
    lb[num_c:] = 0.0
    ub[num_c:] = 1.0

    res = milp(
        c=np.zeros(total_vars, dtype=np.float64),
        integrality=np.ones(total_vars, dtype=int),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(a_eq, rhs, rhs),
        options={"time_limit": time_limit_sec},
    )
    elapsed = time.perf_counter() - t0

    if res.success and res.x is not None:
        x_int = [int(round(float(v))) for v in res.x]
        c_int = x_int[:num_c]
        y_int = x_int[num_c:]

        # EXACT ZERO-FLOATING-POINT INTEGER VERIFICATION OVER ALL ORBITS OF {0,1}^n!
        ok_exact = True
        for r_idx, s_idx in enumerate(val_indices):
            w_s = state_weights[s_idx]
            poly_val = w_s + sum(coeff * c_int[j] for j, coeff in exact_rows[r_idx])
            if poly_val not in (0, 1) or poly_val != y_int[r_idx]:
                ok_exact = False
                break

        # Cross-check full 2^n truth table via independent verify_boolean_witness when n <= 16
        if ok_exact and n <= 16:
            # Build lookup from (block_mask_orbits_sorted, extra_orbit) -> y
            b_oid, _ = compute_mask_orbits(block_size, block_gens if block_gens else [tuple(range(block_size))])
            e_oid = [0] if extra_size == 0 else compute_mask_orbits(
                extra_size, extra_gens if extra_gens else [tuple(range(extra_size))]
            )[0]
            state_map: dict[tuple[tuple[int, ...], int], int] = {}
            for idx, st in enumerate(states):
                w = state_weights[idx]
                if w == 0:
                    state_map[st] = 0
                elif w == 1:
                    state_map[st] = 1
            for r_idx, s_idx in enumerate(val_indices):
                state_map[states[s_idx]] = y_int[r_idx]
            tt = [0] * (1 << n)
            b_mask = (1 << block_size) - 1
            e_mask = (1 << extra_size) - 1
            for x in range(1 << n):
                tmp = x
                bs_list = []
                for _ in range(num_blocks):
                    bs_list.append(b_oid[tmp & b_mask])
                    tmp >>= block_size
                bs_list.sort()
                es = e_oid[tmp & e_mask] if extra_size > 0 else 0
                tt[x] = state_map[(tuple(bs_list), es)]
            v_ind = verify_boolean_witness(tt, n, claimed_max_degree=d)
            if not v_ind.valid or v_ind.sensitivity_origin != n:
                ok_exact = False

        if not ok_exact:
            return WreathSearchResult(
                label=label,
                n=n,
                d=d,
                num_states=len(states),
                num_monomial_orbits=num_c,
                status="VERIFICATION_FAILED",
                elapsed_sec=elapsed,
            )

        import math

        exp = math.log(n) / math.log(d) if d >= 2 else 0.0
        beats = beats_kushilevitz_exact(n, d)
        mon_dict = {
            f"{mon_orbits[j][0]}|{mon_orbits[j][1]}": c_int[j]
            for j in range(num_c)
            if c_int[j] != 0
        }
        cert_hash = sha256_obj({"label": label, "n": n, "d": d, "monomial_coeffs": mon_dict})
        return WreathSearchResult(
            label=label,
            n=n,
            d=d,
            num_states=len(states),
            num_monomial_orbits=num_c,
            status="FOUND_EXACT_VERIFIED",
            elapsed_sec=elapsed,
            beats_kushilevitz=beats,
            exponent=exp,
            cert_sha256=cert_hash,
            monomial_coeffs=mon_dict,
            state_values=y_int,
        )

    status = "INFEASIBLE" if res.status == 2 else f"TIMEOUT_OR_STATUS_{res.status}"
    return WreathSearchResult(
        label=label,
        n=n,
        d=d,
        num_states=len(states),
        num_monomial_orbits=num_c,
        status=status,
        elapsed_sec=elapsed,
    )
