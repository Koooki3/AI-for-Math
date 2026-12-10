"""Tier-3 Exact Cubic-Derivative Fourier Solver & Certifier for w = (2, 1^11), D = 5.

Formulates the necessary cubic difference polynomial Delta = F1 - F0 : {0,1}^11 -> {-1, 0, 1}
of degree <= 3 derived from the unique coupled (F0, F1) layer profile:
  S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
  S1 = [1, 11, 27,  15,  13, 141, 321, 317, 150, 28, 0, 0]

Exact parameterization:
  Delta(y) = 1 - sum_i y_i + sum_{i<j} (1 - a_{ij}) y_i y_j - sum_{i<j<k} u_{ijk} y_i y_j y_k
where:
  - a_{ij} = -Delta(e_i + e_j) in {0, 1}, sum a_{ij} = 28
  - b_{ij} =  Delta(1 - e_i - e_j) in {0, 1}, sum b_{ij} = 28
  - deg_a(i) = deg_b(i) = r_i for all i in {0..10}
  - sum_{k != i,j} u_{ijk} = 2 - a_{ij} - b_{ij} for all i < j
  - Parseval energy: sum_i (r_i - 6)^2 + |E_a Delta E_b| + sum_{i<j<k} u_{ijk}^2 = |supp(Delta)| / 32 <= 44
  - Boundedness: -1 <= Delta(y) <= 1 for all y in {0,1}^11 (and exact layer-wise supp bounds).

Runs:
  1. Exact verification of the polynomial identities on random/synthetic tests.
  2. HiGHS LP relaxation + MILP check (fast diagnostic).
  3. Exact native .opb export for RoundingSat + VeriPB 3.0.2 M2 certification.
"""

from __future__ import annotations

import argparse
import itertools
import json
import pathlib
import time
from math import comb

import numpy as np

N = 11
S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
S1 = [1, 11, 27, 15, 13, 141, 321, 317, 150, 28, 0, 0]

PAIRS = list(itertools.combinations(range(N), 2))
PAIR_IDX = {p: idx for idx, p in enumerate(PAIRS)}
TRIPLES = list(itertools.combinations(range(N), 3))
TRIPLE_IDX = {t: idx for idx, t in enumerate(TRIPLES)}


def check_identities_sanity() -> dict:
    """Verify exact layer bounds and energy budget."""
    layer_info = []
    lb_supp = 0
    ub_supp = 0
    for k in range(N + 1):
        c = comb(N, k)
        d = S1[k] - S0[k]
        # p_k = #{Delta = +1}, n_k = #{Delta = -1}, p_k - n_k = d
        # p_k <= min(S1[k], c - S0[k]), n_k <= min(S0[k], c - S1[k])
        p_max = min(S1[k], c - S0[k])
        n_max = min(S0[k], c - S1[k])
        # Since p_k - n_k = d:
        p_hi = min(p_max, n_max + d)
        n_hi = min(n_max, p_max - d)
        p_lo = max(0, d)
        n_lo = max(0, -d)
        lo = p_lo + n_lo
        hi = p_hi + n_hi
        lb_supp += lo
        ub_supp += hi
        layer_info.append({
            "k": k, "C": c, "S0": S0[k], "S1": S1[k], "D": d,
            "p_range": [p_lo, p_hi], "n_range": [n_lo, n_hi],
            "supp_range": [lo, hi],
        })
    return {
        "lb_supp": lb_supp,
        "ub_supp": ub_supp,
        "energy_lb": (lb_supp + 31) // 32,
        "energy_ub": ub_supp // 32,
        "layers": layer_info,
    }


def solve_with_highs(time_limit: float = 120.0, symmetry_break: bool = True) -> dict:
    """Build exact MILP for Delta = F1 - F0 and solve with SciPy/HiGHS."""
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix

    t0 = time.perf_counter()

    # Variables:
    # 0..54:    a_{ij} in {0, 1}
    # 55..109:  b_{ij} in {0, 1}
    # 110..164: d_{ij} = |a_{ij} - b_{ij}| in {0, 1}
    # 165..329: u_{ijk} in {-3, -2, -1, 0, 1, 2}  (exact from Layer 3: Delta = 1 - e_a - u in {-1,0,1})
    # For exact quadratic energy on u_{ijk} in {-3,-2,-1,0,1,2}, introduce binary indicators
    # z_{t, v} for v in {-3,-2,-1,1,2} (5 binary vars per triple => 825 binary vars):
    #   sum_v z_{t,v} <= 1, u_t = sum_v v * z_{t,v}, u_t^2 = sum_v v^2 * z_{t,v}.
    # For r_i in {0..10}: r_i = sum_{j != i} a_{ij}. Introduce binary indicators w_{i, val}
    # for val in {0..10} (11*11 = 121 binary vars):
    #   sum_val w_{i,val} = 1, r_i = sum_val val * w_{i,val}, (r_i - 6)^2 = sum_val (val - 6)^2 * w_{i,val}.
    U_VALS = [-3, -2, -1, 1, 2]
    n_a = len(PAIRS)       # 55
    n_b = len(PAIRS)       # 55
    n_d = len(PAIRS)       # 55
    n_u = len(TRIPLES)     # 165
    n_z = n_u * len(U_VALS)  # 825
    n_w = N * N            # 121

    off_a = 0
    off_b = off_a + n_a
    off_d = off_b + n_b
    off_u = off_d + n_d
    off_z = off_u + n_u
    off_w = off_z + n_z
    n_vars = off_w + n_w

    lb = np.zeros(n_vars, dtype=float)
    ub = np.ones(n_vars, dtype=float)
    integrality = np.ones(n_vars, dtype=int)

    lb[off_u:off_u + n_u] = -3.0
    ub[off_u:off_u + n_u] = 2.0

    rows_A = []
    rows_lo = []
    rows_hi = []

    def add_row(entries: dict[int, float], lo: float, hi: float):
        rows_A.append(entries)
        rows_lo.append(lo)
        rows_hi.append(hi)

    # 1. sum a_{ij} = 28, sum b_{ij} = 28
    add_row({off_a + i: 1.0 for i in range(n_a)}, 28.0, 28.0)
    add_row({off_b + i: 1.0 for i in range(n_b)}, 28.0, 28.0)

    # 2. Same degree r_i: sum_{j != i} a_{ij} = sum_{j != i} b_{ij} = sum_val val * w_{i,val}
    for i in range(N):
        inc = [PAIR_IDX[(min(i, j), max(i, j))] for j in range(N) if j != i]
        # deg_a(i) - deg_b(i) = 0
        row_eq = {}
        for p in inc:
            row_eq[off_a + p] = 1.0
            row_eq[off_b + p] = -1.0
        add_row(row_eq, 0.0, 0.0)
        # sum_val w_{i,val} = 1
        add_row({off_w + i * N + val: 1.0 for val in range(N)}, 1.0, 1.0)
        # deg_a(i) - sum_val val * w_{i,val} = 0
        row_deg = {off_a + p: 1.0 for p in inc}
        for val in range(N):
            row_deg[off_w + i * N + val] = -float(val)
        add_row(row_deg, 0.0, 0.0)

    # Optional symmetry breaking on vertex ordering: r_0 >= r_1 >= ... >= r_10
    if symmetry_break:
        for i in range(N - 1):
            row_sb = {}
            for val in range(N):
                row_sb[off_w + i * N + val] = float(val)
                row_sb[off_w + (i + 1) * N + val] = -float(val)
            add_row(row_sb, 0.0, np.inf)

    # 3. d_{ij} = |a_{ij} - b_{ij}| (d >= a - b, d >= b - a)
    for p in range(n_a):
        add_row({off_d + p: 1.0, off_a + p: -1.0, off_b + p: 1.0}, 0.0, np.inf)
        add_row({off_d + p: 1.0, off_a + p: 1.0, off_b + p: -1.0}, 0.0, np.inf)

    # 4. Pair-triple Fourier incidence: sum_{k != i,j} u_{ijk} + a_{ij} + b_{ij} = 2
    for p_idx, (i, j) in enumerate(PAIRS):
        row = {off_a + p_idx: 1.0, off_b + p_idx: 1.0}
        for k in range(N):
            if k != i and k != j:
                t = tuple(sorted((i, j, k)))
                row[off_u + TRIPLE_IDX[t]] = 1.0
        add_row(row, 2.0, 2.0)

    # 5. z_{t,v} encoding of u_t and u_t^2
    for t_idx in range(n_u):
        add_row({off_z + t_idx * len(U_VALS) + vi: 1.0 for vi in range(len(U_VALS))}, 0.0, 1.0)
        row_u = {off_u + t_idx: 1.0}
        for vi, v in enumerate(U_VALS):
            row_u[off_z + t_idx * len(U_VALS) + vi] = -float(v)
        add_row(row_u, 0.0, 0.0)

    # 6. Exact Parseval energy bound:
    #    24 <= sum_i (r_i - 6)^2 + sum d_{ij} + sum u_t^2 <= 44
    row_energy = {}
    for i in range(N):
        for val in range(N):
            coeff = float((val - 6) ** 2)
            if coeff != 0.0:
                row_energy[off_w + i * N + val] = coeff
    for p in range(n_d):
        row_energy[off_d + p] = 1.0
    for t_idx in range(n_u):
        for vi, v in enumerate(U_VALS):
            row_energy[off_z + t_idx * len(U_VALS) + vi] = float(v * v)
    add_row(row_energy, 24.0, 44.0)

    # 7. Exact boundedness -1 <= Delta(y) <= 1 on ALL layers k = 3..8
    #    PLUS exact layer-wise support caps from S0, S1 on layers k = 3, 4, 7, 8:
    #      k=3: sum_{|y|=3} max(Delta(y), 0) <= 15   (S1[3]=15)
    #      k=4: sum_{|y|=4} max(Delta(y), 0) <= 13   (S1[4]=13)
    #      k=7: sum_{|y|=7} max(-Delta(y), 0) <= 13  (C(11,7)-S1[7]=13)
    #      k=8: sum_{|y|=8} max(-Delta(y), 0) <= 15  (C(11,8)-S1[8]=15)
    #    Note: Delta(y) = const_k - (sum a_p + sum u_t).
    #      Delta(y) <= p_y  <=>  sum a_p + sum u_t + p_y >= const_k
    #      -Delta(y) <= n_y <=>  -(sum a_p + sum u_t) + n_y >= -const_k
    pos_cap_layers = {3: 15, 4: 13}
    neg_cap_layers = {7: 13, 8: 15}
    layer_cap_vars: dict[int, list[int]] = {}
    extra_var_count = 0
    for k in (3, 4, 7, 8):
        n_k = comb(N, k)
        layer_cap_vars[k] = list(range(n_vars + extra_var_count, n_vars + extra_var_count + n_k))
        extra_var_count += n_k

    n_vars_total = n_vars + extra_var_count
    lb = np.concatenate([lb, np.zeros(extra_var_count, dtype=float)])
    ub = np.concatenate([ub, np.ones(extra_var_count, dtype=float)])
    integrality = np.concatenate([integrality, np.ones(extra_var_count, dtype=int)])

    for k in range(3, 9):
        const_k = 1 - k + comb(k, 2)
        lo_k = float(const_k - 1)
        hi_k = float(const_k + 1)
        for s_idx, subset in enumerate(itertools.combinations(range(N), k)):
            row = {}
            for p in itertools.combinations(subset, 2):
                row[off_a + PAIR_IDX[p]] = 1.0
            for t in itertools.combinations(subset, 3):
                row[off_u + TRIPLE_IDX[t]] = 1.0
            add_row(row, lo_k, hi_k)
            if k in pos_cap_layers:
                row_p = dict(row)
                row_p[layer_cap_vars[k][s_idx]] = 1.0
                add_row(row_p, float(const_k), np.inf)
            if k in neg_cap_layers:
                row_n = {c: -v for c, v in row.items()}
                row_n[layer_cap_vars[k][s_idx]] = 1.0
                add_row(row_n, float(-const_k), np.inf)

    for k, cap in pos_cap_layers.items():
        add_row({v: 1.0 for v in layer_cap_vars[k]}, 0.0, float(cap))
    for k, cap in neg_cap_layers.items():
        add_row({v: 1.0 for v in layer_cap_vars[k]}, 0.0, float(cap))

    # Build sparse matrix
    M = lil_matrix((len(rows_A), n_vars_total), dtype=float)
    for r_idx, entries in enumerate(rows_A):
        for c_idx, val in entries.items():
            M[r_idx, c_idx] = val
    A_csc = M.tocsc()
    lo_arr = np.array(rows_lo, dtype=float)
    hi_arr = np.array(rows_hi, dtype=float)

    # Objective: minimize Parseval energy (so we also see LP lower bound vs 44!)
    c_obj = np.zeros(n_vars_total, dtype=float)
    for c_idx, val in row_energy.items():
        c_obj[c_idx] = val

    # First check pure LP relaxation!
    t_lp = time.perf_counter()
    res_lp = milp(
        c=c_obj,
        integrality=np.zeros(n_vars_total, dtype=int),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_csc, lo_arr, hi_arr),
        options={"time_limit": min(30.0, time_limit), "disp": False},
    )
    lp_sec = time.perf_counter() - t_lp

    # Now run exact MILP!
    t_milp = time.perf_counter()
    res_milp = milp(
        c=c_obj,
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_csc, lo_arr, hi_arr),
        options={"time_limit": time_limit, "disp": False},
    )
    milp_sec = time.perf_counter() - t_milp

    out = {
        "n_vars": n_vars_total,
        "n_constraints": len(rows_A),
        "symmetry_break": symmetry_break,
        "build_sec": round(time.perf_counter() - t0 - lp_sec - milp_sec, 3),
        "lp_status": int(res_lp.status),
        "lp_message": str(res_lp.message),
        "lp_fun": float(res_lp.fun) if res_lp.fun is not None else None,
        "lp_sec": round(lp_sec, 3),
        "milp_status": int(res_milp.status),
        "milp_message": str(res_milp.message),
        "milp_fun": float(res_milp.fun) if res_milp.fun is not None else None,
        "milp_sec": round(milp_sec, 3),
    }

    if res_milp.x is not None:
        x = np.round(res_milp.x).astype(int)
        a_vec = x[off_a:off_a + n_a]
        b_vec = x[off_b:off_b + n_b]
        u_vec = x[off_u:off_u + n_u]
        # Independently verify Delta(y) on ALL 2048 inputs!
        bad_vals = 0
        supp_by_k = [0] * (N + 1)
        sum_by_k = [0] * (N + 1)
        pos_by_k = [0] * (N + 1)
        neg_by_k = [0] * (N + 1)
        for mask in range(1 << N):
            bits = [i for i in range(N) if (mask >> i) & 1]
            k = len(bits)
            val = 1 - k
            for p in itertools.combinations(bits, 2):
                val += 1 - int(a_vec[PAIR_IDX[p]])
            for t in itertools.combinations(bits, 3):
                val -= int(u_vec[TRIPLE_IDX[t]])
            if val not in (-1, 0, 1):
                bad_vals += 1
            if val != 0:
                supp_by_k[k] += 1
            if val == 1:
                pos_by_k[k] += 1
            elif val == -1:
                neg_by_k[k] += 1
            sum_by_k[k] += val
        out["witness_check"] = {
            "bad_vals": bad_vals,
            "total_supp": sum(supp_by_k),
            "energy": sum(supp_by_k) / 32.0,
            "sum_by_k": sum_by_k,
            "expected_D": [S1[k] - S0[k] for k in range(N + 1)],
            "pos_by_k": pos_by_k,
            "neg_by_k": neg_by_k,
            "a_edges": [PAIRS[i] for i in range(n_a) if a_vec[i] == 1],
            "b_edges": [PAIRS[i] for i in range(n_b) if b_vec[i] == 1],
            "u_nonzero": {str(TRIPLES[i]): int(u_vec[i]) for i in range(n_u) if u_vec[i] != 0},
        }
    return out


def export_opb(opb_path: pathlib.Path, symmetry_break: bool = False) -> dict:
    """Export exact 0-1 Pseudo-Boolean .opb (for RoundingSat + VeriPB 3.0.2)."""
    # Pure 0-1 variables (1-indexed x1..xM):
    # a_{ij} (55), b_{ij} (55), d_{ij} (55), z_{t,v} (825), w_{i,val} (121) -> total 1111 binary vars!
    # Substitute u_t = sum_v v * z_{t,v} directly so there are ZERO non-binary variables!
    U_VALS = [-3, -2, -1, 1, 2]
    n_a = len(PAIRS)
    n_b = len(PAIRS)
    n_d = len(PAIRS)
    n_u = len(TRIPLES)
    n_z = n_u * len(U_VALS)
    n_w = N * N

    off_a = 1
    off_b = off_a + n_a
    off_d = off_b + n_b
    off_z = off_d + n_d
    off_w = off_z + n_z
    n_vars = off_w + n_w - 1

    lines: list[str] = []
    n_eq = 0

    def add_ge(terms: list[tuple[int, int]], rhs: int):
        parts = []
        for coeff, var in terms:
            if coeff == 0:
                continue
            sign = "+" if coeff > 0 else ""
            parts.append(f"{sign}{coeff} x{var}")
        lines.append(" ".join(parts) + f" >= {rhs} ;")

    def add_eq(terms: list[tuple[int, int]], rhs: int):
        nonlocal n_eq
        n_eq += 1
        parts = []
        for coeff, var in terms:
            if coeff == 0:
                continue
            sign = "+" if coeff > 0 else ""
            parts.append(f"{sign}{coeff} x{var}")
        lines.append(" ".join(parts) + f" = {rhs} ;")

    def u_terms(t_idx: int, scale: int = 1) -> list[tuple[int, int]]:
        return [(scale * v, off_z + t_idx * len(U_VALS) + vi) for vi, v in enumerate(U_VALS)]

    # 1. sum a = 28, sum b = 28
    add_eq([(1, off_a + i) for i in range(n_a)], 28)
    add_eq([(1, off_b + i) for i in range(n_b)], 28)

    # 2. degrees
    for i in range(N):
        inc = [PAIR_IDX[(min(i, j), max(i, j))] for j in range(N) if j != i]
        add_eq([(1, off_a + p) for p in inc] + [(-1, off_b + p) for p in inc], 0)
        add_eq([(1, off_w + i * N + val) for val in range(N)], 1)
        add_eq(
            [(1, off_a + p) for p in inc] + [(-val, off_w + i * N + val) for val in range(N) if val != 0],
            0,
        )

    if symmetry_break:
        for i in range(N - 1):
            terms = []
            for val in range(1, N):
                terms.append((val, off_w + i * N + val))
                terms.append((-val, off_w + (i + 1) * N + val))
            add_ge(terms, 0)

    # 3. d_{ij} >= |a_{ij} - b_{ij}|
    for p in range(n_a):
        add_ge([(1, off_d + p), (-1, off_a + p), (1, off_b + p)], 0)
        add_ge([(1, off_d + p), (1, off_a + p), (-1, off_b + p)], 0)

    # 4. Pair-triple incidence: sum u_{ijk} + a_{ij} + b_{ij} = 2
    for p_idx, (i, j) in enumerate(PAIRS):
        terms = [(1, off_a + p_idx), (1, off_b + p_idx)]
        for k in range(N):
            if k != i and k != j:
                t = tuple(sorted((i, j, k)))
                terms.extend(u_terms(TRIPLE_IDX[t], 1))
        add_eq(terms, 2)

    # 5. At most one z_{t,v} active per triple
    for t_idx in range(n_u):
        add_ge([(-1, off_z + t_idx * len(U_VALS) + vi) for vi in range(len(U_VALS))], -1)

    # 6. Parseval energy in [24, 44]
    e_terms: list[tuple[int, int]] = []
    for i in range(N):
        for val in range(N):
            c = (val - 6) ** 2
            if c:
                e_terms.append((c, off_w + i * N + val))
    for p in range(n_d):
        e_terms.append((1, off_d + p))
    for t_idx in range(n_u):
        for vi, v in enumerate(U_VALS):
            e_terms.append((v * v, off_z + t_idx * len(U_VALS) + vi))
    add_ge(e_terms, 24)
    add_ge([(-c, v) for c, v in e_terms], -44)

    # 7. -1 <= Delta(y) <= 1 for k = 3..8 PLUS exact layer-wise support caps for k=3,4,7,8
    pos_cap_layers = {3: 15, 4: 13}
    neg_cap_layers = {7: 13, 8: 15}
    layer_cap_vars: dict[int, list[int]] = {}
    cur_var = n_vars + 1
    for k in (3, 4, 7, 8):
        n_k = comb(N, k)
        layer_cap_vars[k] = list(range(cur_var, cur_var + n_k))
        cur_var += n_k
    n_vars_total = cur_var - 1

    for k in range(3, 9):
        const_k = 1 - k + comb(k, 2)
        lo_k = const_k - 1
        hi_k = const_k + 1
        for s_idx, subset in enumerate(itertools.combinations(range(N), k)):
            terms = [(1, off_a + PAIR_IDX[p]) for p in itertools.combinations(subset, 2)]
            for t in itertools.combinations(subset, 3):
                terms.extend(u_terms(TRIPLE_IDX[t], 1))
            add_ge(terms, lo_k)
            add_ge([(-c, v) for c, v in terms], -hi_k)
            if k in pos_cap_layers:
                add_ge(terms + [(1, layer_cap_vars[k][s_idx])], const_k)
            if k in neg_cap_layers:
                add_ge([(-c, v) for c, v in terms] + [(1, layer_cap_vars[k][s_idx])], -const_k)

    for k, cap in pos_cap_layers.items():
        add_ge([(-1, v) for v in layer_cap_vars[k]], -cap)
    for k, cap in neg_cap_layers.items():
        add_ge([(-1, v) for v in layer_cap_vars[k]], -cap)

    header = f"* #variable= {n_vars_total} #constraint= {len(lines)} #equal= {n_eq} intsize= 32\n"
    opb_path.parent.mkdir(parents=True, exist_ok=True)
    opb_path.write_text(header + "\n".join(lines) + "\n", encoding="utf-8")
    return {"opb_path": str(opb_path), "n_vars": n_vars_total, "n_constraints": len(lines), "n_equal": n_eq}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--time-limit", type=float, default=120.0)
    parser.add_argument("--no-symbreak", action="store_true")
    parser.add_argument("--export-opb", type=str, default="")
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args()

    sanity = check_identities_sanity()
    print(json.dumps({"sanity": {k: v for k, v in sanity.items() if k != "layers"}}, indent=2))

    result = {"sanity": sanity}
    if args.export_opb:
        opb_info = export_opb(pathlib.Path(args.export_opb), symmetry_break=not args.no_symbreak)
        result["opb"] = opb_info
        print("OPB exported:", json.dumps(opb_info))

    milp_res = solve_with_highs(time_limit=args.time_limit, symmetry_break=not args.no_symbreak)
    result["highs"] = milp_res
    print("HiGHS result:", json.dumps(milp_res, indent=2))

    if args.out:
        out_p = pathlib.Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(result, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
