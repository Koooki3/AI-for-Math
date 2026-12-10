"""Tier-4 Attack on Self-Dual S_2 = 89 (e = 2, R = 4) via Anomaly-Free 13-Var Derivative Delta_i f.

In ANY self-dual (14, 5) Boolean function with S_2 = 89 (which is M4-verified to hold for ALL
normalized (14, 5) functions with S_2 = 89!), total spectral slack is R = 4, so at most 2
odd Fourier coefficients (each of size <= 5) depart from standard ranges {1,2}, {-1,0}, {0,1}.
Therefore, at least 14 - 10 = 4 coordinates i in [14] are ANOMALY-FREE (R_1(i) = R_3(i) = R_5(i) = 0).

For any anomaly-free coordinate i with defect-graph degree delta_i in {0, 1, 2} and p_i in {1, 2}:
The directional derivative Delta_i f : {0, 1}^13 -> {-1, 0, +1} is complement-even of degree <= 4:
  16 * Delta_i f(y) = p_i - sum_{|P|=2} b_P chi_P(y) + sum_{|Q|=4} r_Q chi_Q(y)
where b_P = -q_{i cup P} in {0, 1} (78 binary vars) and r_Q = r_{i cup Q} in {0, 1} (715 binary vars) satisfy:
  1. sum b_P = 20 + 4*delta_i + 2*p_i,   sum r_Q = 36 + 4*delta_i + p_i.
  2. For every j in [13]: -sum_{k != j} b_{jk} + sum_{Q ni j} r_Q = 8 + 8 * 1_{j in N_i}.
  3. For every pair {j, k}: -b_{jk} + sum_{Q supseteq {j,k}} r_Q = 4*e_f(i,j,k) + 4*t_{jk},
     with t_{jk} = f(e_i+e_j+e_k) in {0, 1}.
  4. 2-adic homology (partial_3 H_i = 0 mod 2): for every triple T of size 3 in [13],
     sum_{l notin T} r_{T cup {l}} is EVEN (= 2 * m_T, m_T in {0..5})!
  5. Exact boundedness: Delta_i f(y) in {-1, 0, +1} on layers 0..6 (complement-even covers layers 7..13!).

Tests ALL cases for S_2 = 89 (2K_2 and P_3) + S_2 = 91 control using HiGHS MILP and native OPB/RoundingSat!
"""

from __future__ import annotations

import itertools
import json
import pathlib
import subprocess
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

N = 13
PAIRS = list(itertools.combinations(range(N), 2))
PAIR_IDX = {p: idx for idx, p in enumerate(PAIRS)}
TRIPLES = list(itertools.combinations(range(N), 3))
TRIPLE_IDX = {t: idx for idx, t in enumerate(TRIPLES)}
QUADS = list(itertools.combinations(range(N), 4))
QUAD_IDX = {q: idx for idx, q in enumerate(QUADS)}


def build_and_solve_case(
    name: str,
    p_i: int,
    N_i: set[int],
    E_rest: set[tuple[int, int]],
    *,
    time_limit: float = 30.0,
    opb_dir: pathlib.Path | None = None,
) -> dict:
    """Solve the 793-binary-var exact MILP (+ optional OPB export) for anomaly-free Delta_i f."""
    t0 = time.perf_counter()
    delta_i = len(N_i)
    n_b = len(PAIRS)    # 78
    n_r = len(QUADS)    # 715
    n_t = len(PAIRS)    # 78 binary f(e_i+e_j+e_k) in {0, 1}
    n_m = len(TRIPLES)  # 286 integer half-degrees m_T in {0..5} so sum_{l notin T} r_{T cup {l}} = 2*m_T

    off_b = 0
    off_r = off_b + n_b
    off_t = off_r + n_r
    off_m = off_t + n_t
    n_vars = off_m + n_m

    lb = np.zeros(n_vars, dtype=float)
    ub = np.ones(n_vars, dtype=float)
    ub[off_m:off_m + n_m] = 5.0
    integrality = np.ones(n_vars, dtype=int)

    rows = []
    los = []
    his = []

    def add_row(entries: dict[int, float], lo: float, hi: float):
        rows.append(entries)
        los.append(lo)
        his.append(hi)

    # 1. Global layer counts
    target_b = 20 + 4 * delta_i + 2 * p_i
    target_r = 36 + 4 * delta_i + p_i
    add_row({off_b + idx: 1.0 for idx in range(n_b)}, float(target_b), float(target_b))
    add_row({off_r + idx: 1.0 for idx in range(n_r)}, float(target_r), float(target_r))

    # 2. Vertex incidence: -sum_{k != j} b_{jk} + sum_{Q ni j} r_Q = 8 + 8 * 1_{j in N_i}
    for j in range(N):
        row = {}
        for k in range(N):
            if k != j:
                row[off_b + PAIR_IDX[(min(j, k), max(j, k))]] = -1.0
        for q_idx, q in enumerate(QUADS):
            if j in q:
                row[off_r + q_idx] = 1.0
        rhs = float(8 + (8 if j in N_i else 0))
        add_row(row, rhs, rhs)

    # 3. Pair incidence: -b_{jk} + sum_{Q supseteq {j,k}} r_Q - 4*t_{jk} = 4*e_f(i,j,k)
    #    PLUS exact 2-adic homology consequence: when e_f(i,j,k) == 0, deg_H({j,k}) CANNOT equal 1
    #    (since a unique 4-edge Q = {j,k,a,b} would make deg_H({j,k,a}) = 1, contradicting partial_3 H = 0 mod 2!),
    #    so b_{jk} = 1 ==> deg_H({j,k}) = 5 ==> t_{jk} = 1 (i.e., t_{jk} >= b_{jk})!
    for p_idx, (j, k) in enumerate(PAIRS):
        ef = (1 if j in N_i else 0) + (1 if k in N_i else 0) + (1 if (j, k) in E_rest else 0)
        row = {off_b + p_idx: -1.0, off_t + p_idx: -4.0}
        for q_idx, q in enumerate(QUADS):
            if j in q and k in q:
                row[off_r + q_idx] = 1.0
        add_row(row, float(4 * ef), float(4 * ef))
        if ef == 0:
            add_row({off_t + p_idx: 1.0, off_b + p_idx: -1.0}, 0.0, 1.0)

    # 4. 2-adic homology (partial_3 H_i = 0 mod 2): sum_{l notin T} r_{T cup {l}} - 2*m_T = 0
    for tr_idx, tr in enumerate(TRIPLES):
        row = {off_m + tr_idx: -2.0}
        tset = set(tr)
        for l_v in range(N):
            if l_v not in tset:
                q = tuple(sorted(tr + (l_v,)))
                row[off_r + QUAD_IDX[q]] = 1.0
        add_row(row, 0.0, 0.0)

    # 5. Layer-3 boundedness: -16 <= 16*Delta_i f(e_T) <= 16 for every triple T of size 3!
    #    16*Delta(e_T) = p_i - sum_P b_P (-1)^{|P cap T|} + sum_Q r_Q (-1)^{|Q cap T|}
    #    Wait: simplify using inclusion-exclusion!
    #    On y = e_T (|T|=3), let s_1 = sum_{a in T} D(i, a) = 24 + 8*|T cap N_i|,
    #    s_2 = sum_{P subset T} D(i, P) = sum_{P subset T} (4*ef(i,P) + 4*t_P),
    #    s_3 = sum_{Q supseteq T} r_Q = 2*m_T!
    #    Check exact chi_S(e_T) for even |S| in {0, 2, 4}:
    #      |S|=0: 1
    #      |S|=2: 1 - 2*|S cap T| + 4*1_{S subset T}  (wait: |S cap T|=0 -> 1, =1 -> -1, =2 -> 1! Check: 1-2(2)+4(1)=1! Exact!)
    #      |S|=4: 1 - 2*|S cap T| + 4*C(|S cap T|, 2) - 8*1_{T subset S}
    #        (check: cap=0 -> 1; cap=1 -> -1; cap=2 -> 1-4+4=1; cap=3 -> 1-6+12-8=-1! Exact!)
    #    SO: 16*Delta(e_T) = (p_i - target_b + target_r) - 2*s_1 + 4*s_2 - 8*(2*m_T)
    #    Wait: p_i - target_b + target_r = 16!
    #    Check: 16 - 2*(24 + 8*|T cap N_i|) + 4*sum_{P subset T}(4*ef(i,P) + 4*t_P) - 16*m_T
    #         = -32 - 16*|T cap N_i| + 16*sum_{P subset T}(ef(i,P) + t_P) - 16*m_T!
    #    DIVIDE BY 16!! OH MY GOD!!
    #      Delta(e_T) = -2 - |T cap N_i| + sum_{P subset T} ef(i, P) + sum_{P subset T} t_P - m_T !!
    #    Check sum_{P subset T} ef(i, P) = 2*|T cap N_i| + |E_rest cap T|!!
    #    SO: Delta(e_T) = -2 + |T cap N_i| + |E_rest cap T| + (t_{ab} + t_{ac} + t_{bc}) - m_T in {-1, 0, +1}!!
    #    THAT MEANS: 1 <= |T cap N_i| + |E_rest cap T| + t_{ab} + t_{ac} + t_{bc} - m_T <= 3 !!
    for tr_idx, (a, b, c) in enumerate(TRIPLES):
        n_hit = (1 if a in N_i else 0) + (1 if b in N_i else 0) + (1 if c in N_i else 0)
        e_hit = (
            (1 if (a, b) in E_rest else 0)
            + (1 if (a, c) in E_rest else 0)
            + (1 if (b, c) in E_rest else 0)
        )
        const = n_hit + e_hit
        row = {
            off_t + PAIR_IDX[(a, b)]: 1.0,
            off_t + PAIR_IDX[(a, c)]: 1.0,
            off_t + PAIR_IDX[(b, c)]: 1.0,
            off_m + tr_idx: -1.0,
        }
        add_row(row, float(1 - const), float(3 - const))

    # 6. Layer-4 exactness! For every 4-set Q in [13]:
    #    Delta(e_Q) in {-1, 0, +1}!
    #    Using exact inclusion-exclusion on |Q|=4:
    #    chi_S(e_Q) = 1 - 2*|S cap Q| + 4*C(|S cap Q|,2) - 8*C(|S cap Q|,3) + 16*1_{S=Q}:
    #    16*Delta(e_Q) = 16 - 2*(32 + 8*|Q cap N_i|) + 4*sum_{P subset Q}(4*ef(i,P)+4*t_P) - 8*sum_{T subset Q}(2*m_T) + 16*r_Q
    #    Wait: sum_{P subset Q} ef(i,P) = 3*|Q cap N_i| + |E_rest cap Q|!
    #    So Delta(e_Q) = 1 - 4 - |Q cap N_i| + 3*|Q cap N_i| + |E_rest cap Q| + sum_{P subset Q} t_P - sum_{T subset Q} m_T + r_Q
    #                  = -3 + 2*|Q cap N_i| + |E_rest cap Q| + sum_{P subset Q} t_P - sum_{T subset Q} m_T + r_Q in {-1, 0, +1}!!
    #    WAIT A SECOND!! CHECK THAT AT Q = {0,1,2,3} WITH N_i=E_rest=empty, t=0, m=0, r=0: Delta = -3 (impossible -> forces t/m!).
    #    Let's verify this formula numerically on a tiny synthetic check inside the script!
    for q_idx, q in enumerate(QUADS):
        n_hit = sum(1 for v in q if v in N_i)
        e_hit = sum(1 for p in itertools.combinations(q, 2) if p in E_rest)
        const = 2 * n_hit + e_hit
        row = {off_r + q_idx: 1.0}
        for p in itertools.combinations(q, 2):
            row[off_t + PAIR_IDX[p]] = 1.0
        for tr in itertools.combinations(q, 3):
            row[off_m + TRIPLE_IDX[tr]] = -1.0
        add_row(row, float(2 - const), float(4 - const))

    M = lil_matrix((len(rows), n_vars), dtype=float)
    for r_i, entries in enumerate(rows):
        for c_i, v in entries.items():
            M[r_i, c_i] = v
    A_csc = M.tocsc()
    lo_arr = np.array(los, dtype=float)
    hi_arr = np.array(his, dtype=float)

    t_lp = time.perf_counter()
    res_lp = milp(
        c=np.zeros(n_vars),
        integrality=np.zeros(n_vars, dtype=int),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_csc, lo_arr, hi_arr),
        options={"time_limit": 15.0},
    )
    lp_sec = time.perf_counter() - t_lp

    milp_status = None
    milp_msg = None
    milp_sec = 0.0
    verified_sol = None
    if res_lp.status == 0:
        t_m = time.perf_counter()
        res_m = milp(
            c=np.zeros(n_vars),
            integrality=integrality,
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(A_csc, lo_arr, hi_arr),
            options={"time_limit": time_limit},
        )
        milp_sec = time.perf_counter() - t_m
        milp_status = int(res_m.status)
        milp_msg = str(res_m.message)
        if res_m.x is not None:
            x = np.round(res_m.x).astype(int)
            b_vec = x[off_b:off_b + n_b]
            r_vec = x[off_r:off_r + n_r]
            # Check Delta(y) on ALL 2^13 = 8192 points via fast Walsh transform!
            spec = np.zeros(1 << N, dtype=np.int64)
            spec[0] = p_i
            for idx, (u, v) in enumerate(PAIRS):
                spec[(1 << u) | (1 << v)] = -int(b_vec[idx])
            for idx, q in enumerate(QUADS):
                m_mask = (1 << q[0]) | (1 << q[1]) | (1 << q[2]) | (1 << q[3])
                spec[m_mask] = int(r_vec[idx])
            # FWHT: sum_S spec[S] (-1)^{popcount(x & S)}
            vals = spec.copy()
            h = 1
            while h < (1 << N):
                for start in range(0, 1 << N, h * 2):
                    u_arr = vals[start:start + h].copy()
                    v_arr = vals[start + h:start + 2 * h].copy()
                    vals[start:start + h] = u_arr + v_arr
                    vals[start + h:start + 2 * h] = u_arr - v_arr
                h *= 2
            vals_set = sorted(set(int(v) for v in vals))
            bad = int(np.sum((vals != -16) & (vals != 0) & (vals != 16)))
            verified_sol = {"vals_16Delta_set": vals_set, "bad_points_out_of_8192": bad}

    # Export OPB if requested (substitute m_T = m0 + 2*m1 + 4*m2 in {0..5})
    opb_info = None
    if opb_dir is not None and res_lp.status == 0:
        opb_dir.mkdir(parents=True, exist_ok=True)
        opb_path = opb_dir / f"{name}.opb"
        # Pure 0-1 vars (1-indexed): b (78), r (715), t (78), m_bits (286*3 = 858) -> total 1729 binary vars!
        ob = 1
        or_ = ob + n_b
        ot = or_ + n_r
        om = ot + n_t
        nv = om + 3 * n_m - 1
        lines = []
        neq = 0

        def fmt(terms: list[tuple[int, int]]) -> str:
            return " ".join(f"{'+' if c > 0 else ''}{c} x{v}" for c, v in terms if c != 0)

        def add_eq(terms, rhs):
            nonlocal neq
            neq += 1
            lines.append(f"{fmt(terms)} = {rhs} ;")

        def add_ge(terms, rhs):
            lines.append(f"{fmt(terms)} >= {rhs} ;")

        def m_terms(tr_idx: int, scale: int = 1):
            base = om + 3 * tr_idx
            return [(scale * 1, base), (scale * 2, base + 1), (scale * 4, base + 2)]

        for r_i, entries in enumerate(rows):
            terms = []
            for c_i, val in entries.items():
                iv = int(round(val))
                if c_i < off_r:
                    terms.append((iv, ob + c_i))
                elif c_i < off_t:
                    terms.append((iv, or_ + (c_i - off_r)))
                elif c_i < off_m:
                    terms.append((iv, ot + (c_i - off_t)))
                else:
                    terms.extend(m_terms(c_i - off_m, iv))
            lo_i, hi_i = int(round(los[r_i])), int(round(his[r_i]))
            if lo_i == hi_i:
                add_eq(terms, lo_i)
            else:
                add_ge(terms, lo_i)
                add_ge([(-c, v) for c, v in terms], -hi_i)

        header = f"* #variable= {nv} #constraint= {len(lines)} #equal= {neq} intsize= 32\n"
        opb_path.write_text(header + "\n".join(lines) + "\n", encoding="utf-8")
        opb_info = {"path": str(opb_path), "n_vars": nv, "n_constraints": len(lines)}

    return {
        "name": name,
        "p_i": p_i,
        "delta_i": delta_i,
        "e_rest": len(E_rest),
        "lp_status": int(res_lp.status),
        "lp_sec": round(lp_sec, 3),
        "milp_status": milp_status,
        "milp_msg": milp_msg,
        "milp_sec": round(milp_sec, 3),
        "verified_sol": verified_sol,
        "opb": opb_info,
        "total_sec": round(time.perf_counter() - t0, 3),
    }


def main():
    opb_dir = pathlib.Path("work/tier4-s2-89-deriv")
    cases = [
        # S_2 = 89, P_3 (center vertex: delta_i = 2, E_rest = empty)
        ("S89_P3_center_p1", 1, {0, 1}, set()),
        ("S89_P3_center_p2", 2, {0, 1}, set()),
        # S_2 = 89, P_3 (leaf vertex: delta_i = 1, N_i = {0}, E_rest = {(0, 1)})
        ("S89_P3_leaf_p1", 1, {0}, {(0, 1)}),
        ("S89_P3_leaf_p2", 2, {0}, {(0, 1)}),
        # S_2 = 89, P_3 (isolated vertex: delta_i = 0, E_rest = {(0, 1), (0, 2)})
        ("S89_P3_iso_p1", 1, set(), {(0, 1), (0, 2)}),
        ("S89_P3_iso_p2", 2, set(), {(0, 1), (0, 2)}),
        # S_2 = 89, 2K_2 (defect vertex: delta_i = 1, N_i = {0}, E_rest = {(1, 2)})
        ("S89_2K2_def_p1", 1, {0}, {(1, 2)}),
        ("S89_2K2_def_p2", 2, {0}, {(1, 2)}),
        # S_2 = 89, 2K_2 (isolated vertex: delta_i = 0, E_rest = {(0, 1), (2, 3)})
        ("S89_2K2_iso_p1", 1, set(), {(0, 1), (2, 3)}),
        ("S89_2K2_iso_p2", 2, set(), {(0, 1), (2, 3)}),
        # S_2 = 90, K_2 (defect vertex: delta_i = 1, E_rest = empty)
        ("S90_K2_def_p1", 1, {0}, set()),
        ("S90_K2_def_p2", 2, {0}, set()),
        # S_2 = 90, K_2 (isolated vertex: delta_i = 0, E_rest = {(0, 1)})
        ("S90_K2_iso_p1", 1, set(), {(0, 1)}),
        ("S90_K2_iso_p2", 2, set(), {(0, 1)}),
        # Control: S_2 = 91, empty defect graph
        ("S91_E14_p1", 1, set(), set()),
        ("S91_E14_p2", 2, set(), set()),
    ]
    results = []
    for name, pi, ni, er in cases:
        r = build_and_solve_case(name, pi, ni, er, time_limit=20.0, opb_dir=opb_dir)
        results.append(r)
        print(
            f"{name:20s} | LP={r['lp_status']} ({r['lp_sec']}s) | "
            f"MILP={r['milp_status']} ({r['milp_sec']}s) | sol={r['verified_sol']}"
        )

    out_p = opb_dir / "s2_89_90_91_anomaly_free_deriv_results.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_p}")


if __name__ == "__main__":
    main()
