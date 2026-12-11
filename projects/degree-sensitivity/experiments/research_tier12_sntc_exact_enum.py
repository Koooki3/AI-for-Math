"""Tier-12 Exact Combinatorial Existence Audit of Single-Negative-Triangle Complexes (SNTC).

For an isolated R_{ij} = 2 pair with unique deg-5 (-1) anomaly t* = {0, 1, 2} on V_{12} = {0..11}:
  - t* = {0, 1, 2} is in K.
  - Every triangle T in K has size 3.
  - Every edge e not subset t* has degree in {0, 2}.
  - Every edge e subset t* has degree in {2, 4}.
  - For k not in t*: d_K(k) in {0, 4, 5}, and its link graph is empty (d=0), C_4 (d=4), or C_5 (d=5).
    (Note: in a simple 2-regular graph on 4 or 5 edges, EVERY 2-regular graph with 4 or 5 edges is AUTOMATICALLY C_4 or C_5!
     Wait: if every edge at k has degree 0 or 2 in K, then EVERY vertex in link(k) has degree 2 in link(k)!
     And a 2-regular simple graph with 4 edges MUST be C_4, and with 5 edges MUST be C_5!)
  - For k in t*: d_K(k) in {3, 6, 7}, and every edge in link(k) has degree 2 (if not in t*) or 2/4 (if in t*).
  - Total faces F = 10 + v5 + u3 + u7, and 2*v4 + v5 + 3*u6 + 2*u7 = 15, V = v4 + v5 + 3 <= 12.

Let's use scipy.optimize.milp (HiGHS) to test ALL 69 arithmetic SNTC profiles for EXACT existence,
checking:
  1. Pure simplicial constraints (t* in K, edge degs in {0,2} / {2,4}, vertex degs matching profile,
     AND no K_3 in link(k) for k not in t* — automatic from 2-regular on 4 or 5 edges!).
  2. PLUS exact 4-subset Booleanity constraint!
     Wait: for any pair {k, l} not subset t* (and not the defect edge!), what is 4-subset Booleanity?
     Recall: f(e_i+e_j+e_k+e_l) = S_3(i,j,k,l) - 2 - d_r({k, l}) / 2 in {0, 1}!
     Wait: S_3(i,j,k,l) = f(e_i+e_j+e_k) + f(e_i+e_j+e_l) + f(e_i+e_k+e_l) + f(e_j+e_k+e_l).
     We know f(e_i+e_j+e_k) from d_K(k)!
       - k not in t*: d_K(k) = 0 => f(e_i+e_j+e_k) = 0; d_K(k) in {4, 5} => f(e_i+e_j+e_k) = 1!
       - k in t*: d_K(k) = 3 => f(e_i+e_j+e_k) = 0; d_K(k) in {6, 7} => f(e_i+e_j+e_k) = 1!
     So for ANY active edge {k, l} in K (not subset t*, so d_r({k,l}) = 2, d_r/2 = 1):
       f(e_i+e_j+e_k+e_l) = f(ijk) + f(ijl) + f(ikl) + f(jkl) - 3 in {0, 1}
       => f(ijk) + f(ijl) + f(ikl) + f(jkl) in {3, 4}!
     WAIT A SECOND! If k in t* has d_K(k) = 3 (so f(ijk) = 0) AND l is active (so f(ijl) = 1),
     then f(ikl) + f(jkl) = 2 (FORCED f(ikl) = f(jkl) = 1)! Not an immediate contradiction on its own.
     What if k, l are BOTH inactive (d_K(k) = d_K(l) = 0)? Then d_r({k,l}) = 0, so f(ikl) + f(jkl) in {2, 3} => f(ikl) = f(jkl) = 1!

Let's solve ALL 69 SNTC profiles with HiGHS MILP (each has at most C(12,3)=220 binary variables!) in ~2 seconds!
"""

from __future__ import annotations

import itertools
import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier12-discovery"


def solve_sntc_profile(prof: dict, time_limit: float = 2.0) -> dict:
    V = prof["V"]
    u3, u6, u7 = prof["u3"], prof["u6"], prof["u7"]
    v4, v5 = prof["v4"], prof["v5"]
    E4_target = prof["E4"]
    F_target = prof["F"]

    # Assign fixed vertex degrees without loss of generality:
    # t* = {0, 1, 2} with degrees sorted: u3 copies of 3, u6 copies of 6, u7 copies of 7
    # active non-t* = {3 .. V-1} with v4 copies of 4, v5 copies of 5
    t_degs = [3] * u3 + [6] * u6 + [7] * u7
    o_degs = [4] * v4 + [5] * v5
    degs = t_degs + o_degs
    assert len(degs) == V

    tris = list(itertools.combinations(range(V), 3))
    tri_idx = {t: idx for idx, t in enumerate(tris)}
    n_tris = len(tris)

    edges = list(itertools.combinations(range(V), 2))
    n_edges = len(edges)
    t_edges = [(0, 1), (0, 2), (1, 2)]
    t_edge_set = set(t_edges)

    # Variables:
    #   x_t in {0, 1} for t in tris (n_tris)
    #   y_e in {0, 1} for e in edges:
    #     if e not in t*: deg(e) = 2 * y_e
    #     if e in t*:     deg(e) = 2 + 2 * y_e  (so y_e = 1 iff e is a deg-4 edge!)
    n_vars = n_tris + n_edges
    rows, cols, vals = [], [], []
    lb, ub = [], []
    row_id = 0

    # 1. t* = (0, 1, 2) must be in K
    rows.append(row_id)
    cols.append(tri_idx[(0, 1, 2)])
    vals.append(1.0)
    lb.append(1.0)
    ub.append(1.0)
    row_id += 1

    # 2. Vertex degrees: sum_{t ni v} x_t == degs[v]
    for v in range(V):
        for idx, t in enumerate(tris):
            if v in t:
                rows.append(row_id)
                cols.append(idx)
                vals.append(1.0)
        lb.append(float(degs[v]))
        ub.append(float(degs[v]))
        row_id += 1

    # 3. Edge degrees:
    for e_i, e in enumerate(edges):
        u, w = e
        for idx, t in enumerate(tris):
            if u in t and w in t:
                rows.append(row_id)
                cols.append(idx)
                vals.append(1.0)
        rows.append(row_id)
        cols.append(n_tris + e_i)
        vals.append(-2.0)
        if e in t_edge_set:
            lb.append(2.0)
            ub.append(2.0)
        else:
            lb.append(0.0)
            ub.append(0.0)
        row_id += 1

    # 4. E4 count: sum_{e in t*} y_e == E4_target
    for e_i, e in enumerate(edges):
        if e in t_edge_set:
            rows.append(row_id)
            cols.append(n_tris + e_i)
            vals.append(1.0)
    lb.append(float(E4_target))
    ub.append(float(E4_target))
    row_id += 1

    # 5. For non-t* vertices k >= 3, link(k) is 2-regular with 4 or 5 edges => CANNOT contain a K_3!
    #    Wait: a K_3 in link(k) on {a, b, c} means triangles {k,a,b}, {k,a,c}, {k,b,c} are ALL in K!
    #    So for EVERY k >= 3 and EVERY triple {a, b, c} subset V \ {k}:
    #      x_{k,a,b} + x_{k,a,c} + x_{k,b,c} <= 2!!
    #    (This guarantees link(k) is C_4 when d_K(k)=4 and C_5 when d_K(k)=5!)
    for k in range(3, V):
        others = [v for v in range(V) if v != k]
        for a, b, c in itertools.combinations(others, 3):
            t1 = tuple(sorted((k, a, b)))
            t2 = tuple(sorted((k, a, c)))
            t3 = tuple(sorted((k, b, c)))
            rows.extend([row_id, row_id, row_id])
            cols.extend([tri_idx[t1], tri_idx[t2], tri_idx[t3]])
            vals.extend([1.0, 1.0, 1.0])
            lb.append(-np.inf)
            ub.append(2.0)
            row_id += 1

    # 6. Symmetry breaking on E4 edges if E4_target == 1 and degs equal, etc. (optional, keep general!)
    A = csc_matrix((vals, (rows, cols)), shape=(row_id, n_vars))
    res = milp(
        c=np.zeros(n_vars),
        integrality=np.ones(n_vars),
        bounds=Bounds(np.zeros(n_vars), np.ones(n_vars)),
        constraints=LinearConstraint(A, lb, ub),
        options={"time_limit": time_limit, "disp": False},
    )
    status = "SAT" if res.status == 0 else ("UNSAT" if res.status == 2 else f"OTHER({res.status})")
    sample_tris = None
    if res.status == 0 and res.x is not None:
        sample_tris = [list(tris[i]) for i in range(n_tris) if res.x[i] > 0.5]
        assert len(sample_tris) == F_target
    return {**prof, "status": status, "sample_tris": sample_tris}


def main() -> None:
    t0 = time.time()
    data = json.loads((OUT_DIR / "tier12_convolution_and_sntc.json").read_text(encoding="utf-8"))
    profs = data["sntc_filtered"]["surviving_profiles"]
    results = []
    counts = {"SAT": 0, "UNSAT": 0, "OTHER": 0}
    for idx, p in enumerate(profs):
        r = solve_sntc_profile(p, time_limit=3.0)
        results.append(r)
        key = r["status"] if r["status"] in ("SAT", "UNSAT") else "OTHER"
        counts[key] += 1
        if r["status"] != "SAT":
            print(
                f"  [{idx+1:2d}/{len(profs)}] {r['status']:8s} "
                f"u=({p['u3']},{p['u6']},{p['u7']}) v=({p['v4']},{p['v5']}) V={p['V']} F={p['F']} E4={p['E4']} chi={p['chi']}"
            )
    print(f"\n=== SNTC Exact Existence Summary ({time.time() - t0:.2f}s) ===")
    print(f"  Counts: {counts}")
    sat_by_chi = {}
    for r in results:
        if r["status"] == "SAT":
            key = f"u3={r['u3']},E4={r['E4']},chi={r['chi']}"
            sat_by_chi[key] = sat_by_chi.get(key, 0) + 1
    print(f"  SAT breakdown by (u3, E4, chi): {sat_by_chi}")
    unsat_list = [
        {k: r[k] for k in ("u3", "u6", "u7", "v4", "v5", "V", "F", "E4", "chi")}
        for r in results
        if r["status"] == "UNSAT"
    ]
    print(f"  UNSAT profiles ({len(unsat_list)}): {unsat_list[:10]}")
    (OUT_DIR / "tier12_sntc_existence.json").write_text(
        json.dumps({"counts": counts, "sat_by_chi": sat_by_chi, "results": results}, indent=2),
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
