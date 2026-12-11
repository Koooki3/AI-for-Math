"""Tier-12 Probe 2:
1. Resolve the 9 remaining SNTC profiles (especially the 3 chi=3 cases!) using symmetry breaking & 15s limit.
2. Check Branch B + FAC ((0,0,8)):
   - Exact count & structure of 8-block anomaly families A on [14] (covering all 14 vertices, matching clean pairs in I).
   - Check the exact Fourier convolution sum for |U| = 10, 8, 6, 4, 2 AND check whether any
     mod-2 or integer convolution obstruction hits Branch B + FAC!
3. Inspect D = 5, w = (2^1, 1^{11}) Orbit #41 High-Walsh Farkas cert structure for Lean 4 M4 formalization.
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


def solve_sntc_profile_strong(prof: dict, time_limit: float = 15.0) -> dict:
    """Solve SNTC profile with exact symmetry breaking on t* and degree-4 edges."""
    V = prof["V"]
    u3, u6, u7 = prof["u3"], prof["u6"], prof["u7"]
    v4, v5 = prof["v4"], prof["v5"]
    E4_target = prof["E4"]
    F_target = prof["F"]

    t_degs = [3] * u3 + [6] * u6 + [7] * u7
    o_degs = [4] * v4 + [5] * v5
    degs = t_degs + o_degs

    tris = list(itertools.combinations(range(V), 3))
    tri_idx = {t: idx for idx, t in enumerate(tris)}
    n_tris = len(tris)
    edges = list(itertools.combinations(range(V), 2))
    edge_idx = {e: idx for idx, e in enumerate(edges)}
    n_edges = len(edges)
    t_edge_set = {(0, 1), (0, 2), (1, 2)}

    n_vars = n_tris + n_edges
    rows, cols, vals = [], [], []
    lb, ub = [], []
    row_id = 0

    def add_eq(terms: list[tuple[int, float]], rhs: float) -> None:
        nonlocal row_id
        for c, v in terms:
            rows.append(row_id)
            cols.append(c)
            vals.append(v)
        lb.append(rhs)
        ub.append(rhs)
        row_id += 1

    def add_le(terms: list[tuple[int, float]], rhs: float) -> None:
        nonlocal row_id
        for c, v in terms:
            rows.append(row_id)
            cols.append(c)
            vals.append(v)
        lb.append(-np.inf)
        ub.append(rhs)
        row_id += 1

    # 1. t* = (0, 1, 2) in K
    add_eq([(tri_idx[(0, 1, 2)], 1.0)], 1.0)

    # 2. Vertex degrees
    for v in range(V):
        add_eq([(idx, 1.0) for idx, t in enumerate(tris) if v in t], float(degs[v]))

    # 3. Edge degrees
    for e_i, e in enumerate(edges):
        u, w = e
        terms = [(idx, 1.0) for idx, t in enumerate(tris) if u in t and w in t]
        terms.append((n_tris + e_i, -2.0))
        add_eq(terms, 2.0 if e in t_edge_set else 0.0)

    # 4. E4 symmetry breaking!
    #    - If u3 == 1 and E4 == 1: vertex 0 has deg 3, so deg-4 edge MUST be (1, 2)!
    #      AND link(0) is a triangle {1, 2, x} with x >= 3; WLOG x = 3 (if v4>0) or x = first of its degree!
    #    - If E4 == 2: necessarily u7 == 3 (degs 7,7,7), WLOG deg-4 edges are (0, 1) and (0, 2), (1, 2) has deg 2!
    #      AND in link(0), vertices 1, 2 have deg 4 => link(0) = K_{2,3} + (1,2),
    #      so there are 3 common neighbors of 1, 2 in link(0) (each giving {0,1,x} and {0,2,x})!
    if u3 == 1 and E4_target == 1:
        add_eq([(n_tris + edge_idx[(0, 1)], 1.0)], 0.0)
        add_eq([(n_tris + edge_idx[(0, 2)], 1.0)], 0.0)
        add_eq([(n_tris + edge_idx[(1, 2)], 1.0)], 1.0)
    elif u3 == 0 and E4_target == 2:
        add_eq([(n_tris + edge_idx[(0, 1)], 1.0)], 1.0)
        add_eq([(n_tris + edge_idx[(0, 2)], 1.0)], 1.0)
        add_eq([(n_tris + edge_idx[(1, 2)], 1.0)], 0.0)
    elif u3 == 0 and E4_target == 1:
        # WLOG if u7 == 3 or u6 == 3, fix deg-4 edge to (1, 2); otherwise sum = 1
        if u7 == 3 or u6 == 3:
            add_eq([(n_tris + edge_idx[(0, 1)], 1.0)], 0.0)
            add_eq([(n_tris + edge_idx[(0, 2)], 1.0)], 0.0)
            add_eq([(n_tris + edge_idx[(1, 2)], 1.0)], 1.0)
        else:
            add_eq([(n_tris + edge_idx[e], 1.0) for e in [(0, 1), (0, 2), (1, 2)]], 1.0)
    else:
        add_eq([(n_tris + edge_idx[e], 1.0) for e in [(0, 1), (0, 2), (1, 2)]], float(E4_target))

    # 5. No K_3 in link(k) for k >= 3
    for k in range(3, V):
        others = [v for v in range(V) if v != k]
        for a, b, c in itertools.combinations(others, 3):
            t1 = tuple(sorted((k, a, b)))
            t2 = tuple(sorted((k, a, c)))
            t3 = tuple(sorted((k, b, c)))
            add_le([(tri_idx[t1], 1.0), (tri_idx[t2], 1.0), (tri_idx[t3], 1.0)], 2.0)

    A = csc_matrix((vals, (rows, cols)), shape=(row_id, n_vars))
    t0 = time.time()
    res = milp(
        c=np.zeros(n_vars),
        integrality=np.ones(n_vars),
        bounds=Bounds(np.zeros(n_vars), np.ones(n_vars)),
        constraints=LinearConstraint(A, lb, ub),
        options={"time_limit": time_limit, "disp": False},
    )
    dt = time.time() - t0
    status = "SAT" if res.status == 0 else ("UNSAT" if res.status == 2 else f"OTHER({res.status})")
    sample = [list(tris[i]) for i in range(n_tris) if res.x[i] > 0.5] if (res.status == 0 and res.x is not None) else None
    return {**prof, "status": status, "elapsed": round(dt, 3), "sample_tris": sample}


def inspect_orbit41_cert() -> dict:
    p = ROOT / "work" / "tier7-delta" / "orbit41_unique_delta_farkas_cert.json"
    d = json.loads(p.read_text(encoding="utf-8"))
    print("\n=== Orbit #41 High-Walsh Farkas Cert Keys ===")
    for k, v in d.items():
        if isinstance(v, (list, dict)):
            print(f"  {k}: {type(v).__name__} len={len(v)}")
        else:
            print(f"  {k}: {v}")
    return {k: (len(v) if isinstance(v, (list, dict)) else v) for k, v in d.items()}


def main() -> None:
    prev = json.loads((OUT_DIR / "tier12_sntc_existence.json").read_text(encoding="utf-8"))
    others = [r for r in prev["results"] if r["status"] not in ("SAT", "UNSAT")]
    print(f"=== Resolving {len(others)} remaining SNTC profiles (15s limit, symmetry breaking) ===")
    resolved = []
    for idx, r in enumerate(others):
        prof = {k: r[k] for k in ("u3", "u6", "u7", "v4", "v5", "V", "m", "F", "E4", "E", "chi")}
        res = solve_sntc_profile_strong(prof, time_limit=15.0)
        resolved.append(res)
        print(
            f"  [{idx+1}/{len(others)}] {res['status']:8s} ({res['elapsed']:5.2f}s) "
            f"u=({prof['u3']},{prof['u6']},{prof['u7']}) v=({prof['v4']},{prof['v5']}) "
            f"V={prof['V']} F={prof['F']} E4={prof['E4']} chi={prof['chi']}"
        )

    orb41 = inspect_orbit41_cert()
    (OUT_DIR / "tier12_sntc_resolved9.json").write_text(
        json.dumps({"resolved": resolved, "orbit41_meta": orb41}, indent=2),
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
