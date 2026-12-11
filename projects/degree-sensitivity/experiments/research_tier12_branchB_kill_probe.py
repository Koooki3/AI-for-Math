"""Tier-12 Deep Attack on:
1. S_2 = 90 Branch B + FAC ((0, 0, 8)):
   - Exact characterization of valid 8-block covering hypergraphs A on [14] (|A|=8, |T|=5, FAC, matching clean pairs in I).
   - Check the defect-vertex incidences D = sum_{T in A} |T cap {d1, d2}| in {2, 3, 4},
     exact number of isolated clean pairs N_0^I, exact number of private pairs N_2^I,
     AND exact number of 4-element hitting sets S (which force P|_{[14]\S} to be intersecting!).
   - Check whether the 8-block covering + Clean Pair manifold K_{ij} + SNTC K_{ik} + exact Fourier convolution
     yields a new structural theorem or complete refutation of Branch B + FAC!
2. Exact existence of Deg-3 (+1) and Deg-3 (-2) R_{ij} = 2 complexes (complete 4-type R_{ij}=2 classification).
3. S_2 = 90 Branch A: exact Local Parseval Energy pruning on the 51 link-compatible intersecting clean-pair embeddings.
"""

from __future__ import annotations

import itertools
import json
import time
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier12-discovery"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def check_deg3_r2_complexes() -> dict:
    """Check exact existence of all arithmetic profiles for Deg-3 (+1) and Deg-3 (-2) R_{ij}=2 complexes."""
    results = {"deg3_pos1": [], "deg3_neg2": []}

    for label, dc, target_sum in [("deg3_pos1", 3, 9), ("deg3_neg2", 6, 12)]:
        for v4 in range(12):
            v5 = target_sum - 2 * v4
            if v5 < 0 or v4 + v5 > 11:
                continue
            V = 1 + v4 + v5
            F = (7 + v5) if dc == 3 else (10 + v5)
            assert F % 2 == 0
            degs = [dc] + [4] * v4 + [5] * v5
            tris = list(itertools.combinations(range(V), 3))
            tri_idx = {t: i for i, t in enumerate(tris)}
            edges = list(itertools.combinations(range(V), 2))
            n_tris, n_edges = len(tris), len(edges)
            n_vars = n_tris + n_edges
            rows, cols, vals, lb, ub = [], [], [], [], []
            rid = 0

            # Vertex degrees
            for v in range(V):
                for idx, t in enumerate(tris):
                    if v in t:
                        rows.append(rid); cols.append(idx); vals.append(1.0)
                lb.append(float(degs[v])); ub.append(float(degs[v])); rid += 1

            # Every edge has degree 0 or 2!
            for ei, (u, w) in enumerate(edges):
                for idx, t in enumerate(tris):
                    if u in t and w in t:
                        rows.append(rid); cols.append(idx); vals.append(1.0)
                rows.append(rid); cols.append(n_tris + ei); vals.append(-2.0)
                lb.append(0.0); ub.append(0.0); rid += 1

            # No K_3 in link(k) for k >= 1 (since degs 4, 5 have link C_4 or C_5)
            for k in range(1, V):
                others = [v for v in range(V) if v != k]
                for a, b, c in itertools.combinations(others, 3):
                    for t in (tuple(sorted((k, a, b))), tuple(sorted((k, a, c))), tuple(sorted((k, b, c)))):
                        rows.append(rid); cols.append(tri_idx[t]); vals.append(1.0)
                    lb.append(-np.inf); ub.append(2.0); rid += 1

            A = csc_matrix((vals, (rows, cols)), shape=(rid, n_vars))
            res = milp(
                c=np.zeros(n_vars),
                integrality=np.ones(n_vars),
                bounds=Bounds(np.zeros(n_vars), np.ones(n_vars)),
                constraints=LinearConstraint(A, lb, ub),
                options={"time_limit": 5.0, "disp": False},
            )
            status = "SAT" if res.status == 0 else ("UNSAT" if res.status == 2 else f"OTHER({res.status})")
            # If SAT and dc==6, check if link(0) is C_6 or C_3 + C_3
            link0_type = None
            if res.status == 0 and res.x is not None:
                chosen = [tris[i] for i in range(n_tris) if res.x[i] > 0.5]
                l_edges = [tuple(x for x in t if x != 0) for t in chosen if 0 in t]
                # Count connected components of link(0)
                adj = {}
                for u, w in l_edges:
                    adj.setdefault(u, []).append(w)
                    adj.setdefault(w, []).append(u)
                vis, comps = set(), []
                for u in adj:
                    if u not in vis:
                        stk, cnt = [u], 0
                        vis.add(u)
                        while stk:
                            cur = stk.pop(); cnt += 1
                            for nb in adj[cur]:
                                if nb not in vis:
                                    vis.add(nb); stk.append(nb)
                        comps.append(cnt)
                link0_type = sorted(comps)
            results[label].append({"v4": v4, "v5": v5, "V": V, "F": F, "status": status, "link0_comps": link0_type})
    return results


def audit_branchA_local_parseval_pruning() -> dict:
    """Audit S_2 = 90 Branch A intersecting clean-pair embeddings against Local Parseval Energy:
      E_{ij} + E_{ik} - E_{ijk} <= E_i - z_i^2 = 54 + 6*z_i - z_i^2 + R_i  (for isolated i, delta_i = 0)!
      Wait: in S_2 = 90, R(f) = 16!
      For an isolated coordinate i with z_i in {1, 2} (or even with anomalies containing i):
        z_i = 1 => 54 + 6 - 1 = 59; z_i = 2 => 54 + 12 - 4 = 62;
        z_i = 0 => 54 + 0 - 0 + 2 = 56 (r_i = 2); z_i = 3 => 54 + 18 - 9 + 2 = 65!
      And R_i <= R(f) = 16!
      Let's compute the EXACT values of E_{ij} + E_{ik} - E_{ijk} across ALL 51 link-compatible pairs
      and see how tight the energy budget is!
    """
    t10 = json.loads((ROOT / "work" / "tier10-trackA" / "tier10_trackA_audit.json").read_text(encoding="utf-8"))
    ba = t10["branch_a_embeddings"]
    # Wait: let's inspect the keys of branch_a_embeddings!
    print("\n=== Branch A Tier-10 Keys ===")
    for k, v in ba.items():
        print(f"  {k}: {type(v).__name__} len={len(v) if isinstance(v, (list, dict)) else v}")
    return {"keys": list(ba.keys())}


def test_branchB_8block_covering_and_matching() -> dict:
    """Check what minimum & maximum N_0^I (isolated clean pairs), defect incidences D,
    and maximum hitting-set count occur across valid 8-block Branch B + FAC coverings A!
    Wait: can we test via MILP whether ANY 8-block covering A on [14] exists with D = 4, 3, 2?!
    Remember:
      - |A| = 8 five-sets on [14] (I = {0..11}, defects = {12, 13}).
      - Every i in I has deg >= 3.
      - d_12 >= 1, d_13 >= 1 (FAC).
      - Uncovered pairs in I form a MATCHING (for every i in I, at most 1 j in I\{i} is uncovered with i)!
    Let's check for EACH D in {2, 3, 4} and EACH N_0^I in {1..6} whether such an 8-block hypergraph A exists!
    """
    # Variables:
    #   x_{b, v} in {0, 1} for block b in 0..7, vertex v in 0..13 (112 vars)
    #   y_{b, i, j} in {0, 1} for b in 0..7, 0 <= i < j < 12 (8 * 66 = 528 vars): y <= x_{b,i}, y <= x_{b,j}
    #   u_{i, j} in {0, 1} for 0 <= i < j < 12 (66 vars): u_{i,j} = 1 iff pair {i, j} is UNCOVERED (clean pair!)
    #     sum_b y_{b,i,j} + u_{i,j} >= 1
    #   Matching constraint: for each i in 0..11, sum_{j != i} u_{i,j} <= 1!
    #   Exact block size: sum_{v=0}^{13} x_{b, v} == 5.
    #   Symmetry breaking on blocks: sum_{v<12} x_{b,v} non-increasing, etc.
    pairs = list(itertools.combinations(range(12), 2))
    pair_idx = {p: idx for idx, p in enumerate(pairs)}
    n_x = 8 * 14
    n_y = 8 * 66
    n_u = 66
    n_vars = n_x + n_y + n_u

    def x_id(b: int, v: int) -> int:
        return b * 14 + v

    def y_id(b: int, pi: int) -> int:
        return n_x + b * 66 + pi

    def u_id(pi: int) -> int:
        return n_x + n_y + pi

    rows, cols, vals, lb, ub = [], [], [], [], []
    rid = 0

    def add_row(terms: list[tuple[int, float]], lo: float, hi: float) -> None:
        nonlocal rid
        for c, v in terms:
            rows.append(rid); cols.append(c); vals.append(v)
        lb.append(lo); ub.append(hi); rid += 1

    # Block sizes == 5
    for b in range(8):
        add_row([(x_id(b, v), 1.0) for v in range(14)], 5.0, 5.0)

    # FAC on defects 12, 13
    add_row([(x_id(b, 12), 1.0) for b in range(8)], 1.0, 8.0)
    add_row([(x_id(b, 13), 1.0) for b in range(8)], 1.0, 8.0)

    # Isolated vertex degrees >= 3
    for i in range(12):
        add_row([(x_id(b, i), 1.0) for b in range(8)], 3.0, 8.0)

    # y_{b, i, j} <= x_{b, i} and y_{b, i, j} <= x_{b, j}
    for b in range(8):
        for pi, (i, j) in enumerate(pairs):
            add_row([(y_id(b, pi), 1.0), (x_id(b, i), -1.0)], -np.inf, 0.0)
            add_row([(y_id(b, pi), 1.0), (x_id(b, j), -1.0)], -np.inf, 0.0)

    # Covering: sum_b y_{b, i, j} + u_{i, j} >= 1
    for pi in range(66):
        add_row([(y_id(b, pi), 1.0) for b in range(8)] + [(u_id(pi), 1.0)], 1.0, np.inf)

    # Matching on uncovered pairs: for each i in 0..11, sum_{j != i} u_{i, j} <= 1
    for i in range(12):
        terms = [(u_id(pair_idx[(min(i, j), max(i, j))]), 1.0) for j in range(12) if j != i]
        add_row(terms, 0.0, 1.0)

    # Symmetry breaking: blocks ordered by size in I (descending)
    for b in range(7):
        terms = [(x_id(b, v), 1.0) for v in range(12)] + [(x_id(b + 1, v), -1.0) for v in range(12)]
        add_row(terms, 0.0, np.inf)

    # Now check feasibility for D = sum_{b} (x_{b,12} + x_{b,13}) in {2, 3, 4} AND min/max N_0^I!
    res_by_D = {}
    for D in (2, 3, 4):
        r2, c2, v2, lb2, ub2 = list(rows), list(cols), list(vals), list(lb), list(ub)
        for b in range(8):
            r2.append(rid); c2.append(x_id(b, 12)); v2.append(1.0)
            r2.append(rid); c2.append(x_id(b, 13)); v2.append(1.0)
        lb2.append(float(D)); ub2.append(float(D))
        A = csc_matrix((v2, (r2, c2)), shape=(rid + 1, n_vars))
        # Minimize N_0^I = sum u_{i, j}
        c_min = np.zeros(n_vars)
        for pi in range(66):
            c_min[u_id(pi)] = 1.0
        t0 = time.time()
        r_min = milp(
            c=c_min,
            integrality=np.ones(n_vars),
            bounds=Bounds(np.zeros(n_vars), np.ones(n_vars)),
            constraints=LinearConstraint(A, lb2, ub2),
            options={"time_limit": 10.0, "disp": False},
        )
        dt = time.time() - t0
        status = "SAT" if r_min.status == 0 else ("UNSAT" if r_min.status == 2 else f"OTHER({r_min.status})")
        blocks = None
        min_clean = None
        if r_min.status == 0 and r_min.x is not None:
            min_clean = int(round(r_min.fun))
            blocks = [[v for v in range(14) if r_min.x[x_id(b, v)] > 0.5] for b in range(8)]
        res_by_D[D] = {"status": status, "min_N0_I": min_clean, "elapsed": round(dt, 3), "sample_blocks": blocks}
        print(f"  Branch B + FAC 8-block hypergraph D={D}: status={status}, min_N0_I={min_clean} ({dt:.2f}s)")
        if blocks:
            print(f"    sample blocks: {blocks}")
    return res_by_D


def main() -> None:
    print("=== 1. Deg-3 (+1) & Deg-3 (-2) R_{ij}=2 Complexes ===")
    d3 = check_deg3_r2_complexes()
    for k, lst in d3.items():
        print(f"  {k}:")
        for item in lst:
            print(f"    {item}")

    print("\n=== 2. Branch A Tier-10 Summary ===")
    ba = audit_branchA_local_parseval_pruning()

    print("\n=== 3. Branch B + FAC 8-Block Covering Hypergraph Existence (D in {2,3,4}) ===")
    bb8 = test_branchB_8block_covering_and_matching()

    out = {"deg3_r2": d3, "branchA_keys": ba, "branchB_8block_D": bb8}
    (OUT_DIR / "tier12_branchB_kill_probe.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
