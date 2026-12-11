#!/usr/bin/env python3
"""Tier-9 P0 Track A Multi-Pair & Intersecting Manifold Combinatorial Audit:
1. S_2 = 90 Branch B Hypergraph Classification:
   Under Full-Anomaly-Coverage (all 14 coords have R_v >= 2) and NO intersecting clean pairs
   on the 12 isolated vertices I (so Clean-Pair graph Q on I is a matching, <= 6 edges):
   - Exactly 8 minimal anomalies (r_T = 2 each), n_1 = 0, n_3 <= 1, n_5 >= 7.
   - Check via exact MILP / backtrack whether ANY valid 8-block hypergraph exists!
2. S_2 = 90 Branch A Link-Compatible Pairs (K_{ij}, K_{ik}):
   Classify all compatible pairs among the 7 closed 2-manifolds sharing an empty link,
   C_4 link, or C_5 link (link_{K_{ij}}(k) = link_{K_{ik}}(j)).
3. S_2 = 91 Low-Anomaly Pair Graph Bounds:
   Verify 2*N_0 + N_2 >= 42, N_0 + N_2 >= 21, max-degree >= 3 (and >= 6 if N_0 = 0).
"""

from __future__ import annotations

import json
import math
from itertools import combinations
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

ROOT = Path(__file__).resolve().parents[1]
MANIFOLD_JSON = ROOT / "work" / "tier6-audit" / "tier6_manifold_euler_audit.json"
OUT_DIR = ROOT / "work" / "tier9-trackA"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def analyze_s90_branch_B() -> dict[str, Any]:
    """Analyze whether ANY 8-block Branch B anomaly-support hypergraph exists on 12 isolated
    vertices I = {0..11} and 2 defect endpoints D = {12, 13}:
      - 8 blocks T_0..T_7, each of size in {3, 5}, with n_3 <= 1 (so either (5^8) or (3, 5^7)).
      - Every vertex in D={12, 13} is in >= 1 block (Full-Anomaly-Coverage on defect endpoints).
      - Every vertex in I={0..11} has AT MOST ONE clean partner in I (Clean-Pair graph Q on I
        has max degree <= 1, i.e., for every i in I, at least 10 of the 11 other vertices j in I
        share at least one block T_r with i!).
    Also check the UNCONDITIONAL version (without Full-Anomaly-Coverage on D={12,13}, so all
    8 blocks can lie purely inside I with sizes 5^8!).
    """
    # Exact check of pair-coverage bounds for all (n_3, |T_r cap I| profiles)
    # Let s_r = |T_r cap I| <= 5 for r = 0..7.
    # For each i in I, let d_i = #{r : i in T_r}. Since each block gives at most s_r - 1 neighbors,
    # Wait: even simpler! Every pair {i, j} in I is either covered (>=1 block) or clean (edge of Q).
    # In Branch B, Q has max degree <= 1 on 12 vertices => |E(Q)| <= 6 => covered pairs >= 60!
    # Check maximum possible covered pairs = sum_r C(s_r, 2) minus overlaps!
    results: dict[str, Any] = {}

    for mode, block_sizes, need_D in [
        ("conditional_n3eq1_n5eq7", [3, 5, 5, 5, 5, 5, 5, 5], True),
        ("conditional_n3eq0_n5eq8", [5, 5, 5, 5, 5, 5, 5, 5], True),
        ("unconditional_all_in_I_5x8", [5, 5, 5, 5, 5, 5, 5, 5], False),
    ]:
        # Test exact feasibility via compact MILP!
        # Variables:
        #   x[r, v] in {0, 1} for r in 0..7, v in 0..13  (112 binary vars)
        #   y[r, p] in {0, 1} for r in 0..7, p in 0..65  (528 binary vars: pair p=(i,j) subset T_r)
        #   q[p] in {0, 1} for p in 0..65                (66 binary vars: pair p is CLEAN, i.e. uncovered!)
        pairs = list(combinations(range(12), 2))
        nP = len(pairs)  # 66
        nR = 8
        nV = 14
        off_x = 0
        off_y = nR * nV  # 112
        off_q = off_y + nR * nP  # 112 + 528 = 640
        nVar = off_q + nP  # 706

        eq_rows, eq_rhs = [], []
        ub_rows, ub_rhs = [], []

        # 1. Exact block sizes sum_v x[r, v] = block_sizes[r]
        for r in range(nR):
            row = np.zeros(nVar)
            for v in range(nV):
                row[off_x + r * nV + v] = 1.0
            eq_rows.append(row)
            eq_rhs.append(float(block_sizes[r]))

        # 2. If need_D: vertices 12 and 13 each covered >= 1 time!
        if need_D:
            for d_v in (12, 13):
                row = np.zeros(nVar)
                for r in range(nR):
                    row[off_x + r * nV + d_v] = -1.0
                ub_rows.append(row)
                ub_rhs.append(-1.0)
        else:
            # Force vertices 12, 13 unused (pure I)
            for d_v in (12, 13):
                for r in range(nR):
                    row = np.zeros(nVar)
                    row[off_x + r * nV + d_v] = 1.0
                    eq_rows.append(row)
                    eq_rhs.append(0.0)

        # 3. Every i in I covered >= 3 times (necessary since each block has <=4 other vertices in I, 2*4=8 < 10!)
        for i in range(12):
            row = np.zeros(nVar)
            for r in range(nR):
                row[off_x + r * nV + i] = -1.0
            ub_rows.append(row)
            ub_rhs.append(-3.0)

        # 4. Pair containment: y[r, p] <= x[r, i] and y[r, p] <= x[r, j]
        for r in range(nR):
            for pi, (i, j) in enumerate(pairs):
                yi = off_y + r * nP + pi
                r1 = np.zeros(nVar)
                r1[yi] = 1.0
                r1[off_x + r * nV + i] = -1.0
                r2 = np.zeros(nVar)
                r2[yi] = 1.0
                r2[off_x + r * nV + j] = -1.0
                ub_rows.extend([r1, r2])
                ub_rhs.extend([0.0, 0.0])

        # 5. Clean pair indicator: q[p] + sum_r y[r, p] >= 1  =>  -q[p] - sum_r y[r, p] <= -1
        for pi in range(nP):
            row = np.zeros(nVar)
            row[off_q + pi] = -1.0
            for r in range(nR):
                row[off_y + r * nP + pi] = -1.0
            ub_rows.append(row)
            ub_rhs.append(-1.0)

        # 6. NO INTERSECTING CLEAN PAIRS: for every i in I, sum_{p ni i} q[p] <= 1!
        for i in range(12):
            row = np.zeros(nVar)
            for pi, (a, b) in enumerate(pairs):
                if a == i or b == i:
                    row[off_q + pi] = 1.0
            ub_rows.append(row)
            ub_rhs.append(1.0)

        # Symmetry breaking: if block_sizes are equal, break on first block containing 0,1,2,3,4
        lb = np.zeros(nVar)
        ub = np.ones(nVar)
        # WLOG last block (size 5) contains vertex 0; if need_D and all size 5, block 0 contains 12!
        if need_D:
            lb[off_x + 0 * nV + 12] = 1.0

        # Objective: minimize sum q[p] (actually check feasibility first, and minimize #clean pairs!)
        c_obj = np.zeros(nVar)
        c_obj[off_q:] = 1.0

        res = milp(
            c=c_obj,
            integrality=np.ones(nVar),
            bounds=Bounds(lb, ub),
            constraints=[
                LinearConstraint(np.array(eq_rows), np.array(eq_rhs), np.array(eq_rhs)),
                LinearConstraint(np.array(ub_rows), -np.inf, np.array(ub_rhs)),
            ],
            options={"time_limit": 20.0},
        )
        rec: dict[str, Any] = {
            "mode": mode,
            "block_sizes": block_sizes,
            "need_D": need_D,
            "status": int(res.status),
            "feasible": bool(res.success),
            "message": res.message,
        }
        if res.success:
            blocks = []
            for r in range(nR):
                blocks.append([v for v in range(nV) if res.x[off_x + r * nV + v] > 0.5])
            clean_edges = [
                list(pairs[pi]) for pi in range(nP) if res.x[off_q + pi] > 0.5
            ]
            rec["min_clean_pairs"] = len(clean_edges)
            rec["example_blocks"] = blocks
            rec["example_clean_matching"] = clean_edges
        print(
            f"  Branch B [{mode}]: status={rec['status']} feasible={rec['feasible']} "
            + (
                f"min_clean_pairs={rec['min_clean_pairs']} blocks={rec['example_blocks']}"
                if rec["feasible"]
                else rec["message"]
            )
        )
        results[mode] = rec

    return results


def analyze_link_compatible_manifold_pairs() -> dict[str, Any]:
    """Classify all link-compatible pairs (K_{ij}, K_{ik}) among the 7 closed 2-manifolds
    according to shared link type: empty (inactive), C_4 (deg-4 vertex), or C_5 (deg-5 vertex).
    """
    data = json.loads(MANIFOLD_JSON.read_text(encoding="utf-8"))
    manifolds = data["manifolds"]
    info = []
    for m in manifolds:
        n_inact = 12 - m["v"]
        info.append(
            {
                "id": m["id"],
                "v": m["v"],
                "n_inact": n_inact,
                "n4": m["n4"],
                "n5": m["n5"],
            }
        )

    # Count unordered pairs {M1, M2} (with M1 <= M2) compatible via empty, C4, or C5 link!
    compat = {"empty": [], "C4": [], "C5": []}
    for i in range(len(info)):
        for j in range(i, len(info)):
            a, b = info[i], info[j]
            if a["n_inact"] > 0 and b["n_inact"] > 0:
                compat["empty"].append([a["id"], b["id"]])
            if a["n4"] > 0 and b["n4"] > 0:
                compat["C4"].append([a["id"], b["id"]])
            if a["n5"] > 0 and b["n5"] > 0:
                compat["C5"].append([a["id"], b["id"]])
    return {
        "manifold_vertex_types": info,
        "compatible_unordered_pairs_count": {k: len(v) for k, v in compat.items()},
        "compatible_unordered_pairs": compat,
    }


def verify_s91_low_anomaly_bounds() -> dict[str, Any]:
    """Verify S_2 = 91 low-anomaly pair bounds: 2 N_0 + N_2 >= 42, N_0 + N_2 >= 21,
    and graph degree lower bounds (exists vertex of deg >= 3; if N_0 = 0, exists deg >= 6).
    """
    # Check ALL nonnegative integers (N_0, N_2) with N_0 + N_2 <= 91 and 2*N_2 + 4*(91 - N_0 - N_2) <= 280
    min_sum = 999
    min_2n0_n2 = 999
    min_deg_any = 999
    min_deg_no_clean = 999
    for n0 in range(92):
        for n2 in range(92 - n0):
            if 2 * n2 + 4 * (91 - n0 - n2) <= 280:
                min_sum = min(min_sum, n0 + n2)
                min_2n0_n2 = min(min_2n0_n2, 2 * n0 + n2)
                # Average degree = 2*(n0 + n2)/14 => max degree >= ceil(2*(n0+n2)/14)
                d_max_lb = math.ceil(2 * (n0 + n2) / 14)
                min_deg_any = min(min_deg_any, d_max_lb)
                if n0 == 0:
                    min_deg_no_clean = min(min_deg_no_clean, d_max_lb)
    assert (
        min_2n0_n2 == 42
        and min_sum == 21
        and min_deg_any == 3
        and min_deg_no_clean == 6
    )
    return {
        "min_2N0_plus_N2": min_2n0_n2,
        "min_N0_plus_N2": min_sum,
        "min_max_degree_general": min_deg_any,
        "min_max_degree_if_N0_eq_0": min_deg_no_clean,
    }


def main() -> None:
    print("=== Tier-9 Track A Multi-Pair & Intersecting Manifold Audit ===")
    print("\n[1] S_2 = 90 Branch B (No Intersecting Clean Pairs) Hypergraph Existence:")
    branch_b = analyze_s90_branch_B()

    print("\n[2] S_2 = 90 Branch A Link-Compatible Manifold Pairs:")
    compat = analyze_link_compatible_manifold_pairs()
    print(
        "  Compatible unordered manifold pairs:",
        compat["compatible_unordered_pairs_count"],
    )

    print("\n[3] S_2 = 91 Low-Anomaly Pair Graph Bounds:")
    s91 = verify_s91_low_anomaly_bounds()
    print("  Verified S_2 = 91 bounds:", s91)

    report = {
        "s90_branch_B_hypergraph": branch_b,
        "s90_branch_A_link_compatible_pairs": compat,
        "s91_low_anomaly_bounds": s91,
    }
    out_path = OUT_DIR / "tier9_trackA_multipair_audit.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
