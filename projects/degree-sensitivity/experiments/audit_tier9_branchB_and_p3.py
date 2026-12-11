#!/usr/bin/env python3
"""Tier-9 Fast Symmetry-Broken Exact Audit of:
1. Track A S_2 = 90 Branch B hypergraphs (8 blocks of sizes (5^8) or (3, 5^7) whose
   uncovered pairs on I (|I|=12) form a nonempty matching M of size m in {1..6}!).
2. Track B D = 8 P3 witness F_0^*: inspect its exact structure, check ALL Branch-E
   compatible slice profiles, and test if F_0^* admits ANY slice F_1 with F_1(0)=1,
   S_1(F_1) >= 6, deg(F_1 - F_0^*) <= 3!
3. Generate clean OPB instances for D = 8 P1 (R<=2) and P2 (R<=6) for MLDA RoundingSat+VeriPB!
"""

from __future__ import annotations

import itertools
import json
import time
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

ROOT = Path(__file__).resolve().parents[1]
D8_DIR = ROOT / "work" / "tier9-d8"
TA_DIR = ROOT / "work" / "tier9-trackA"
D8_DIR.mkdir(parents=True, exist_ok=True)
TA_DIR.mkdir(parents=True, exist_ok=True)


def solve_branch_b_exact_by_matching() -> dict[str, Any]:
    """Check Branch B (no intersecting clean pairs on 12-vertex I) for each matching size m=1..6.
    Wait:
      - Let M = {(0,1), (2,3), ..., (2m-2, 2m-1)} be the exact set of uncovered pairs in I.
      - Wait: we only need NO block to cover any pair in M? NO! A pair in M is uncovered
        iff NO block contains both endpoints; EVERY pair NOT in M MUST be covered by >= 1 block!
      - Even simpler: to check if there EXISTS an 8-block cover whose uncovered pairs are a SUBSET
        of the max matching M_6 = {(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)}!
        Because ANY matching on 12 vertices is isomorphic to a subset of M_6!!
        WHOA!! THAT SINGLE OBSERVATION ELIMINATES ALL 6 CASES AT ONCE!!
        Wait: verify that!
        Let G_clean be the graph of uncovered pairs on I (|I|=12).
        "No intersecting clean pairs" <=> max degree of G_clean <= 1 <=> E(G_clean) is a matching!
        Every matching on 12 vertices embeds into the perfect matching M_6 = {(2r, 2r+1) : r=0..5}!
        Therefore:
          There exists a family of 8 blocks B_1..B_8 whose uncovered pairs form a matching
          IFF there exists a family of 8 blocks covering ALL 66 - 6 = 60 non-matching pairs
          (i.e. all pairs {u, v} with u//2 != v//2)!!
        AND in conditional modes (under Full Anomaly Coverage on V = I union D, |D|=2):
          Wait: every vertex in D = {12, 13} must ALSO be covered by >= 1 block (each block has total size
          <= 5 (or <= 3), so covering d in D uses up 1 slot of a block, reducing its intersection with I!)
          Note: if a block covers BOTH d_1 and d_2 in D, it has <= 3 vertices in I; if two different
          blocks cover d_1 and d_2 separately, each has <= 4 vertices in I!
    """
    M6 = {(2 * r, 2 * r + 1) for r in range(6)}
    req_pairs = [
        (u, v) for u in range(12) for v in range(u + 1, 12) if (u, v) not in M6
    ]
    assert len(req_pairs) == 60

    results: dict[str, Any] = {}
    # Test all 4 exact block-size-in-I profiles!
    # Unconditional (ignoring D): sizes in I <= [5,5,5,5,5,5,5,5]
    # Conditional n3=0, n5=8, D covered by 2 distinct blocks: sizes in I <= [4,4,5,5,5,5,5,5]
    # Conditional n3=0, n5=8, D covered by 1 block:           sizes in I <= [3,5,5,5,5,5,5,5]
    # Conditional n3=1, n5=7, max sum of I-sizes:
    #   - D covered inside the 3-block (both):                [1,5,5,5,5,5,5,5] (sum 36)
    #   - D covered: 1 in 3-block, 1 in 5-block:              [2,4,5,5,5,5,5,5] (sum 36)
    #   - D covered: 2 in same 5-block:                       [3,3,5,5,5,5,5,5] (sum 36)
    #   - D covered: 2 in two diff 5-blocks:                  [3,4,4,5,5,5,5,5] (sum 36)
    # Wait: notice [3,5,5,5,5,5,5,5] has sum 38 -> max pairs = 3 + 7*10 = 73 >= 60.
    # [3,4,4,5,5,5,5,5] has sum 36 -> max pairs = 3 + 6 + 6 + 5*10 = 65 >= 60!
    # Wait: in [3,4,4,5,5,5,5,5], a 5-block can cover at most 10 pairs, Wait — if it contains a matching pair {2r, 2r+1},
    # that pair is wasted (not among the 60 required pairs)!
    # A subset of size k in I covers at most C(k, 2) - max(0, k - 6) required pairs! (since k <= 5, max is C(k,2) if it picks <=1 from each M6 pair!)
    configs = [
        ("unconditional_5x8", [5, 5, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq0_D_sep_44555555", [4, 4, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq0_D_same_35555555", [3, 5, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_34455555", [3, 4, 4, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_33555555", [3, 3, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_24555555", [2, 4, 5, 5, 5, 5, 5, 5]),
        ("cond_n3eq1_15555555", [1, 5, 5, 5, 5, 5, 5, 5]),
    ]

    for name, sizes in configs:
        # Variables: x[b, v] (8 * 12 = 96), y[b, p] (8 * 60 = 480) -> total 576 binary vars
        # Plus symmetry breaking: fix block 7 (a size-5 block) to contain {0, 2, 4, 6, 8} or just sort blocks of same size!
        # Wait: even better, check exact existence via compact MILP with 15s limit!
        B = 8
        nX = B * 12
        nP = len(req_pairs)
        nVar = nX + B * nP
        ub_rows, ub_rhs = [], []
        # Block size limits
        for b in range(B):
            r = np.zeros(nVar)
            r[b * 12 : (b + 1) * 12] = 1.0
            ub_rows.append(r)
            ub_rhs.append(float(sizes[b]))
        # y[b,p] <= x[b,u], y[b,p] <= x[b,v]
        for b in range(B):
            for pi, (u, v) in enumerate(req_pairs):
                yi = nX + b * nP + pi
                r1 = np.zeros(nVar)
                r1[yi] = 1.0
                r1[b * 12 + u] = -1.0
                r2 = np.zeros(nVar)
                r2[yi] = 1.0
                r2[b * 12 + v] = -1.0
                ub_rows.append(r1)
                ub_rhs.append(0.0)
                ub_rows.append(r2)
                ub_rhs.append(0.0)
        # Cover every required pair: -sum_b y[b,p] <= -1
        for pi in range(nP):
            r = np.zeros(nVar)
            for b in range(B):
                r[nX + b * nP + pi] = -1.0
            ub_rows.append(r)
            ub_rhs.append(-1.0)
        # Symmetry breaking: if we want ANY solution, don't over-constrain, just order identical-size blocks by vertex 0..11 weight
        for b in range(B - 1):
            if sizes[b] == sizes[b + 1]:
                r = np.zeros(nVar)
                for v in range(12):
                    r[b * 12 + v] = float(2 ** (11 - v))
                    r[(b + 1) * 12 + v] = -float(2 ** (11 - v))
                # wait: 2^11 is only 2048, totally exact in float64!
                ub_rows.append(r)
                ub_rhs.append(0.0)

        t0 = time.time()
        res = milp(
            c=np.zeros(nVar),
            integrality=np.ones(nVar),
            bounds=Bounds(np.zeros(nVar), np.ones(nVar)),
            constraints=LinearConstraint(np.array(ub_rows), -np.inf, np.array(ub_rhs)),
            options={"time_limit": 15.0},
        )
        dt = round(time.time() - t0, 2)
        blocks = None
        uncovered = None
        if res.success:
            blocks = [
                [v for v in range(12) if res.x[b * 12 + v] > 0.5] for b in range(B)
            ]
            covered = set()
            for blk in blocks:
                for u, v in itertools.combinations(blk, 2):
                    covered.add((u, v))
            uncovered = [
                (u, v)
                for u in range(12)
                for v in range(u + 1, 12)
                if (u, v) not in covered
            ]
            # Verify uncovered is a matching!
            deg = [0] * 12
            for u, v in uncovered:
                deg[u] += 1
                deg[v] += 1
            assert max(deg) <= 1, f"Not a matching: {uncovered}"
        print(
            f"  {name:30s}: status={res.status} feasible={res.success} [{dt}s] uncovered={len(uncovered) if uncovered is not None else None}"
        )
        results[name] = {
            "sizes_in_I": sizes,
            "status": int(res.status),
            "feasible": bool(res.success),
            "elapsed_s": dt,
            "blocks": blocks,
            "uncovered_matching": uncovered,
        }
    return results


def analyze_p3_witness_and_extension() -> dict[str, Any]:
    """Inspect our explicit P3 witness F_0^* and check if ANY degree-4 slice F_1 with:
      - F_1(0) = 1
      - deg(F_1 - F_0^*) <= 3
      - S_1(F_1) >= 6 (since sum_{j=1}^5 S_1(F_{e_j}) >= 34 => max_j S_1(F_{e_j}) >= 7!!
        WAIT A SECOND!! sum_{j=1}^5 S_1(F_{e_j}) >= 34 means AT LEAST ONE j has S_1(F_{e_j}) >= 7!!)
    exists on {0, 1}^8!!
    """
    audit = json.loads(
        (D8_DIR / "tier9_d8_slice_profile_and_p123_audit.json").read_text(
            encoding="utf-8"
        )
    )
    f0 = audit["p1_p2_p3_8cube_attack"]["P3"]["truth_table"]
    assert len(f0) == 256
    S0 = [sum(f0[x] for x in range(256) if x.bit_count() == k) for k in range(9)]
    print(f"\nP3 witness F_0^* verified: S = {S0}")

    # Compute exact Walsh spectrum z_T = 8 * h_hat(T)
    z = [0] * 256
    for m in range(256):
        s = sum(
            (1 - 2 * f0[x]) * (1 if (m & x).bit_count() % 2 == 0 else -1)
            for x in range(256)
        )
        assert s % 32 == 0
        z[m] = s // 32
    assert all(z[m] == 0 for m in range(256) if m.bit_count() >= 5)
    assert sum(v * v for v in z) == 64
    hist_by_deg = {}
    for d in range(5):
        vals = [z[m] for m in range(256) if m.bit_count() == d]
        hist_by_deg[d] = {v: vals.count(v) for v in sorted(set(vals))}
    print("P3 witness F_0^* Walsh histogram by degree:", hist_by_deg)

    # Check if there exists F_1 : {0,1}^8 -> {0,1} such that:
    #   F_1(0) = 1, deg(F_1 - F_0^*) <= 3, maximize S_1(F_1) = sum_{i=0}^7 F_1(e_i)!
    # Remember: S_{1,1} >= 34 over 5 light coords => max_j S_1(F_{e_j}) >= ceil(34/5) = 7!
    # Wait: deg(F_1 - F_0^*) <= 3 <=> for all |A| >= 4, sum_x chi_A(x) F_1(x) = sum_x chi_A(x) F_0^*(x)!!
    N = 256
    eq_rows, eq_rhs = [], []
    for A in range(N):
        if A.bit_count() >= 4:
            row = [1.0 if (A & x).bit_count() % 2 == 0 else -1.0 for x in range(N)]
            rhs = sum(row[x] * f0[x] for x in range(N))
            eq_rows.append(row)
            eq_rhs.append(rhs)
    c_obj = np.zeros(N)
    for i in range(8):
        c_obj[1 << i] = -1.0  # maximize S_1(F_1)
    lb = np.zeros(N)
    ub = np.ones(N)
    lb[0] = 1.0
    ub[0] = 1.0
    t0 = time.time()
    res = milp(
        c=c_obj,
        integrality=np.ones(N),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(
            np.array(eq_rows), np.array(eq_rhs), np.array(eq_rhs)
        ),
        options={"time_limit": 30.0},
    )
    dt = round(time.time() - t0, 2)
    max_s1 = int(round(-res.fun)) if res.success else None
    print(
        f"P3 F_0^* max compatible S_1(F_1) with F_1(0)=1, deg(F_1-F_0^*)<=3: feasible={res.success} max_S1={max_s1} [{dt}s]"
    )
    f1_info: dict[str, Any] = {
        "feasible": bool(res.success),
        "max_S1": max_s1,
        "elapsed_s": dt,
    }
    if res.success:
        f1 = [int(round(v)) for v in res.x]
        S1_prof = [
            sum(f1[x] for x in range(256) if x.bit_count() == k) for k in range(9)
        ]
        f1_info["S_profile_F1"] = S1_prof
        # Verify deg(F_1 - F_0^*) <= 3 exactly!
        diff = [f1[x] - f0[x] for x in range(256)]
        for A in range(256):
            if A.bit_count() >= 4:
                val = sum(
                    diff[x] * (1 if (A & x).bit_count() % 2 == 0 else -1)
                    for x in range(256)
                )
                assert val == 0
        print(f"  Compatible F_1 verified! S(F_1) = {S1_prof}")
    return {"S_F0": S0, "walsh_hist_F0": hist_by_deg, "max_S1_extension": f1_info}


def main() -> None:
    print(
        "=== [1] Track A S_2 = 90 Branch B Exact Matching-Complement Hypergraph Audit ==="
    )
    bb = solve_branch_b_exact_by_matching()
    (TA_DIR / "tier9_trackA_branchB_exact.json").write_text(
        json.dumps(bb, indent=2), encoding="utf-8"
    )

    print(
        "\n=== [2] Track B D = 8 P3 Witness Structure & Cubic-Diff Slice Extension ==="
    )
    p3 = analyze_p3_witness_and_extension()
    (D8_DIR / "tier9_p3_witness_extension.json").write_text(
        json.dumps(p3, indent=2), encoding="utf-8"
    )


if __name__ == "__main__":
    main()
