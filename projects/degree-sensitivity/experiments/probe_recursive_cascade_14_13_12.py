"""Test the Recursive Restriction Double-Counting Obstruction (`14 -> 13 -> 12 -> 11`)!

Step 1: Verify whether S13_ISO = [0, 13, 72, 141, 96, 42, 336, 882, 1056, 681, 232, 33, 0, 0]
        is IMPOSSIBLE for ALL 13-vertex defect graphs (ALL delta in 0..6, not just 6K_2+K_1!),
        via `max S12[11] <= 5 => sum <= 65 < 66`!
Step 2: For ALL 559 unique 13-variable profiles encountered across the 150 surviving (14, 5) profiles,
        test whether EACH 13-variable profile S13 can be decomposed into 13 valid LP-12-feasible
        12-variable integer profiles summing to [(13-k) * S13[k]] (with edge count |E| = 78 - S13[2]
        so sum delta_w = 2 * (78 - S13[2]))!!
Step 3: Propagate the surviving 13-variable profiles BACK UP to all 150 (14, 5) profiles (testing
        BOTH isolated-vertex existence AND full 14-vertex double-counting across all 114 defect graphs)!

100% SOUND: Zero symmetry assumption! Every restriction f|_{x_i=0} of a normalized (n, 5) function
is unconditionally a normalized (n-1, 5) function, and sum_{i=1}^n S_k(f|_{x_i=0}) = (n-k) S_k(f)!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import build_binomial_terwilliger  # noqa: E402
from probe_s85_cascade_13_to_12 import enumerate_n_to_nm1_splits  # noqa: E402

AUDIT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-profile-audit" / "tier2_240_profile_audit.json"
OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph" / "recursive_cascade_14_13_12.json"


def make_lp_checker(n: int):
    m = build_binomial_terwilliger(n, 5, j_slices=list(range(2, n)))
    cache: dict[tuple[int, ...], bool] = {}

    def check(S: list[int]) -> bool:
        key = tuple(S)
        if key not in cache:
            p = [S[k] / math.comb(n, k) for k in range(n + 1)]
            er, ec, ev, eb = [], [], [], []
            for ri, k in enumerate((2, 3, 4, 5)):
                pv, pc = m.p_form[k]
                for col, v in pv.items():
                    er.append(ri); ec.append(col); ev.append(v)
                eb.append(p[k] - pc)
            A_eq = vstack([m.a_eq, csc_matrix((ev, (er, ec)), shape=(4, m.nvars))], format="csc")
            b_eq = np.concatenate([m.b_eq, np.array(eb, dtype=np.float64)])
            res = linprog(c=np.zeros(m.nvars), A_ub=m.a_ub, b_ub=m.b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
            cache[key] = bool(res.success)
        return cache[key]

    return check, cache


def is_S13_surviving_13_to_12(S13: list[int], check12) -> tuple[bool, int, int]:
    """Check if a normalized (13, 5) profile S13 admits ANY valid 13-vertex multiset of LP12-feasible
    12-var profiles summing to [(13-k) * S13[k]] with total defect degree sum == 2 * (78 - S13[2])!
    Note: We don't even restrict to graphical degree sequences — if even an arbitrary multiset of
    deltas in 0..|E| summing to 2|E| fails, S13 is UNCONDITIONALLY IMPOSSIBLE!
    """
    m_edges = 78 - S13[2]
    max_d = min(12, m_edges)
    # Also check: in any graph with m_edges edges on 13 vertices, at least max(0, 13 - 2*m_edges) vertices have delta=0!
    min_iso = max(0, 13 - 2 * m_edges)

    cands: list[tuple[int, list[int]]] = []
    for delta in range(max_d + 1):
        for S0, S1 in enumerate_n_to_nm1_splits(S13, delta):
            if not check12(S0):
                continue
            # Also if S1[11] == 0 and S1[12] == 1: antipodal G1 is normalized (12, 5)!
            if S1[12] == 1 and S1[11] == 0:
                G1 = [math.comb(12, k) - S1[12 - k] for k in range(13)]
                if not check12(G1):
                    continue
            cands.append((delta, S0))

    if not cands:
        return False, 0, 0
    nv = len(cands)
    target = [(13 - k) * S13[k] for k in range(13)]
    rows, cols, vals, lhs, rhs = [], [], [], [], []
    r = 0
    # sum x_i == 13
    for i in range(nv):
        rows.append(r); cols.append(i); vals.append(1.0)
    lhs.append(13.0); rhs.append(13.0); r += 1
    # sum x_i * delta_i == 2 * m_edges
    for i, (d_i, _) in enumerate(cands):
        rows.append(r); cols.append(i); vals.append(float(d_i))
    lhs.append(float(2 * m_edges)); rhs.append(float(2 * m_edges)); r += 1
    # sum_{delta_i == 0} x_i >= min_iso
    if min_iso > 0:
        for i, (d_i, _) in enumerate(cands):
            if d_i == 0:
                rows.append(r); cols.append(i); vals.append(1.0)
        lhs.append(float(min_iso)); rhs.append(13.0); r += 1
    # Layer-sum double-counting for k = 3, 4, 5, 11, 12
    for k in (3, 4, 5, 11, 12):
        for i, (_, s0) in enumerate(cands):
            rows.append(r); cols.append(i); vals.append(float(s0[k]))
        lhs.append(float(target[k])); rhs.append(float(target[k])); r += 1

    A = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    res = milp(
        c=np.zeros(nv),
        integrality=np.ones(nv, dtype=int),
        bounds=Bounds(np.zeros(nv), np.full(nv, 13.0)),
        constraints=LinearConstraint(A, lhs, rhs),
    )
    max_s11 = max(s0[11] for _, s0 in cands)
    return bool(res.success), len(cands), max_s11


def main() -> int:
    t0 = time.perf_counter()
    check13, cache13 = make_lp_checker(13)
    check12, cache12 = make_lp_checker(12)

    print("=== Step 1: Unconditional 13 -> 12 Check on S13_ISO (S_2 = 85 Isolated Vertex!) ===", flush=True)
    S13_ISO = [0, 13, 72, 141, 96, 42, 336, 882, 1056, 681, 232, 33, 0, 0]
    for delta in range(7):
        ok = [s0 for s0, _ in enumerate_n_to_nm1_splits(S13_ISO, delta) if check12(s0)]
        max11 = max((s[11] for s in ok), default=-1)
        print(f"  S13_ISO delta={delta}: {len(ok):2d} LP12-feas splits | max S12[11] = {max11}", flush=True)
    feas_iso, nc_iso, max11_iso = is_S13_surviving_13_to_12(S13_ISO, check12)
    print(f"  >>> S13_ISO UNCONDITIONALLY FEASIBLE UNDER 13->12? {feas_iso} (cands={nc_iso}, max_S12[11]={max11_iso}, 13*max={13*max11_iso} vs 2*33=66)!!", flush=True)

    print("\n=== Step 2: Running 14 -> 13 -> 12 Recursive Cascade Across ALL 150 Surviving (14, 5) Profiles ===", flush=True)
    audit = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))
    surviving = audit["surviving_profiles"]

    s13_cascade_cache: dict[tuple[int, ...], bool] = {}

    def is_S13_valid_deep(S13: list[int]) -> bool:
        key = tuple(S13)
        if key not in s13_cascade_cache:
            if not check13(S13):
                s13_cascade_cache[key] = False
            else:
                ok, _, _ = is_S13_surviving_13_to_12(S13, check12)
                s13_cascade_cache[key] = ok
        return s13_cascade_cache[key]

    by_s2 = defaultdict(lambda: {"before": 0, "killed_iso_deep": 0, "killed_dc_deep": 0, "after": 0})
    surviving_deep = []
    killed_profiles = []

    for idx, S in enumerate(surviving):
        s2 = S[2]
        m_edges = 91 - s2
        min_iso = max(0, 14 - 2 * m_edges)
        by_s2[s2]["before"] += 1

        # First quick test: isolated vertex (delta=0) must have at least 1 deep-valid split!
        iso_ok = []
        for S0, S1 in enumerate_n_to_nm1_splits(S, 0):
            if not is_S13_valid_deep(S0):
                continue
            if S1[13] == 1 and S1[12] == 0:
                G1 = [math.comb(13, k) - S1[13 - k] for k in range(14)]
                if not is_S13_valid_deep(G1):
                    continue
            iso_ok.append(S0)

        if not iso_ok:
            by_s2[s2]["killed_iso_deep"] += 1
            killed_profiles.append({"S": S, "reason": "no_deep_valid_isolated_vertex_split"})
            continue

        # Full 14-vertex multiset double-counting using deep-valid 13-var splits!
        cands14: list[tuple[int, list[int]]] = [(0, s0) for s0 in iso_ok]
        for delta in range(1, m_edges + 1):
            for S0, S1 in enumerate_n_to_nm1_splits(S, delta):
                if not is_S13_valid_deep(S0):
                    continue
                if S1[13] == 1 and S1[12] == 0:
                    G1 = [math.comb(13, k) - S1[13 - k] for k in range(14)]
                    if not is_S13_valid_deep(G1):
                        continue
                cands14.append((delta, S0))

        nv = len(cands14)
        target = [(14 - k) * S[k] for k in range(14)]
        rows, cols, vals, lhs, rhs = [], [], [], [], []
        r = 0
        for i in range(nv):
            rows.append(r); cols.append(i); vals.append(1.0)
        lhs.append(14.0); rhs.append(14.0); r += 1
        for i, (d_i, _) in enumerate(cands14):
            rows.append(r); cols.append(i); vals.append(float(d_i))
        lhs.append(float(2 * m_edges)); rhs.append(float(2 * m_edges)); r += 1
        for i, (d_i, _) in enumerate(cands14):
            if d_i == 0:
                rows.append(r); cols.append(i); vals.append(1.0)
        lhs.append(float(min_iso)); rhs.append(14.0); r += 1
        for k in (3, 4, 5, 12, 13):
            for i, (_, s0) in enumerate(cands14):
                rows.append(r); cols.append(i); vals.append(float(s0[k]))
            lhs.append(float(target[k])); rhs.append(float(target[k])); r += 1
        A = csc_matrix((vals, (rows, cols)), shape=(r, nv))
        res = milp(
            c=np.zeros(nv),
            integrality=np.ones(nv, dtype=int),
            bounds=Bounds(np.zeros(nv), np.full(nv, 14.0)),
            constraints=LinearConstraint(A, lhs, rhs),
        )
        if not res.success:
            by_s2[s2]["killed_dc_deep"] += 1
            killed_profiles.append({"S": S, "reason": "14_to_13_to_12_double_counting_infeasible"})
        else:
            by_s2[s2]["after"] += 1
            surviving_deep.append(S)

        if (idx + 1) % 30 == 0:
            print(f"  Progress: {idx+1}/{len(surviving)} | killed so far={len(killed_profiles)} | s13_cache={len(s13_cascade_cache)} s12_cache={len(cache12)}", flush=True)

    print(f"\n=== SUMMARY OF 14 -> 13 -> 12 RECURSIVE CASCADE ===", flush=True)
    print(f"  Profiles before: {len(surviving)}", flush=True)
    print(f"  KILLED outright: {len(killed_profiles)}", flush=True)
    print(f"  SURVIVING:       {len(surviving_deep)}", flush=True)
    for s2 in range(85, 92):
        st = by_s2[s2]
        print(
            f"    S_2={s2}: {st['before']:2d} -> -{st['killed_iso_deep']:2d} iso, -{st['killed_dc_deep']:2d} dc -> {st['after']:2d}",
            flush=True,
        )
    print("\n  Killed profiles list:", flush=True)
    for kp in killed_profiles[:25]:
        print(f"    KILLED S_2={kp['S'][2]} S_3={kp['S'][3]} S_12={kp['S'][12]:2d} S_13={kp['S'][13]} ({kp['reason']})", flush=True)

    OUT_JSON.write_text(
        json.dumps(
            {
                "s13_iso_unconditional_feasible": feas_iso,
                "s13_iso_max_S12_11": max11_iso,
                "profiles_before": len(surviving),
                "profiles_killed": len(killed_profiles),
                "profiles_surviving": len(surviving_deep),
                "by_s2": {str(k): v for k, v in by_s2.items()},
                "killed_profiles": killed_profiles,
                "surviving_profiles": surviving_deep,
                "s13_tested": len(s13_cascade_cache),
                "s13_killed_by_13_to_12": sum(1 for k, v in s13_cascade_cache.items() if cache13.get(k, False) and not v),
                "s12_tested": len(cache12),
                "elapsed_sec": round(time.perf_counter() - t0, 3),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nCompleted in {time.perf_counter()-t0:.2f}s. Saved to {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
