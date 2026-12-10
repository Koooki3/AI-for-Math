"""Recursive 13 -> 12 -> 11 Double-Counting + Terwilliger LP Cascade on S_2 = 85 (G_f = 6 K_2 + 2 K_1)!

We ALREADY proved that ANY (14, 5) function with S_2 = 85 MUST have:
  - Unique 14-var profile S14 = [0, 14, 85, 186, 150, 76, 567, 1716, 2436, 1926, 851, 178, 6, 0, 1]
  - Defect graph G_f = 6 K_2 + 2 K_1 (67/68 other graphs killed by n_2 + n_3 = 0!)
  - At the 2 isolated vertices u:  UNIQUE 13-var profile S13_iso  = [0, 13, 72, 141, 96, 42, 336, 882, 1056, 681, 232, 33, 0, 0]
  - At the 12 deg-1 vertices v:    UNIQUE 13-var profile S13_deg1 = [0, 13, 73, 147, 109, 50, 322, 854, 1042, 689, 245, 39, 1, 0]

Now descend ONE level (13 -> 12):
  1. Inside f_0^(u) (profile S13_iso, defect graph 6 K_2 + K_1 on 13 vertices):
     - 1 isolated vertex -> 12-var normalized (12, 5) with S_2 = 60, S_12 = 0
     - 12 deg-1 vertices -> 12-var normalized (12, 5) with S_2 = 61, S_12 = 0
     - Double-counting: 1 * S12_iso + sum_{12} S12_deg1 = [(13-k) * S13_iso[k]]!
  2. Inside f_0^(v) (profile S13_deg1, defect graph 5 K_2 + 3 K_1 on 13 vertices):
     - 3 isolated vertices (the 2 original iso + v's partner in G_f!) -> S_2 = 61, S_12 in {0, 1}
     - 10 deg-1 vertices -> S_2 = 62, S_12 in {0, 1}
     - Double-counting: sum_{3} S12_iso + sum_{10} S12_deg1 = [(13-k) * S13_deg1[k]]!
  3. PLUS cross-symmetry! When u is iso and v is deg-1, f_{00}^(u, v) is the SAME 12-var function
     whether we restrict u first then v, or v first then u!!
     So the 12-var profile of (iso, deg-1) MUST appear in BOTH (1)'s deg-1 set AND (2)'s iso set (with S_12 = 0)!!
"""
from __future__ import annotations

import math
import sys
import time
from fractions import Fraction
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

S13_ISO = [0, 13, 72, 141, 96, 42, 336, 882, 1056, 681, 232, 33, 0, 0]
S13_DEG1 = [0, 13, 73, 147, 109, 50, 322, 854, 1042, 689, 245, 39, 1, 0]


def enumerate_n_to_nm1_splits(S: list[int], delta: int) -> list[tuple[list[int], list[int]]]:
    """Enumerate all exact integer (S0[0..n-1], S1[0..n-1]) splits of a normalized (n, 5) profile S
    at a vertex of defect-graph degree delta (so S0[2] = S[2] - ((n-1) - delta))."""
    n = len(S) - 1
    m = n - 1
    Cm = [math.comb(m, k) for k in range(m + 1)]
    s0_2 = S[2] - (m - delta)
    if not (0 <= s0_2 <= Cm[2]):
        return []
    A0 = 0
    A1 = m
    A2 = s0_2 - (m - 1) * m
    lo3 = max(0, S[3] - Cm[2])
    hi3 = min(Cm[3], S[3])
    lo4 = max(0, S[4] - Cm[3])
    hi4 = min(Cm[4], S[4])
    s0_m_cands = [v for v in (0, 1) if 0 <= S[n - 1] - v <= m and 0 <= S[n] <= 1]
    # Wait: S0[m] + S1[m-1] = S[m], and S1[m] = S[n]!
    # So S0[m] in {0, 1} must satisfy 0 <= S[m] - S0[m] <= m!
    s0_m_cands = [v for v in (0, 1) if 0 <= S[m] - v <= m]

    out = []
    for s0_3 in range(lo3, hi3 + 1):
        A3 = s0_3 - (math.comb(m - 1, 2) * A1 + math.comb(m - 2, 1) * A2)
        for s0_4 in range(lo4, hi4 + 1):
            A4 = s0_4 - (
                math.comb(m - 1, 3) * A1
                + math.comb(m - 2, 2) * A2
                + math.comb(m - 3, 1) * A3
            )
            for s0_m in s0_m_cands:
                A5 = s0_m - (A0 + A1 + A2 + A3 + A4)
                A = [A0, A1, A2, A3, A4, A5]
                S0 = [
                    sum(math.comb(m - j, k - j) * A[j] for j in range(min(6, k + 1)))
                    for k in range(m + 1)
                ]
                if not all(0 <= S0[k] <= Cm[k] for k in range(m + 1)):
                    continue
                S1 = [S[k + 1] - S0[k + 1] for k in range(m)] + [S[n]]
                if not all(0 <= S1[k] <= Cm[k] for k in range(m + 1)):
                    continue
                # Verify deg(p1 - p0) <= 4
                q = [Fraction(S1[k] - S0[k], Cm[k]) for k in range(m + 1)]
                for k in range(m - 4):
                    d5 = sum(((-1) ** (5 - r)) * math.comb(5, r) * q[k + r] for r in range(6))
                    assert d5 == 0
                out.append((S0, S1))
    return out


def main() -> int:
    t0 = time.perf_counter()
    m12 = build_binomial_terwilliger(12, 5, j_slices=list(range(2, 12)))
    cache: dict[tuple[int, ...], bool] = {}

    def is_lp12_feas(S0: list[int]) -> bool:
        key = tuple(S0)
        if key not in cache:
            p0 = [S0[k] / math.comb(12, k) for k in range(13)]
            er, ec, ev, eb = [], [], [], []
            for ri, k in enumerate((2, 3, 4, 5)):
                pv, pc = m12.p_form[k]
                for col, v in pv.items():
                    er.append(ri); ec.append(col); ev.append(v)
                eb.append(p0[k] - pc)
            A_eq = vstack([m12.a_eq, csc_matrix((ev, (er, ec)), shape=(4, m12.nvars))], format="csc")
            b_eq = np.concatenate([m12.b_eq, np.array(eb, dtype=np.float64)])
            res = linprog(c=np.zeros(m12.nvars), A_ub=m12.a_ub, b_ub=m12.b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
            cache[key] = bool(res.success)
        return cache[key]

    print("=== 1. Inside S13_ISO (defect graph 6 K_2 + K_1 on 13 vertices) ===", flush=True)
    iso_d0 = [s0 for s0, _ in enumerate_n_to_nm1_splits(S13_ISO, 0) if is_lp12_feas(s0)]
    iso_d1 = [s0 for s0, _ in enumerate_n_to_nm1_splits(S13_ISO, 1) if is_lp12_feas(s0)]
    print(f"  S13_ISO -> delta=0 (1 vertex, S2=60): {len(iso_d0)} LP12-feas", flush=True)
    for s in iso_d0:
        print(f"    d0: {s}", flush=True)
    print(f"  S13_ISO -> delta=1 (12 vertices, S2=61): {len(iso_d1)} LP12-feas", flush=True)
    for s in iso_d1[:10]:
        print(f"    d1: {s}", flush=True)

    # Double-counting inside S13_ISO: 1 from iso_d0 + 12 from iso_d1 == [(13-k)*S13_ISO[k]]
    target_iso = [(13 - k) * S13_ISO[k] for k in range(13)]
    print(f"  Target sum inside S13_ISO (k=3,4,5,11,12): {[target_iso[k] for k in (3,4,5,11,12)]}", flush=True)

    print("\n=== 2. Inside S13_DEG1 (defect graph 5 K_2 + 3 K_1 on 13 vertices) ===", flush=True)
    deg1_d0 = [s0 for s0, _ in enumerate_n_to_nm1_splits(S13_DEG1, 0) if is_lp12_feas(s0)]
    deg1_d1 = [s0 for s0, _ in enumerate_n_to_nm1_splits(S13_DEG1, 1) if is_lp12_feas(s0)]
    print(f"  S13_DEG1 -> delta=0 (3 vertices, S2=61): {len(deg1_d0)} LP12-feas", flush=True)
    for s in deg1_d0[:10]:
        print(f"    d0: {s}", flush=True)
    print(f"  S13_DEG1 -> delta=1 (10 vertices, S2=62): {len(deg1_d1)} LP12-feas", flush=True)

    # Cross-consistency! Any (iso, deg1) pair must lie in BOTH iso_d1 AND deg1_d0!
    shared_iso_deg1 = [s for s in iso_d1 if s in deg1_d0]
    print(f"\n=== 3. Cross-consistent (iso, deg1) 12-var profiles: {len(shared_iso_deg1)} ===", flush=True)
    for s in shared_iso_deg1:
        print(f"    shared: {s}", flush=True)

    # Test double-counting inside S13_ISO using ONLY iso_d0 (1 vertex) and shared_iso_deg1 (12 vertices)!
    if iso_d0 and shared_iso_deg1:
        nv = len(iso_d0) + len(shared_iso_deg1)
        rows, cols, vals, rhs = [], [], [], []
        r = 0
        for i in range(len(iso_d0)):
            rows.append(r); cols.append(i); vals.append(1.0)
        rhs.append(1.0); r += 1
        for i in range(len(shared_iso_deg1)):
            rows.append(r); cols.append(len(iso_d0) + i); vals.append(1.0)
        rhs.append(12.0); r += 1
        for k in (3, 4, 5, 11, 12):
            for i, s in enumerate(iso_d0):
                rows.append(r); cols.append(i); vals.append(float(s[k]))
            for i, s in enumerate(shared_iso_deg1):
                rows.append(r); cols.append(len(iso_d0) + i); vals.append(float(s[k]))
            rhs.append(float(target_iso[k])); r += 1
        A = csc_matrix((vals, (rows, cols)), shape=(r, nv))
        res = milp(c=np.zeros(nv), integrality=np.ones(nv, dtype=int), bounds=Bounds(np.zeros(nv), np.full(nv, 12.0)), constraints=LinearConstraint(A, rhs, rhs))
        print(f"  S13_ISO double-counting feasible? {res.success} (status={res.status})", flush=True)
        if res.success:
            print("    solution:", [(int(round(v)), (iso_d0 + shared_iso_deg1)[i]) for i, v in enumerate(res.x) if v > 0.5], flush=True)
    else:
        print("  IMPOSSIBLE!! Empty iso_d0 or shared_iso_deg1!!", flush=True)

    print(f"Done in {time.perf_counter()-t0:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
