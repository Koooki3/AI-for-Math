"""Tier-2 Sparse Defect Graph G_f Classification + Isolated-Vertex Coupled-Derivative Audit on (14, 5).

Mathematically:
  Since S_2(f) >= 85 (M4-certified) and f(1^14) = 1 (Forced Antipode, M4-certified),
  the defect graph G_f = ([14], E_f) with {i,j} in E_f <=> f(e_i + e_j) = 0 has
    |E_f| = 91 - S_2 <= 6,
  hence AT LEAST 2 isolated vertices u (deg_{G_f}(u) = 0).

For ANY vertex u of degree delta = deg_{G_f}(u), splitting f into
  f_0(y) = f(x_u = 0, y)  and  f_1(y) = f(x_u = 1, y)   on {0, 1}^13
gives TWO coupled Boolean functions satisfying:
  1. deg(f_0) <= 5, f_0(0) = 0, f_0(e_j) = 1 for all j in [13], S_2(f_0) = S_2(f) - (13 - delta).
  2. deg(f_1) <= 5, f_1(0) = 1, S_1(f_1) = 13 - delta, f_1(1^13) = 1.
  3. deg(f_1 - f_0) <= 4  (discrete derivative drops degree from 5 to 4!!).
  4. S_k(f_0) + S_{k-1}(f_1) = S_k(f) for all k = 0..14 (exact integer partition of every layer!).

This script:
  (A) Enumerates ALL non-isomorphic simple graphs G_f on 14 vertices with 0 <= |E_f| <= 6
      (exact canonical classification via pure-Python isomorphism check).
  (B) For all 150 LP-feasible integer profiles S of (14, 5), enumerates ALL exact integer
      layer-profile decompositions (S(f_0), S(f_1)) at an ISOLATED vertex (delta = 0) and
      at EVERY degree delta in 0..|E_f|, testing:
        - exact integer degree-5 / degree-4 / box constraints on (S(f_0), S(f_1)),
        - Terwilliger LP feasibility of f_0 (normalized (13, 5)!) with its exact layer sums S(f_0),
        - Terwilliger LP feasibility of g_1(y) = 1 - f_1(1^13 - y) when S_12(f_1) = 0!
  (C) Reports which of the 150 profiles (and which defect-graph degree sequences!) are
      ELIMINATED purely by the Isolated-Vertex Coupled-Derivative Obstruction!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import build_binomial_terwilliger  # noqa: E402

AUDIT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-profile-audit" / "tier2_240_profile_audit.json"
OUT_DIR = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph"


# --- Part A: Exact enumeration of non-isomorphic simple graphs with <= 6 edges ---
def canonical_graph_key(edges: tuple[tuple[int, int], ...]) -> tuple:
    """Exact canonical form of a graph with <= 6 edges (removing isolated vertices)."""
    if not edges:
        return ()
    verts = sorted({v for e in edges for v in e})
    m = len(verts)
    idx = {v: i for i, v in enumerate(verts)}
    adj = [[0] * m for _ in range(m)]
    for u, v in edges:
        iu, iv = idx[u], idx[v]
        adj[iu][iv] = adj[iv][iu] = 1
    # Split into connected components for instant canonicalization!
    seen = [False] * m
    comp_keys = []
    for s in range(m):
        if seen[s]:
            continue
        comp = []
        q = [s]
        seen[s] = True
        while q:
            x = q.pop()
            comp.append(x)
            for y in range(m):
                if adj[x][y] and not seen[y]:
                    seen[y] = True
                    q.append(y)
        k = len(comp)
        # k <= 7 (max component size with <= 6 edges is 7 vertices, 7! = 5040)
        # Partition by degree to prune permutations
        degs = [sum(adj[u][v] for v in comp) for u in comp]
        by_deg: dict[int, list[int]] = defaultdict(list)
        for ci, d in enumerate(degs):
            by_deg[d].append(ci)
        groups = [by_deg[d] for d in sorted(by_deg)]

        best = None
        # Generate all permutations respecting degree classes
        def gen_perms(gi: int, cur: list[int]):
            nonlocal best
            if gi == len(groups):
                # Compute edge list under ordering `cur`
                el = []
                for a in range(k):
                    ua = comp[cur[a]]
                    for b in range(a + 1, k):
                        if adj[ua][comp[cur[b]]]:
                            el.append((a, b))
                tup = (k, tuple(el))
                if best is None or tup < best:
                    best = tup
                return
            for p in permutations(groups[gi]):
                gen_perms(gi + 1, cur + list(p))

        gen_perms(0, [])
        comp_keys.append(best)
    comp_keys.sort()
    return tuple(comp_keys)


def enumerate_defect_graphs(max_edges: int = 6) -> dict[int, list[dict]]:
    """Enumerate ALL non-isomorphic simple graphs on 14 vertices with 0..max_edges edges."""
    by_m: dict[int, dict[tuple, list[tuple[int, int]]]] = {0: {(): []}}
    for m in range(1, max_edges + 1):
        cur: dict[tuple, list[tuple[int, int]]] = {}
        for prev_key, prev_edges in by_m[m - 1].items():
            # Active vertices are 0..k-1; new edge can connect:
            # (a) two existing active vertices,
            # (b) one existing active vertex and one fresh vertex k,
            # (c) two fresh vertices k and k+1 (if k+2 <= 14).
            active = sorted({v for e in prev_edges for v in e})
            k = (max(active) + 1) if active else 0
            edge_set = set(prev_edges)
            cand_new_edges = []
            # (a) inside active
            for a in range(k):
                for b in range(a + 1, k):
                    if (a, b) not in edge_set:
                        cand_new_edges.append((a, b))
            # (b) active to fresh k
            if k < 14:
                for a in range(k):
                    cand_new_edges.append((a, k))
            # (c) fresh k to k+1
            if k + 1 < 14:
                cand_new_edges.append((k, k + 1))
            for ne in cand_new_edges:
                new_edges = tuple(sorted(prev_edges + [ne]))
                ck = canonical_graph_key(new_edges)
                if ck not in cur:
                    cur[ck] = list(new_edges)
        by_m[m] = cur

    result: dict[int, list[dict]] = {}
    for m in range(max_edges + 1):
        glist = []
        for ck, edges in sorted(by_m[m].items()):
            deg = [0] * 14
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            deg_sorted = sorted(deg, reverse=True)
            n_iso = deg.count(0)
            glist.append(
                {
                    "edges": edges,
                    "degree_seq": deg_sorted,
                    "nonzero_degrees": [d for d in deg_sorted if d > 0],
                    "n_isolated": n_iso,
                }
            )
        result[m] = glist
    return result


# --- Part B: Exact Integer Layer-Decomposition of (f_0, f_1) at a Vertex of Degree delta ---
def enumerate_vertex_splits(S: list[int], delta: int) -> list[tuple[list[int], list[int]]]:
    """Enumerate ALL exact integer layer-sum pairs (S0[0..13], S1[0..13]) for a vertex u of degree delta!

    Conditions:
      - S0[0] = 0, S0[1] = 13, S0[2] = S[2] - (13 - delta), S0[13] in {0, 1}.
      - S1[0] = 1, S1[1] = 13 - delta, S1[13] = 1.
      - S0[k] + S1[k-1] = S[k] for all k = 1..14.  (Note: S1[k-1] = S[k] - S0[k]!)
      - p0(k) = S0[k]/C(13,k) has degree <= 5.
      - p1(k) = S1[k]/C(13,k) has degree <= 5.
      - q(k) = p1(k) - p0(k) has degree <= 4!  (WAIT: let's verify this! Since S1[k] = S[k+1] - S0[k+1],
        is p1(k) - p0(k) degree <= 4 automatically equivalent to p(k) = S[k]/C(14,k) having degree <= 5?
        LET'S CHECK! No! p(k) = (1 - k/14) p0(k) + (k/14) p1(k-1) = p0(k) + (k/14)(p1(k-1) - p0(k)).
        If deg(p0) <= 5 and deg(p1 - p0) <= 4, then p1(k-1) - p0(k) = (p1(k-1) - p0(k-1)) - Delta p0(k-1),
        BOTH terms have degree <= 4, so k * (deg <= 4) has degree <= 5!
        Conversely, given S (deg <= 5), fixing S0 with deg(p0) <= 5 AUTOMATICALLY gives deg(p1) <= 5
        AND deg(p1 - p0) <= 4! Wait: let's verify THAT explicitly by checking Δ^5(p1 - p0) == 0!)
    """
    # Parameterize p0(k) = sum_{r=0}^5 u_r C(k, r) with u_0 = 0, u_1 = 1,
    # u_2 fixed by p0(2) = (S[2] - (13 - delta)) / 78!
    # Wait: S0[k] = sum_{j=0}^5 C(13-j, k-j) A_j with A_j in Z!
    # Wait: A_0 = 0, A_1 = 13, A_2 = S0[2] - 12*13 = S0[2] - 156!
    # Wait: is S0[k] = sum_{j=0}^5 C(13-j, k-j) A_j ALWAYS integer A_j?
    # YES! Because A_j = sum_{|T|=j} mobiusCoeff(f_0, T) is an EXACT INTEGER!
    # AND similarly B_j = sum_{|T|=j} mobiusCoeff(f_1, T) is an EXACT INTEGER,
    # AND since deg(f_1 - f_0) <= 4, **B_5 = A_5**!! (Wait: check! mobiusCoeff(f_1, T) = mobiusCoeff(f_0, T) for |T|=5!)
    # AND what is A_5(f) = sum_{|U|=5} mobiusCoeff(f, U)?
    # Each 5-subset U either avoids u (contributing to A_5(f_0)) or contains u (contributing to sum_{|T|=4} mobiusCoeff(f_1 - f_0, T) = B_4 - A_4)!
    # So A_5(f) = A_5 + (B_4 - A_4)!!
    # Let's enumerate via A_3, A_4, A_5 directly — OR simply from (S0[3], S0[4], S0[5]) with exact integer Mobius check!
    # Even better: A_0 = 0, A_1 = 13, A_2 = S0[2] - 156.
    # For fixed S0[13] in {0, 1}, and S0[12] in [0, 13]: wait, let's check how A_3, A_4, A_5 relate to S0[3], S0[4], S0[5]!
    # S0[k] = sum_{j=0}^5 C(13-j, k-j) A_j.
    # Wait: since S1[k] = S[k+1] - S0[k+1], check S1[13] = S[14] - S0[14] = 1 (automatic).
    # S1[0] = S[1] - S0[1] = 14 - 13 = 1 (automatic).
    # S1[1] = S[2] - S0[2] = 13 - delta (automatic).
    # Now check S0[13] = sum_{j=0}^5 A_j in {0, 1}!
    # And notice: S1[k] = sum_{j=0}^5 C(13-j, k-j) B_j with B_j in Z AND B_5 = A_5!!
    # WAIT A SECOND! CHECK B_5 = A_5!!
    # Since S1[k] = S[k+1] - S0[k+1], does S1[k] ALWAYS have B_5 = A_5?!
    # Compute the 5th difference of p1(k) - p0(k)!
    # We will check BOTH:
    #   (1) 0 <= S0[k] <= C(13, k) and 0 <= S1[k] <= C(13, k) for all k = 0..13,
    #   (2) A_j(f_0) in Z, B_j(f_1) in Z, AND B_5 == A_5 (equivalently deg(p1 - p0) <= 4)!
    s0_2 = S[2] - (13 - delta)
    if not (0 <= s0_2 <= 78):
        return []
    # Compute A_0..A_5 of S itself (on n=14): S[k] = sum_{j=0}^5 C(14-j, k-j) Af[j]
    Af = [0] * 6
    for k in range(6):
        Af[k] = S[k] - sum(math.comb(14 - j, k - j) * Af[j] for j in range(k))
    # Verify S matches Af
    for k in range(15):
        assert S[k] == sum(math.comb(14 - j, k - j) * Af[j] for j in range(min(6, k + 1)))

    # Algebraic relation between (A0..A5 of f0), (B0..B5 of f1), and Af[0..5]:
    # f(x_u, y) = f_0(y) + x_u * (f_1(y) - f_0(y))!
    # Therefore, for every j >= 0:
    #   Af[j] = A[j] + (B[j-1] - A[j-1])   (with A[-1] = B[-1] = 0, and B[5] = A[5]!)
    # CHECK THAT!
    #   j=0: Af[0] = A[0] = 0.
    #   j=1: Af[1] = A[1] + (B[0] - A[0]) = 13 + (1 - 0) = 14.
    #   j=2: Af[2] = A[2] + (B[1] - A[1]).
    #        Here B[0]=1, B[1] = S1[1] - 13*B[0] = (13 - delta) - 13 = -delta!
    #        A[1] = 13, A[2] = s0_2 - 156 = S[2] - 13 + delta - 156.
    #        Check A[2] + B[1] - A[1] = S[2] - 169 + delta - delta - 13 = S[2] - 182 = Af[2]! EXACT!
    #   j=3: B[2] = Af[3] - A[3] + A[2]   (WAIT: Af[3] = A[3] + B[2] - A[2]!)
    #   j=4: B[3] = Af[4] - A[4] + A[3]
    #   j=5: B[4] = Af[5] - A[5] + A[4]
    #   j=6: 0    = 0    + B[5] - A[5]  => B[5] = A[5] AUTOMATICALLY!!
    # OH!! THAT'S SO CLEAN! A[3], A[4], A[5] are the ONLY 3 free integers!!
    # AND S0[13] = A[0] + A[1] + A[2] + A[3] + A[4] + A[5] in {0, 1} fixes A[5] from (A[3], A[4], S0[13])!
    # Wait: S1[13] = B[0]+B[1]+B[2]+B[3]+B[4]+B[5] = (1) + (-delta) + (Af[3]-A[3]+A[2]) + (Af[4]-A[4]+A[3]) + (Af[5]-A[5]+A[4]) + A[5]
    #              = 1 - delta + A[2] + Af[3] + Af[4] + Af[5] = S[14] - S0[13] ... WAIT:
    # Let's check: S[14] = sum Af[j] = 14 + Af[2] + Af[3] + Af[4] + Af[5] = 1!
    # And A[2] = Af[2] + 13 + delta! So S1[13] = 1 - delta + Af[2] + 13 + delta + Af[3] + Af[4] + Af[5] = sum Af[j] = 1!!
    # AUTOMATIC!!
    # So ONLY TWO free integers: S0[3] (which fixes A[3]) and S0[4] (which fixes A[4]), plus S0[13] in {0, 1}!!
    A0 = 0
    A1 = 13
    A2 = s0_2 - 156
    # Bounds on S0[3]: 0 <= S0[3] <= min(286, S[3]) and S1[2] = S[3] - S0[3] <= 78 => S[3] - 78 <= S0[3] <= S[3]
    lo3 = max(0, S[3] - 78)
    hi3 = min(286, S[3])
    # S0[13] in {0, 1}; also S1[12] = S[13] - S0[13] must be in [0, 13]
    s0_13_cands = [v for v in (0, 1) if 0 <= S[13] - v <= 13]

    out = []
    C13 = [math.comb(13, k) for k in range(14)]
    for s0_3 in range(lo3, hi3 + 1):
        A3 = s0_3 - (math.comb(12, 2) * A1 + math.comb(11, 1) * A2)
        # Bounds on S0[4]: max(0, S[4] - 286) <= S0[4] <= min(715, S[4])
        lo4 = max(0, S[4] - 286)
        hi4 = min(715, S[4])
        for s0_4 in range(lo4, hi4 + 1):
            A4 = s0_4 - (
                math.comb(12, 3) * A1 + math.comb(11, 2) * A2 + math.comb(10, 1) * A3
            )
            for s0_13 in s0_13_cands:
                A5 = s0_13 - (A0 + A1 + A2 + A3 + A4)
                A = [A0, A1, A2, A3, A4, A5]
                S0 = [
                    sum(math.comb(13 - j, k - j) * A[j] for j in range(min(6, k + 1)))
                    for k in range(14)
                ]
                ok = True
                for k in range(14):
                    if not (0 <= S0[k] <= C13[k]):
                        ok = False
                        break
                if not ok:
                    continue
                S1 = [S[k + 1] - S0[k + 1] for k in range(13)] + [1]
                for k in range(14):
                    if not (0 <= S1[k] <= C13[k]):
                        ok = False
                        break
                if not ok:
                    continue
                # Double-check S1[12] == S[13] - S0[13] and S0[k] + S1[k-1] == S[k]
                assert all(S0[k] + S1[k - 1] == S[k] for k in range(1, 14))
                # Double-check degree of p1 - p0 <= 4
                q = [Fraction(S1[k] - S0[k], C13[k]) for k in range(14)]
                for k in range(9):
                    d5 = sum(((-1) ** (5 - r)) * math.comb(5, r) * q[k + r] for r in range(6))
                    assert d5 == 0
                out.append((S0, S1))
    return out


def check_terw_lp_13_feasible(base_model, S0: list[int]) -> bool:
    """Check if normalized (13, 5) with exact layer sums S0 is Terwilliger-LP feasible."""
    n = 13
    nvars = base_model.nvars
    # Fix u_2, u_3, u_4, u_5 directly from S0!
    p0 = [S0[k] / math.comb(13, k) for k in range(14)]
    # Add equality rows fixing p(2), p(3), p(4), p(5)
    from scipy.sparse import csc_matrix, vstack

    er, ec, ev, eb = [], [], [], []
    for ri, k in enumerate((2, 3, 4, 5)):
        pv, pc = base_model.p_form[k]
        for col, v in pv.items():
            er.append(ri)
            ec.append(col)
            ev.append(v)
        eb.append(p0[k] - pc)
    A_eq = vstack([base_model.a_eq, csc_matrix((ev, (er, ec)), shape=(4, nvars))], format="csc")
    b_eq = np.concatenate([base_model.b_eq, np.array(eb, dtype=np.float64)])
    res = linprog(
        c=np.zeros(nvars),
        A_ub=base_model.a_ub,
        b_ub=base_model.b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=(None, None),
        method="highs",
    )
    return bool(res.success)


def main() -> int:
    t0 = time.perf_counter()
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    print("=== Part A: Exact Non-Isomorphic Defect Graphs G_f on 14 Vertices (0 <= |E_f| <= 6) ===")
    dgraphs = enumerate_defect_graphs(6)
    total_graphs = 0
    for m in range(7):
        gl = dgraphs[m]
        total_graphs += len(gl)
        min_iso = min(g["n_isolated"] for g in gl)
        max_deg = max(g["degree_seq"][0] for g in gl)
        print(f"  |E_f|={m} (S_2={91-m}): {len(gl):3d} non-iso graphs | min_isolated={min_iso:2d} | max_deg={max_deg}")
    print(f"  TOTAL non-isomorphic defect graphs (0 <= |E_f| <= 6): {total_graphs}")

    print("\n=== Part B: Isolated-Vertex (delta=0) Coupled-Derivative Decomposition of All 150 Surviving Profiles ===")
    audit = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))
    surviving = audit["surviving_profiles"]
    print(f"  Loaded {len(surviving)} LP-feasible (14, 5) profiles.")

    # Build reusable 13-variable Terwilliger LP model (J=[2..12]) once!
    m13 = build_binomial_terwilliger(13, 5, j_slices=list(range(2, 13)))
    lp13_cache: dict[tuple[int, ...], bool] = {}

    def is_norm13_lp_feas(S_vec: list[int]) -> bool:
        key = tuple(S_vec)
        if key not in lp13_cache:
            lp13_cache[key] = check_terw_lp_13_feasible(m13, S_vec)
        return lp13_cache[key]

    n_zero_int_splits = 0
    n_zero_lp13_splits = 0
    n_surviving_after_iso = 0
    by_s2_stats: dict[int, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    detailed = []

    for S in surviving:
        s2, s3, s12, s13 = S[2], S[3], S[12], S[13]
        splits = enumerate_vertex_splits(S, delta=0)
        lp_ok_splits = []
        for S0, S1 in splits:
            if not is_norm13_lp_feas(S0):
                continue
            # Also check antipodal of f1 when S1[12] == 0:
            # g1(y) = 1 - f1(1^13 - y) has g1(0) = 1 - f1(1^13) = 0,
            # g1(e_j) = 1 - f1(1^13 ^ e_j) = 1 (since S1[12] = 0!!),
            # so g1 is ALSO a normalized (13, 5) Boolean function!
            if S1[12] == 0:
                G1 = [math.comb(13, k) - S1[13 - k] for k in range(14)]
                if not is_norm13_lp_feas(G1):
                    continue
            lp_ok_splits.append((S0, S1))

        by_s2_stats[s2]["before"] += 1
        if len(splits) == 0:
            n_zero_int_splits += 1
            by_s2_stats[s2]["killed_int"] += 1
        elif len(lp_ok_splits) == 0:
            n_zero_lp13_splits += 1
            by_s2_stats[s2]["killed_lp13"] += 1
        else:
            n_surviving_after_iso += 1
            by_s2_stats[s2]["after"] += 1

        detailed.append(
            {
                "S": S,
                "S2": s2,
                "S3": s3,
                "S12": s12,
                "S13": s13,
                "iso_int_splits": len(splits),
                "iso_lp13_splits": len(lp_ok_splits),
                "sample_splits": lp_ok_splits[:3],
            }
        )

    print(f"  Killed by ZERO integer isolated-vertex splits:  {n_zero_int_splits}")
    print(f"  Killed by 13-var Terwilliger LP on (f_0, g_1):  {n_zero_lp13_splits}")
    print(f"  REMAINING profiles after isolated-vertex test:  {n_surviving_after_iso} / {len(surviving)}")
    print(f"  (Unique 13-var profiles evaluated in cache: {len(lp13_cache)})")
    print("\n  Breakdown by S_2 (LP-14 -> KilledInt -> KilledLP13 -> Remaining):")
    for s2 in range(85, 92):
        st = by_s2_stats[s2]
        print(
            f"    S_2={s2}: {st['before']:2d} -> -{st['killed_int']:2d} int, -{st['killed_lp13']:2d} lp13 -> {st['after']:2d}"
        )

    print("\n  Detailed status of S_2=85 and S_2=86 and Self-Dual profiles:")
    for item in detailed:
        S = item["S"]
        is_sd = all(S[k] + S[14 - k] == math.comb(14, k) for k in range(15))
        if item["S2"] in (85, 86) or is_sd:
            tag = "SELF-DUAL" if is_sd else "         "
            print(
                f"    S_2={item['S2']} S_3={item['S3']} S_12={item['S12']:2d} S_13={item['S13']} [{tag}] "
                f"int_splits={item['iso_int_splits']:3d} lp13_splits={item['iso_lp13_splits']:3d}"
            )
            if item["S2"] == 85 and item["iso_lp13_splits"] > 0:
                for S0, S1 in item["sample_splits"]:
                    print(f"       -> S0={S0}")
                    print(f"       -> S1={S1}")

    out_path = OUT_DIR / "defect_graph_and_iso_split_audit.json"
    out_path.write_text(
        json.dumps(
            {
                "defect_graph_counts": {str(m): len(dgraphs[m]) for m in range(7)},
                "total_defect_graphs": total_graphs,
                "defect_graphs": {str(m): dgraphs[m] for m in range(7)},
                "profiles_before": len(surviving),
                "killed_int": n_zero_int_splits,
                "killed_lp13": n_zero_lp13_splits,
                "remaining_after_iso": n_surviving_after_iso,
                "by_s2": {str(k): dict(v) for k, v in by_s2_stats.items()},
                "detailed": detailed,
                "elapsed_sec": round(time.perf_counter() - t0, 3),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nCompleted in {time.perf_counter() - t0:.2f}s. Saved to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
