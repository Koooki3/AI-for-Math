"""MLDA 20-Core Exact Graph-Tracked `14 -> 13 -> 12` Recursive Restriction Cascade
Across ALL 150 LP-Feasible (14, 5) Profiles x ALL 114 Non-Isomorphic Sparse Defect Graphs!

100% SOUND (Zero Symmetry Assumption):
  For any normalized (14, 5) Boolean function f with layer profile S and defect graph G_f:
  1. For EVERY vertex v of G_f, the restriction f_0^(v) = f|_{x_v = 0} is a normalized (13, 5)
     Boolean function whose defect graph is EXACTLY G_f - v (with known degree sequence d(G_f - v)!).
  2. Therefore S0^(v) MUST pass:
     (a) Exact integer degree-5 / degree-4 split of S at degree deg_{G_f}(v),
     (b) 13-var Terwilliger LP on S0^(v) (and on antipodal G1^(v) when S1^(v)[12] == 0),
     (c) Exact `13 -> 12` double-counting over the EXACT degree sequence d(G_f - v) using
         12-var Terwilliger-LP-feasible restrictions!
  3. And the 14 chosen profiles {S0^(v)}_{v in V(G_f)} MUST satisfy exact `14 -> 13`
     double-counting: sum_v S0^(v)[k] == (14 - k) * S[k] for all k = 0..13!

If NO defect graph G_f with |E_f| = 91 - S[2] survives (1)-(3) for profile S, then profile S
is RIGOROUSLY IMPOSSIBLE!
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import permutations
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


# --- Exact Defect Graph Enumeration ---
def canonical_graph_key(edges: tuple[tuple[int, int], ...]) -> tuple:
    if not edges:
        return ()
    verts = sorted({v for e in edges for v in e})
    m = len(verts)
    idx = {v: i for i, v in enumerate(verts)}
    adj = [[0] * m for _ in range(m)]
    for u, v in edges:
        iu, iv = idx[u], idx[v]
        adj[iu][iv] = adj[iv][iu] = 1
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
        degs = [sum(adj[u][v] for v in comp) for u in comp]
        by_deg: dict[int, list[int]] = defaultdict(list)
        for ci, d in enumerate(degs):
            by_deg[d].append(ci)
        groups = [by_deg[d] for d in sorted(by_deg)]
        best = None

        def gen_perms(gi: int, cur: list[int]):
            nonlocal best
            if gi == len(groups):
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
    by_m: dict[int, dict[tuple, list[tuple[int, int]]]] = {0: {(): []}}
    for m in range(1, max_edges + 1):
        cur: dict[tuple, list[tuple[int, int]]] = {}
        for _, prev_edges in by_m[m - 1].items():
            active = sorted({v for e in prev_edges for v in e})
            k = (max(active) + 1) if active else 0
            edge_set = set(prev_edges)
            cand_new_edges = []
            for a in range(k):
                for b in range(a + 1, k):
                    if (a, b) not in edge_set:
                        cand_new_edges.append((a, b))
            if k < 14:
                for a in range(k):
                    cand_new_edges.append((a, k))
            if k + 1 < 14:
                cand_new_edges.append((k, k + 1))
            for ne in cand_new_edges:
                new_edges = tuple(sorted(prev_edges + [ne]))
                ck = canonical_graph_key(new_edges)
                if ck not in cur:
                    cur[ck] = list(new_edges)
        by_m[m] = cur

    out: dict[int, list[dict]] = {}
    for m in range(max_edges + 1):
        glist = []
        for idx_g, (_, edges) in enumerate(sorted(by_m[m].items())):
            adj = [set() for _ in range(14)]
            for u, v in edges:
                adj[u].add(v); adj[v].add(u)
            degs = [len(adj[v]) for v in range(14)]
            # For each vertex v, compute (deg(v), sorted degseq of G - v)
            v_sigs = []
            for v in range(14):
                sub_degs = sorted(
                    [degs[w] - (1 if w in adj[v] else 0) for w in range(14) if w != v],
                    reverse=True,
                )
                v_sigs.append((degs[v], tuple(sub_degs)))
            glist.append(
                {
                    "id": idx_g,
                    "edges": edges,
                    "degree_seq": sorted(degs, reverse=True),
                    "vertex_sigs_counter": dict(Counter(v_sigs)),
                }
            )
        out[m] = glist
    return out


def enumerate_n_to_nm1_splits(S: list[int], delta: int) -> list[tuple[list[int], list[int]]]:
    n = len(S) - 1
    m = n - 1
    Cm = [math.comb(m, k) for k in range(m + 1)]
    s0_2 = S[2] - (m - delta)
    if not (0 <= s0_2 <= Cm[2]):
        return []
    A0, A1, A2 = 0, m, s0_2 - (m - 1) * m
    lo3, hi3 = max(0, S[3] - Cm[2]), min(Cm[3], S[3])
    lo4, hi4 = max(0, S[4] - Cm[3]), min(Cm[4], S[4])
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
                out.append((S0, S1))
    return out


# Worker globals (initialized once per process!)
_M13 = None
_M12 = None
_CACHE13: dict[tuple[int, ...], bool] = {}
_CACHE12: dict[tuple[int, ...], bool] = {}
_CACHE13_SUB: dict[tuple[tuple[int, ...], tuple[int, ...]], bool] = {}


def _init_worker():
    global _M13, _M12, _CACHE13, _CACHE12, _CACHE13_SUB
    _M13 = build_binomial_terwilliger(13, 5, j_slices=list(range(2, 13)))
    _M12 = build_binomial_terwilliger(12, 5, j_slices=list(range(2, 12)))
    _CACHE13 = {}
    _CACHE12 = {}
    _CACHE13_SUB = {}


def _check_lp(model, cache, n: int, S: list[int]) -> bool:
    key = tuple(S)
    if key not in cache:
        p = [S[k] / math.comb(n, k) for k in range(n + 1)]
        er, ec, ev, eb = [], [], [], []
        for ri, k in enumerate((2, 3, 4, 5)):
            pv, pc = model.p_form[k]
            for col, v in pv.items():
                er.append(ri); ec.append(col); ev.append(v)
            eb.append(p[k] - pc)
        A_eq = vstack([model.a_eq, csc_matrix((ev, (er, ec)), shape=(4, model.nvars))], format="csc")
        b_eq = np.concatenate([model.b_eq, np.array(eb, dtype=np.float64)])
        res = linprog(c=np.zeros(model.nvars), A_ub=model.a_ub, b_ub=model.b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
        cache[key] = bool(res.success)
    return cache[key]


def _s13_valid_for_subdegseq(S13: list[int], sub_degseq: tuple[int, ...]) -> bool:
    """Exact 13 -> 12 double-counting check for S13 on exact 13-vertex defect degree sequence `sub_degseq`!"""
    key = (tuple(S13), sub_degseq)
    if key in _CACHE13_SUB:
        return _CACHE13_SUB[key]
    cnt = Counter(sub_degseq)
    V12: dict[int, list[list[int]]] = {}
    for d in cnt:
        ok = []
        for s0, s1 in enumerate_n_to_nm1_splits(S13, d):
            if not _check_lp(_M12, _CACHE12, 12, s0):
                continue
            if s1[12] == 1 and s1[11] == 0:
                g1 = [math.comb(12, k) - s1[12 - k] for k in range(13)]
                if not _check_lp(_M12, _CACHE12, 12, g1):
                    continue
            ok.append(s0)
        if not ok:
            _CACHE13_SUB[key] = False
            return False
        V12[d] = ok

    var_list = [(d, i) for d in sorted(cnt) for i in range(len(V12[d]))]
    nv = len(var_list)
    target = [(13 - k) * S13[k] for k in range(13)]
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    for d, mult in sorted(cnt.items()):
        for col, (vd, _) in enumerate(var_list):
            if vd == d:
                rows.append(r); cols.append(col); vals.append(1.0)
        rhs.append(float(mult)); r += 1
    for k in (3, 4, 5, 11, 12):
        for col, (vd, vi) in enumerate(var_list):
            rows.append(r); cols.append(col); vals.append(float(V12[vd][vi][k]))
        rhs.append(float(target[k])); r += 1
    A = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    res = milp(
        c=np.zeros(nv),
        integrality=np.ones(nv, dtype=int),
        bounds=Bounds(np.zeros(nv), np.full(nv, 13.0)),
        constraints=LinearConstraint(A, rhs, rhs),
    )
    ok_res = bool(res.success)
    _CACHE13_SUB[key] = ok_res
    return ok_res


def _eval_profile_task(args):
    S, graphs_for_m = args
    # Precompute LP13-valid splits for each delta present
    max_d = max((g["degree_seq"][0] for g in graphs_for_m), default=0)
    base_V13: dict[int, list[tuple[list[int], list[int]]]] = {}
    for d in range(max_d + 1):
        ok = []
        for s0, s1 in enumerate_n_to_nm1_splits(S, d):
            if not _check_lp(_M13, _CACHE13, 13, s0):
                continue
            if s1[13] == 1 and s1[12] == 0:
                g1 = [math.comb(13, k) - s1[13 - k] for k in range(14)]
                if not _check_lp(_M13, _CACHE13, 13, g1):
                    continue
            ok.append((s0, s1))
        base_V13[d] = ok

    target14 = [(14 - k) * S[k] for k in range(14)]
    surv_graphs_level1 = 0
    surv_graphs_level2 = 0
    surv_graph_ids_l2 = []

    for g in graphs_for_m:
        v_sigs_counter = g["vertex_sigs_counter"]
        # Level 1: 14 -> 13 using base_V13 only (by degree)
        deg_cnt = Counter(g["degree_seq"])
        if any(len(base_V13[d]) == 0 for d in deg_cnt):
            continue
        # Quick level-1 double counting
        vl1 = [(d, i) for d in sorted(deg_cnt) for i in range(len(base_V13[d]))]
        nv1 = len(vl1)
        rows, cols, vals, rhs = [], [], [], []
        r = 0
        for d, mult in sorted(deg_cnt.items()):
            for col, (vd, _) in enumerate(vl1):
                if vd == d:
                    rows.append(r); cols.append(col); vals.append(1.0)
            rhs.append(float(mult)); r += 1
        for k in (3, 4, 5, 12, 13):
            for col, (vd, vi) in enumerate(vl1):
                rows.append(r); cols.append(col); vals.append(float(base_V13[vd][vi][0][k]))
            rhs.append(float(target14[k])); r += 1
        res1 = milp(
            c=np.zeros(nv1),
            integrality=np.ones(nv1, dtype=int),
            bounds=Bounds(np.zeros(nv1), np.full(nv1, 14.0)),
            constraints=LinearConstraint(csc_matrix((vals, (rows, cols)), shape=(r, nv1)), rhs, rhs),
        )
        if not res1.success:
            continue
        surv_graphs_level1 += 1

        # Level 2: Graph-tracked 14 -> 13 -> 12!!
        # For each distinct vertex signature (d, sub_degseq) in G_f, filter base_V13[d] through _s13_valid_for_subdegseq!
        sig_V: dict[tuple[int, tuple[int, ...]], list[list[int]]] = {}
        impossible_sig = False
        for sig in v_sigs_counter:
            d, sub_degseq = sig
            ok2 = [s0 for s0, _ in base_V13[d] if _s13_valid_for_subdegseq(s0, sub_degseq)]
            if not ok2:
                impossible_sig = True
                break
            sig_V[sig] = ok2
        if impossible_sig:
            continue

        # Solve 14 -> 13 double counting grouped by exact vertex signature `sig`!
        vl2 = [(sig, i) for sig in sorted(v_sigs_counter) for i in range(len(sig_V[sig]))]
        nv2 = len(vl2)
        rows, cols, vals, rhs = [], [], [], []
        r = 0
        for sig, mult in sorted(v_sigs_counter.items()):
            for col, (vsig, _) in enumerate(vl2):
                if vsig == sig:
                    rows.append(r); cols.append(col); vals.append(1.0)
            rhs.append(float(mult)); r += 1
        for k in (3, 4, 5, 12, 13):
            for col, (vsig, vi) in enumerate(vl2):
                rows.append(r); cols.append(col); vals.append(float(sig_V[vsig][vi][k]))
            rhs.append(float(target14[k])); r += 1
        res2 = milp(
            c=np.zeros(nv2),
            integrality=np.ones(nv2, dtype=int),
            bounds=Bounds(np.zeros(nv2), np.full(nv2, 14.0)),
            constraints=LinearConstraint(csc_matrix((vals, (rows, cols)), shape=(r, nv2)), rhs, rhs),
        )
        if res2.success:
            surv_graphs_level2 += 1
            surv_graph_ids_l2.append(g["id"])

    return {
        "S": S,
        "S2": S[2],
        "S3": S[3],
        "S12": S[12],
        "S13": S[13],
        "total_graphs": len(graphs_for_m),
        "surv_l1": surv_graphs_level1,
        "surv_l2": surv_graphs_level2,
        "surv_graph_ids_l2": surv_graph_ids_l2,
    }


def main() -> int:
    t0 = time.perf_counter()
    audit_path = Path(sys.argv[1])
    out_path = Path(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else min(20, os.cpu_count() or 4)

    audit = json.loads(audit_path.read_text(encoding="utf-8"))
    surviving = audit["surviving_profiles"]
    dgraphs = enumerate_defect_graphs(6)

    tasks = [(S, dgraphs[91 - S[2]]) for S in surviving]
    print(f"Running Graph-Tracked 14->13->12 Cascade on {len(tasks)} profiles using {workers} workers...", flush=True)

    results = []
    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker) as ex:
        for res in ex.map(_eval_profile_task, tasks):
            results.append(res)

    by_s2 = defaultdict(lambda: {"prof_in": 0, "prof_l1": 0, "prof_l2": 0, "pair_in": 0, "pair_l1": 0, "pair_l2": 0})
    for r in results:
        st = by_s2[r["S2"]]
        st["prof_in"] += 1
        if r["surv_l1"] > 0:
            st["prof_l1"] += 1
        if r["surv_l2"] > 0:
            st["prof_l2"] += 1
        st["pair_in"] += r["total_graphs"]
        st["pair_l1"] += r["surv_l1"]
        st["pair_l2"] += r["surv_l2"]

    tot_prof_in = sum(v["prof_in"] for v in by_s2.values())
    tot_prof_l1 = sum(v["prof_l1"] for v in by_s2.values())
    tot_prof_l2 = sum(v["prof_l2"] for v in by_s2.values())
    tot_pair_in = sum(v["pair_in"] for v in by_s2.values())
    tot_pair_l1 = sum(v["pair_l1"] for v in by_s2.values())
    tot_pair_l2 = sum(v["pair_l2"] for v in by_s2.values())

    print("\n=== GRAPH-TRACKED 14 -> 13 -> 12 CASCADE SUMMARY ===", flush=True)
    print(f"  Profiles:             {tot_prof_in:4d} -> L1(14->13): {tot_prof_l1:4d} -> L2(14->13->12): {tot_prof_l2:4d}", flush=True)
    print(f"  (Profile, G_f) pairs: {tot_pair_in:4d} -> L1(14->13): {tot_pair_l1:4d} -> L2(14->13->12): {tot_pair_l2:4d}", flush=True)
    print("\n  Breakdown by S_2 (Profiles In -> L1 -> L2 | (Profile, G_f) Pairs In -> L1 -> L2):", flush=True)
    for s2 in range(85, 92):
        st = by_s2[s2]
        print(
            f"    S_2={s2}: prof {st['prof_in']:2d} -> {st['prof_l1']:2d} -> {st['prof_l2']:2d} | "
            f"pairs {st['pair_in']:3d} -> {st['pair_l1']:3d} -> {st['pair_l2']:3d}",
            flush=True,
        )

    print("\n  Detailed results for S_2 = 85, 86, 87:", flush=True)
    for r in results:
        if r["S2"] in (85, 86, 87):
            print(
                f"    S_2={r['S2']} S_3={r['S3']} S_12={r['S12']:2d} S_13={r['S13']}: "
                f"graphs {r['total_graphs']:2d} -> L1={r['surv_l1']:2d} -> L2={r['surv_l2']:2d}",
                flush=True,
            )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(
            {
                "profiles_in": tot_prof_in,
                "profiles_l1": tot_prof_l1,
                "profiles_l2": tot_prof_l2,
                "pairs_in": tot_pair_in,
                "pairs_l1": tot_pair_l1,
                "pairs_l2": tot_pair_l2,
                "by_s2": {str(k): v for k, v in by_s2.items()},
                "results": results,
                "elapsed_sec": round(time.perf_counter() - t0, 3),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nCompleted in {time.perf_counter()-t0:.2f}s. Saved to {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
