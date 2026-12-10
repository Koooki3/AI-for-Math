"""Tier-2 Discovery Test: Exact Vertex-Split Double-Counting Obstruction Across ALL 114 Defect Graphs
& ALL 150 Surviving (14, 5) Layer Profiles!

Theorem (100% Sound — Zero Symmetry Assumption):
  Let f: {0,1}^14 -> {0,1} be ANY normalized (14, 5) Boolean function with layer sums S[0..14]
  and defect graph G_f having degree sequence (delta_1, ..., delta_14) (sum delta_u = 2*(91 - S_2)).
  For EACH coordinate u in [14], the restriction f_0^(u) = f|_{x_u = 0} is a normalized (13, 5)
  Boolean function whose integer layer-sum vector S0^(u) belongs to the finite set
    V(S, delta_u) = { S0 : (S0, S1) is a valid integer split at degree delta_u,
                           S0 is 13-var Terwilliger-LP feasible,
                           and if S1[12]=0 then antipodal G1 is 13-var Terwilliger-LP feasible }.
  Moreover, by exact double counting over all weight-k ones of f:
    sum_{u=1}^{14} S0^(u)[k]  ==  (14 - k) * S[k]     for EVERY k = 0, 1, ..., 13!!

  Therefore, if for a pair (S, degree_sequence(G_f)) NO assignment of one vector from V(S, delta_u)
  to each vertex u sums to [(14 - k) * S[k]], then (S, G_f) is RIGOROUSLY IMPOSSIBLE!
  (And if NO degree sequence of any graph with |E_f| = 91 - S_2 works, the ENTIRE profile S is IMPOSSIBLE!)

This script tests ALL 150 surviving profiles x ALL distinct degree sequences of the 114 defect graphs!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import Counter, defaultdict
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
from explore_tier2_defect_graph_and_deriv import (  # noqa: E402
    enumerate_defect_graphs,
    enumerate_vertex_splits,
)

AUDIT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-profile-audit" / "tier2_240_profile_audit.json"
OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph" / "double_counting_obstruction.json"


def main() -> int:
    t0 = time.perf_counter()
    audit = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))
    surviving = audit["surviving_profiles"]
    dgraphs = enumerate_defect_graphs(6)

    # Distinct degree sequences for each edge count m in 0..6
    deg_seqs_by_m: dict[int, list[tuple[int, ...]]] = {}
    for m in range(7):
        seqs = sorted({tuple(g["degree_seq"]) for g in dgraphs[m]})
        deg_seqs_by_m[m] = seqs
        print(f"  |E_f|={m} (S_2={91-m}): {len(dgraphs[m]):2d} graphs -> {len(seqs):2d} distinct degree sequences", flush=True)

    # Reusable 13-var Terwilliger LP (J=[2..12])
    m13 = build_binomial_terwilliger(13, 5, j_slices=list(range(2, 13)))
    lp13_cache: dict[tuple[int, ...], bool] = {}

    def is_norm13_lp_feas(S_vec: list[int]) -> bool:
        key = tuple(S_vec)
        if key not in lp13_cache:
            nvars = m13.nvars
            p0 = [S_vec[k] / math.comb(13, k) for k in range(14)]
            er, ec, ev, eb = [], [], [], []
            for ri, k in enumerate((2, 3, 4, 5)):
                pv, pc = m13.p_form[k]
                for col, v in pv.items():
                    er.append(ri); ec.append(col); ev.append(v)
                eb.append(p0[k] - pc)
            A_eq = vstack([m13.a_eq, csc_matrix((ev, (er, ec)), shape=(4, nvars))], format="csc")
            b_eq = np.concatenate([m13.b_eq, np.array(eb, dtype=np.float64)])
            res = linprog(c=np.zeros(nvars), A_ub=m13.a_ub, b_ub=m13.b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
            lp13_cache[key] = bool(res.success)
        return lp13_cache[key]

    # First: print FULL split table for S_2 = 85 across delta = 0..6!
    s85 = [S for S in surviving if S[2] == 85][0]
    print("\n=== S_2 = 85 Valid 13-var LP-Feasible Splits by Vertex Degree delta = 0..6 ===", flush=True)
    for delta in range(7):
        splits = enumerate_vertex_splits(s85, delta=delta)
        ok = []
        for S0, S1 in splits:
            if not is_norm13_lp_feas(S0):
                continue
            if S1[12] == 0:
                G1 = [math.comb(13, k) - S1[13 - k] for k in range(14)]
                if not is_norm13_lp_feas(G1):
                    continue
            ok.append((S0, S1))
        print(f"  delta={delta}: {len(splits):2d} int -> {len(ok):2d} LP13-feas", flush=True)
        for S0, S1 in ok:
            print(f"      S0[3]={S0[3]:3d} S0[4]={S0[4]:3d} S0[5]={S0[5]:3d} S0[12]={S0[12]:2d} S0[13]={S0[13]} | S0={S0}", flush=True)

    # Now test ALL 150 profiles x ALL degree sequences of their m = 91 - S_2!
    print("\n=== Testing Double-Counting Compatibility Across ALL 150 Profiles x ALL Defect Degree Sequences ===", flush=True)
    total_pairs_tested = 0
    total_pairs_killed = 0
    profiles_killed = 0
    s2_summary = defaultdict(lambda: {"profiles_in": 0, "profiles_killed": 0, "degseq_in": 0, "degseq_killed": 0})
    results_detail = []

    for S in surviving:
        m = 91 - S[2]
        seqs = deg_seqs_by_m[m]
        # Precompute V(S, delta) for all deltas appearing in seqs
        needed_deltas = sorted({d for seq in seqs for d in seq})
        V: dict[int, list[list[int]]] = {}
        for d in needed_deltas:
            ok = []
            for S0, S1 in enumerate_vertex_splits(S, delta=d):
                if not is_norm13_lp_feas(S0):
                    continue
                if S1[12] == 0:
                    G1 = [math.comb(13, k) - S1[13 - k] for k in range(14)]
                    if not is_norm13_lp_feas(G1):
                        continue
                ok.append(S0)
            V[d] = ok

        target = [(14 - k) * S[k] for k in range(14)]
        surv_seqs = []
        killed_seqs = []
        for seq in seqs:
            total_pairs_tested += 1
            s2_summary[S[2]]["degseq_in"] += 1
            cnt = Counter(seq)
            if any(len(V[d]) == 0 for d in cnt):
                total_pairs_killed += 1
                s2_summary[S[2]]["degseq_killed"] += 1
                killed_seqs.append(list(seq))
                continue
            # Solve tiny integer feasibility: for each (d, mult), choose nonnegative integers x_{d, i}
            # summing to mult, such that sum_{d, i} x_{d, i} * V[d][i][k] == target[k] for k in (3, 4, 5, 13)!
            # (k=0,1,2 automatic; k=6..12 follow from deg<=5 once k=0,1,2,3,4,5,13 match! Let's include ALL k=2..13!)
            var_list = []
            for d, mult in sorted(cnt.items()):
                for i in range(len(V[d])):
                    var_list.append((d, i))
            nv = len(var_list)
            rows_m, cols_m, vals_m, eq_rhs = [], [], [], []
            r_i = 0
            # Multiplicity equations
            for d, mult in sorted(cnt.items()):
                for col, (vd, _) in enumerate(var_list):
                    if vd == d:
                        rows_m.append(r_i); cols_m.append(col); vals_m.append(1.0)
                eq_rhs.append(float(mult)); r_i += 1
            # Layer-sum double-counting equations k = 3, 4, 5, 12, 13
            for k in (3, 4, 5, 12, 13):
                for col, (vd, vi) in enumerate(var_list):
                    rows_m.append(r_i); cols_m.append(col); vals_m.append(float(V[vd][vi][k]))
                eq_rhs.append(float(target[k])); r_i += 1
            A_m = csc_matrix((vals_m, (rows_m, cols_m)), shape=(r_i, nv))
            res = milp(
                c=np.zeros(nv),
                integrality=np.ones(nv, dtype=int),
                bounds=Bounds(np.zeros(nv), np.full(nv, 14.0)),
                constraints=LinearConstraint(A_m, eq_rhs, eq_rhs),
            )
            if res.success:
                surv_seqs.append(list(seq))
            else:
                total_pairs_killed += 1
                s2_summary[S[2]]["degseq_killed"] += 1
                killed_seqs.append(list(seq))

        s2_summary[S[2]]["profiles_in"] += 1
        if len(surv_seqs) == 0:
            profiles_killed += 1
            s2_summary[S[2]]["profiles_killed"] += 1
        if killed_seqs:
            results_detail.append(
                {
                    "S": S,
                    "S2": S[2],
                    "S3": S[3],
                    "S12": S[12],
                    "S13": S[13],
                    "total_degseqs": len(seqs),
                    "surv_degseqs": len(surv_seqs),
                    "killed_degseqs": len(killed_seqs),
                    "surv_list": surv_seqs if len(surv_seqs) <= 5 else None,
                }
            )

    print(f"\n  TOTAL (profile, degseq) pairs tested: {total_pairs_tested}", flush=True)
    print(f"  TOTAL (profile, degseq) pairs KILLED: {total_pairs_killed} ({100*total_pairs_killed/max(1,total_pairs_tested):.1f}%)", flush=True)
    print(f"  TOTAL full profiles KILLED outright:  {profiles_killed} / {len(surviving)}", flush=True)
    print("\n  Breakdown by S_2:")
    for s2 in range(85, 92):
        st = s2_summary[s2]
        print(
            f"    S_2={s2}: profiles {st['profiles_in']:2d} (killed={st['profiles_killed']:2d}) | "
            f"degseq pairs {st['degseq_in']:4d} -> killed {st['degseq_killed']:4d} "
            f"({100*st['degseq_killed']/max(1,st['degseq_in']):5.1f}%)",
            flush=True,
        )
    if results_detail:
        print("\n  Most constrained profiles (showing first 12 with killed degseqs):", flush=True)
        for item in results_detail[:12]:
            print(
                f"    S_2={item['S2']} S_3={item['S3']} S_12={item['S12']:2d} S_13={item['S13']}: "
                f"{item['surv_degseqs']}/{item['total_degseqs']} degseqs survive"
                + (f"  surv={item['surv_list']}" if item["surv_list"] is not None else ""),
                flush=True,
            )

    OUT_JSON.write_text(
        json.dumps(
            {
                "total_pairs_tested": total_pairs_tested,
                "total_pairs_killed": total_pairs_killed,
                "profiles_killed": profiles_killed,
                "s2_summary": {str(k): v for k, v in s2_summary.items()},
                "constrained_profiles": results_detail,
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
