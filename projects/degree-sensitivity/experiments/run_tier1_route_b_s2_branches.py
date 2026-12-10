"""Route B & Route D Deep Check:
1. (14, 5) Binomial-Basis Terwilliger LP across ALL (S_2, S_13, S_14) integer branches
   (specifically checking S_2 = 91 and S_2 in 85..90!).
2. Well-conditioned S_3 x S_3-averaged 1-variable extension LP of [Wei2026]'s (13, 5)
   witness `deg5Sens13Fun` -> (14, 5).
   By convexity, because `deg5Sens13Fun` is S_3 x S_3-invariant on its two NAE_3 blocks,
   an LP-feasible extension g(y) = f(1, y) - f_0(y) exists iff an S_3 x S_3-invariant
   LP-feasible extension exists (collapsing 8,192 vars down to 16 * 128 = 2,048 vars!).
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import (  # noqa: E402
    build_binomial_terwilliger,
    optimize_with_psd_cuts,
)
from degsens.weighted_comp import load_wei_outer_g9  # noqa: E402


def check_wei_13_5_extension_sym_lp(outer_g9_tt: list[int]) -> dict:
    """Exact S_3 x S_3-averaged 1-variable extension LP for deg5Sens13Fun -> (14, 5).

    Variables: f_1(k1, k2, z) in [0, 1] where k1 in {0,1,2,3}, k2 in {0,1,2,3}, z in {0,1}^7
    (total 4 * 4 * 128 = 2,048 vars, with f_1(0, 0, 0) = 1!).
    Condition: deg(f_1 - f_0) <= 4, where f_0(k1, k2, z) = outerG9(nae(k1), nae(k2), z)
    with nae(0)=0, nae(1)=1, nae(2)=1, nae(3)=0.
    This holds iff for every (j1, j2, S) with j1 in 0..3, j2 in 0..3, S subseteq [7]
    and j1 + j2 + |S| >= 5:
      Delta_1^{j1} Delta_2^{j2} Mobius_z(f_1 - f_0, S) = 0!
    """
    t0 = time.perf_counter()
    # Map (k1, k2, z) -> var idx in 0..2047
    nvars = 4 * 4 * 128

    def vidx(k1: int, k2: int, z: int) -> int:
        return ((k1 * 4) + k2) * 128 + z

    nae_k = [0, 1, 1, 0]
    f0 = np.zeros(nvars, dtype=np.float64)
    for k1 in range(4):
        y0 = nae_k[k1]
        for k2 in range(4):
            y1 = nae_k[k2]
            for z in range(128):
                f0[vidx(k1, k2, z)] = float(outer_g9_tt[y0 | (y1 << 1) | (z << 2)])

    # Build sparse equalities for Delta_1^{j1} Delta_2^{j2} Mobius_z(f_1, S) = same(f_0)
    # whenever j1 + j2 + |S| >= 5 (only need minimal or all: let's take j1 + j2 + |S| == 5
    # plus higher? Wait: Delta_1^{j1} Delta_2^{j2} Mobius_z(g, S) = 0 for ALL j1+j2+|S| >= 5
    # is spanned by ALL (j1, j2, S) with j1+j2+|S| == 5 evaluated at ALL base (a1, a2)
    # with 0 <= a1 <= 3 - j1, 0 <= a2 <= 3 - j2!
    # Wait: Mobius_z(g, S) is only at base z=0, so for z we must include ALL |S| with j1+j2+|S| >= 5,
    # while for k1, k2 finite differences of order j1, j2 at all bases a1, a2 cover all higher j!
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs: list[float] = []

    # Boundary: f_1(0, 0, 0) = 1
    rows.append(0)
    cols.append(vidx(0, 0, 0))
    vals.append(1.0)
    rhs.append(1.0)

    binom = [[math.comb(n, k) for k in range(n + 1)] for n in range(4)]
    for j1, j2 in itertools.product(range(4), range(4)):
        for s_mask in range(128):
            sc = s_mask.bit_count()
            if j1 + j2 + sc < 5:
                continue
            # Only need base (a1, a2) = (0, 0) since we iterate ALL (j1, j2, s_mask) with sum >= 5!
            # Wait: verify! Any polynomial on {0,1,2,3}x{0,1,2,3}x{0,1}^7 of degree <= 4 vanishes
            # iff ALL discrete derivatives at the origin of total order >= 5 vanish!
            r_id = len(rhs)
            rhs_val = 0.0
            for t1 in range(j1 + 1):
                c1 = binom[j1][t1] * (-1 if ((j1 - t1) & 1) else 1)
                for t2 in range(j2 + 1):
                    c12 = c1 * binom[j2][t2] * (-1 if ((j2 - t2) & 1) else 1)
                    u = s_mask
                    while True:
                        sgn_z = -1 if ((sc - u.bit_count()) & 1) else 1
                        coeff = float(c12 * sgn_z)
                        col = vidx(t1, t2, u)
                        rows.append(r_id)
                        cols.append(col)
                        vals.append(coeff)
                        rhs_val += coeff * f0[col]
                        if u == 0:
                            break
                        u = (u - 1) & s_mask
            rhs.append(rhs_val)

    a_eq = csc_matrix((vals, (rows, cols)), shape=(len(rhs), nvars))
    b_eq = np.array(rhs, dtype=np.float64)
    res = linprog(
        c=np.zeros(nvars, dtype=np.float64),
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs",
    )
    return {
        "nvars": nvars,
        "neqs": len(rhs),
        "nnz": len(vals),
        "lp_feasible": bool(res.success),
        "lp_status": int(res.status),
        "elapsed_sec": time.perf_counter() - t0,
    }


def main() -> int:
    out_dir = Path(__file__).resolve().parents[1] / "work" / "tier1-route-b-diag"
    out_dir.mkdir(parents=True, exist_ok=True)
    report: dict = {"s2_91_branches": [], "s2_all_branches": [], "wei_13_5_sym_lp": {}}

    print("=== 1. (14, 5) Binomial Terwilliger LP with S_2 = 91 across (S_13, S_14) ===")
    for s14 in (0, 1):
        for s13 in range(6):
            m = build_binomial_terwilliger(14, 5, fixed_p={2: 1.0, 13: s13 / 14.0, 14: float(s14)})
            lo = optimize_with_psd_cuts(m, m.p_form[3], sense="min", use_psd=False)
            hi = optimize_with_psd_cuts(m, m.p_form[3], sense="max", use_psd=False)
            rec = {"S2": 91, "S13": s13, "S14": s14, "feasible": lo["feasible"]}
            if lo["feasible"]:
                rec["S3_min"] = lo["value"] * 364
                rec["S3_max"] = hi["value"] * 364
                # Also check Wei's rigidity combo: m(3,3,2) - m(3,4,3)
                print(f"  S2=91 S13={s13} S14={s14}: FEAS  S3 in [{rec['S3_min']:.4f}, {rec['S3_max']:.4f}]")
            else:
                print(f"  S2=91 S13={s13} S14={s14}: LP_INFEASIBLE (status={lo['status']})")
            report["s2_91_branches"].append(rec)

    print("\n=== 2. (14, 5) Binomial Terwilliger LP across ALL S_2 in 85..91 and S_14 in {0,1} ===")
    for s2 in range(85, 92):
        for s14 in (0, 1):
            m = build_binomial_terwilliger(14, 5, fixed_p={2: s2 / 91.0, 14: float(s14)})
            lo3 = optimize_with_psd_cuts(m, m.p_form[3], sense="min", use_psd=False)
            hi3 = optimize_with_psd_cuts(m, m.p_form[3], sense="max", use_psd=False)
            lo13 = optimize_with_psd_cuts(m, m.p_form[13], sense="min", use_psd=False)
            hi13 = optimize_with_psd_cuts(m, m.p_form[13], sense="max", use_psd=False)
            rec = {"S2": s2, "S14": s14, "feasible": lo3["feasible"]}
            if lo3["feasible"]:
                rec["S3_min"] = lo3["value"] * 364
                rec["S3_max"] = hi3["value"] * 364
                rec["S13_min"] = lo13["value"] * 14
                rec["S13_max"] = hi13["value"] * 14
                print(
                    f"  S2={s2} S14={s14}: FEAS  S3 in [{rec['S3_min']:.3f}, {rec['S3_max']:.3f}]  "
                    f"S13 in [{rec['S13_min']:.3f}, {rec['S13_max']:.3f}]"
                )
            else:
                print(f"  S2={s2} S14={s14}: LP_INFEASIBLE")
            report["s2_all_branches"].append(rec)

    print("\n=== 3. Exact S_3 x S_3-Averaged 1-Var Extension LP: Wei (13, 5) -> (14, 5) ===")
    wei_path = (
        Path(__file__).resolve().parents[1]
        / "work"
        / "ref-degree-sensitivity-lean"
        / "DegreeSensitivity"
        / "Witnesses.lean"
    )
    g9_tt, _, _ = load_wei_outer_g9(wei_path)
    ext_res = check_wei_13_5_extension_sym_lp(g9_tt)
    print(f"  Wei (13, 5) -> (14, 5) exact S3xS3 LP: {ext_res}")
    report["wei_13_5_sym_lp"] = ext_res

    (out_dir / "route_b_s2_and_wei_ext.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
