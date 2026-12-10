"""Route B (P0) Diagnostic: Clean Binomial-Basis Terwilliger LP + PSD Audit on (15,5), (14,5), (21,6), (20,6).

1. Sanity check: Verify our Binomial-Basis Terwilliger LP+PSD reproduces [Wei2026]'s exact layer pinning
   on (15, 5) (S_2 = 105, unique S_3) and (21, 6) (S_2 = 210, 839 <= S_3 <= 842).
2. Deep audit of (14, 5) (the sharp B_5 in {13, 14} boundary!):
   - Compute min/max of S_2, S_3, S_13, S_14 under pure LP and LP + PSD cuts.
   - Branch on S_14 in {0, 1} and S_2 = 91 (full L_2) vs S_2 <= 90!
   - Check Wei's exact (14, 5) rigidity when S_2 = 91 (already killed in Deg5WorldRecord when S_13=S_14=0;
     what if S_2 = 91 and S_13 > 0 or S_14 = 1?!).
3. Deep audit of (20, 6) (targeting B_6 <= 19):
   - Compute min/max of S_2, S_3, S_19, S_20 under pure LP and LP + PSD cuts.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import (  # noqa: E402
    build_binomial_terwilliger,
    optimize_with_psd_cuts,
)


def audit_layer_bounds(n: int, d: int, layers: list[int], use_psd: bool = True, fixed_p: dict[int, float] | None = None) -> dict:
    model = build_binomial_terwilliger(n, d, fixed_p=fixed_p)
    out: dict = {"n": n, "d": d, "nvars": model.nvars, "neq": model.a_eq.shape[0], "nub": model.a_ub.shape[0], "fixed_p": fixed_p or {}, "bounds": {}}
    for k in layers:
        c_nk = math.comb(n, k)
        r_lo = optimize_with_psd_cuts(model, model.p_form[k], sense="min", use_psd=use_psd, max_psd_iters=20)
        r_hi = optimize_with_psd_cuts(model, model.p_form[k], sense="max", use_psd=use_psd, max_psd_iters=20)
        if not r_lo["feasible"] or not r_hi["feasible"]:
            out["bounds"][k] = {"feasible": False}
            out["feasible"] = False
            return out
        s_lo = r_lo["value"] * c_nk
        s_hi = r_hi["value"] * c_nk
        out["bounds"][k] = {
            "C_nk": c_nk,
            "S_min": s_lo,
            "S_max": s_hi,
            "p_min": r_lo["value"],
            "p_max": r_hi["value"],
            "cuts_lo": r_lo["cuts_added"],
            "cuts_hi": r_hi["cuts_added"],
            "eig_lo": r_lo["min_eig"],
            "eig_hi": r_hi["min_eig"],
        }
    out["feasible"] = True
    return out


def main() -> int:
    t0 = time.perf_counter()
    out_dir = Path(__file__).resolve().parents[1] / "work" / "tier1-route-b-diag"
    out_dir.mkdir(parents=True, exist_ok=True)
    report: dict = {}

    # 1. Sanity check on (15, 5)
    print("=== 1. Sanity Check: (15, 5) Binomial Terwilliger LP ===")
    r15 = audit_layer_bounds(15, 5, [2, 3, 7, 14, 15], use_psd=False)
    for k, b in r15["bounds"].items():
        print(f"  (15,5) LP S_{k:2d} (/{b['C_nk']}): [{b['S_min']:.4f}, {b['S_max']:.4f}]")
    report["15_5_lp"] = r15

    # 2. (14, 5) LP vs LP+PSD!
    print("\n=== 2. Target (14, 5): Pure LP vs LP + PSD ===")
    r14_lp = audit_layer_bounds(14, 5, [2, 3, 4, 12, 13, 14], use_psd=False)
    for k, b in r14_lp["bounds"].items():
        print(f"  (14,5) LP     S_{k:2d} (/{b['C_nk']:4d}): [{b['S_min']:.4f}, {b['S_max']:.4f}]")
    r14_psd = audit_layer_bounds(14, 5, [2, 3, 13, 14], use_psd=True)
    for k, b in r14_psd["bounds"].items():
        if "C_nk" not in b:
            print(f"  (14,5) LP+PSD S_{k:2d}: {b}")
        else:
            print(
                f"  (14,5) LP+PSD S_{k:2d} (/{b['C_nk']:4d}): [{b['S_min']:.4f}, {b['S_max']:.4f}] "
                f"(cuts={b['cuts_lo']}/{b['cuts_hi']}, eig={b['eig_lo']:.2e}/{b['eig_hi']:.2e})"
            )
    report["14_5_lp"] = r14_lp
    report["14_5_psd"] = r14_psd

    # 3. Branch (14, 5) on S_14 in {0, 1} and S_2 = 91 (full L_2!)
    print("\n=== 3. Target (14, 5) Branches (S_14 in {0,1}, and S_2=91) ===")
    for s14 in (0, 1):
        rb = audit_layer_bounds(14, 5, [2, 3, 13], use_psd=True, fixed_p={14: float(s14)})
        print(f"  (14,5) S_14={s14} feasible={rb['feasible']}")
        if rb["feasible"]:
            for k, b in rb["bounds"].items():
                print(f"    S_{k:2d}: [{b['S_min']:.4f}, {b['S_max']:.4f}] (cuts={b['cuts_lo']}/{b['cuts_hi']})")
        report[f"14_5_s14_{s14}"] = rb

    for s14 in (0, 1):
        rb2 = audit_layer_bounds(14, 5, [3, 4, 12, 13], use_psd=True, fixed_p={2: 1.0, 14: float(s14)})
        print(f"  (14,5) S_2=91, S_14={s14} feasible={rb2['feasible']}")
        if rb2["feasible"]:
            for k, b in rb2["bounds"].items():
                print(f"    S_{k:2d}: [{b['S_min']:.4f}, {b['S_max']:.4f}]")
        report[f"14_5_s2full_s14_{s14}"] = rb2

    # 4. Target (20, 6) Pure LP check (fast subset J = [2,3,4,5,6,18,19,20] first)
    print("\n=== 4. Target (20, 6): Subset-J Terwilliger LP ===")
    m20 = build_binomial_terwilliger(20, 6, j_slices=[2, 3, 4, 5, 6, 7, 17, 18, 19])
    for k in (2, 3, 18, 19, 20):
        c_nk = math.comb(20, k)
        lo = optimize_with_psd_cuts(m20, m20.p_form[k], sense="min", use_psd=False)
        hi = optimize_with_psd_cuts(m20, m20.p_form[k], sense="max", use_psd=False)
        print(f"  (20,6) LP S_{k:2d} (/{c_nk:4d}): [{lo['value']*c_nk:.4f}, {hi['value']*c_nk:.4f}]")
    report["elapsed_sec"] = time.perf_counter() - t0
    (out_dir / "route_b_diag.json").write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
    print(f"\nCompleted in {report['elapsed_sec']:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
