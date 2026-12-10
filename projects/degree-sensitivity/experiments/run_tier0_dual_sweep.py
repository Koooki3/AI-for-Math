"""Tier-0 exact baseline verification & univariate / 2-point Terwilliger LP sweep."""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.symmetrization_lp import analyze_bivariate_pair_lp, analyze_univariate  # noqa: E402
from degsens.witnesses import verify_all_baselines  # noqa: E402


def main() -> None:
    print("=== BASELINES ===")
    for k, v in verify_all_baselines().items():
        print(f"{k}: n={v.n}, deg={v.degree}, s0={v.sensitivity_origin}, s={v.max_sensitivity}, exp={v.exponent:.5f}")

    print("\n=== UNIVARIATE SYMMETRIZATION LP & MILP BOUNDS ===")
    uni_summary = {}
    for d in range(2, 10):
        max_lp = 0
        max_milp = 0
        first_infeas = None
        for n in range(d, d * d + 5):
            u = analyze_univariate(n, d, check_milp=(n <= 18), extract_farkas=True)
            if u.lp_feasible:
                max_lp = n
                if u.milp_feasible:
                    max_milp = n
            else:
                first_infeas = u
                break
        assert first_infeas is not None
        uni_summary[d] = {
            "uni_lp_max": max_lp,
            "uni_milp_max": max_milp,
            "first_infeas_n": first_infeas.n,
            "farkas_certified": first_infeas.farkas_certified,
            "farkas_gap": first_infeas.farkas_gap,
        }
        print(
            f"d={d}: uni_LP_max={max_lp}, uni_MILP_max={max_milp}, "
            f"first_infeas_n={first_infeas.n}, farkas={first_infeas.farkas_certified} (gap={first_infeas.farkas_gap})"
        )

    print("\n=== 2-POINT BIVARIATE TERWILLIGER LP BOUNDS ===", flush=True)
    bi_summary = {}
    for d in range(2, 7):
        max_bi = 0
        for n in range(d, d * d + 2):
            r = analyze_bivariate_pair_lp(n, d, compute_ranges=False)
            if r["lp_feasible"]:
                max_bi = n
            else:
                bi_summary[d] = {
                    "bivar_lp_max": max_bi,
                    "first_infeas_n": n,
                    "num_vars": r["num_vars"],
                    "num_eq": r["num_eq"],
                }
                print(
                    f"d={d}: bivar_LP_max={max_bi}, first_infeas_n={n} (vars={r['num_vars']}, eq={r['num_eq']})",
                    flush=True,
                )
                break

    print("\n=== CRITICAL FRONTIER PROFILES: (6,3), (9,4), (10,4), (13,5), (14,5), (15,5), (19,6), (20,6) ===", flush=True)
    profiles = {}
    for n, d in ((6, 3), (9, 4), (10, 4), (13, 5), (14, 5), (15, 5), (19, 6), (20, 6)):
        r = analyze_bivariate_pair_lp(n, d, compute_ranges=True)
        profiles[f"{n}_{d}"] = r
        print(f"(n={n}, d={d}): bivar_feasible={r['lp_feasible']}", flush=True)
        if r["lp_feasible"]:
            print("  p_ranges:", r["p_ranges"], flush=True)

    out_dir = Path(__file__).resolve().parents[1] / "work"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "tier0_dual_sweep.json").write_text(
        json.dumps({"univariate": uni_summary, "bivariate": bi_summary, "profiles": profiles}, indent=2),
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
