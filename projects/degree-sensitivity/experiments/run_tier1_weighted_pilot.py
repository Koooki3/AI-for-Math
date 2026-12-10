"""Tier-1 Route A Pilot: Weighted Boolean Composition Anatomy, Extension & Exhaustive Low-m Sweep.

1. Parses and analyzes [Wei2026] outerG9 (9-bit -> (13,5)) and [R2026] G8 (8-bit -> (22,7)):
   - Exact Mobius verification (M2)
   - Self-recursive weighted composition exponent alpha_wc(F)
   - Best discrete gadget substitutions up to degree 12
2. Tests exact 1-bit weighted extensions of outerG9 -> (14,5) and G8 -> (23,7), (24,7).
3. Sweeps unrestricted exact weighted-outer MILP across promising profiles for D = 5, 6, 7, 8, 9 (m <= 9)
   with exact rational LP Farkas certification on LP-infeasible profiles.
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

from degsens.weighted_comp import (  # noqa: E402
    KNOWN_BEST_SENS,
    best_discrete_gadget_substitution,
    enumerate_breakthrough_weight_profiles,
    equal_weight_cyclic_generators,
    load_wei_outer_g9,
    optimize_recursive_weighted_exponent,
    r2026_outer_g8,
    solve_weighted_outer_milp,
)
from mri.certificates import (  # noqa: E402
    beats_kushilevitz_exact,
    verify_weighted_outer_witness,
)

KUSH_EXP = math.log(6.0) / math.log(3.0)


def main() -> int:
    t_start = time.perf_counter()
    out_dir = Path(__file__).resolve().parents[1] / "work" / "tier1-route-a-pilot"
    out_dir.mkdir(parents=True, exist_ok=True)
    report: dict = {"kushilevitz_exponent": KUSH_EXP, "anatomy": {}, "extensions": [], "sweep": []}

    # --- 1. Anatomy of [Wei2026] outerG9 and [R2026] G8 ---
    print("=== 1. Anatomy of [Wei2026] outerG9 and [R2026] G8 ===")
    wei_path = (
        Path(__file__).resolve().parents[1]
        / "work"
        / "ref-degree-sensitivity-lean"
        / "DegreeSensitivity"
        / "Witnesses.lean"
    )
    g9_tt, g9_w, g9_d = load_wei_outer_g9(wei_path)
    g9_v = verify_weighted_outer_witness(g9_tt, g9_w, claimed_max_wdeg=g9_d)
    assert g9_v.valid and g9_v.sensitivity_origin == 9, g9_v
    g9_alpha, g9_optw = optimize_recursive_weighted_exponent(g9_tt, 9, seed_weights=list(g9_w))
    g9_subs = best_discrete_gadget_substitution(g9_tt, 9, max_target_deg=12)
    print(
        f"Wei outerG9: valid={g9_v.valid} wdeg={g9_v.weighted_degree} udeg={g9_v.unweighted_degree} "
        f"monomials={g9_v.nonzero_monomials} alpha_wc={g9_alpha:.6f} (Kush={KUSH_EXP:.6f})"
    )
    for s in g9_subs:
        if s["beats_known_lb"] or s["beats_kushilevitz"]:
            print("  [NEW RECORD via outerG9 re-substitution!]", s)
    report["anatomy"]["wei_outerG9"] = {
        "verdict": g9_v.__dict__,
        "alpha_wc": g9_alpha,
        "opt_weights": g9_optw,
        "best_substitutions": g9_subs,
    }

    g8_tt, g8_w, g8_d = r2026_outer_g8()
    g8_v = verify_weighted_outer_witness(g8_tt, g8_w, claimed_max_wdeg=g8_d)
    assert g8_v.valid and g8_v.sensitivity_origin == 8, g8_v
    g8_alpha, g8_optw = optimize_recursive_weighted_exponent(g8_tt, 8, seed_weights=list(g8_w))
    g8_subs = best_discrete_gadget_substitution(g8_tt, 8, max_target_deg=12)
    print(
        f"R2026 G8:    valid={g8_v.valid} wdeg={g8_v.weighted_degree} udeg={g8_v.unweighted_degree} "
        f"monomials={g8_v.nonzero_monomials} alpha_wc={g8_alpha:.6f} (Kush={KUSH_EXP:.6f})"
    )
    for s in g8_subs:
        if s["beats_known_lb"] or s["beats_kushilevitz"]:
            print("  [NEW RECORD via R2026 G8 re-substitution!]", s)
    report["anatomy"]["r2026_G8"] = {
        "verdict": g8_v.__dict__,
        "alpha_wc": g8_alpha,
        "opt_weights": g8_optw,
        "best_substitutions": g8_subs,
    }

    # --- 2. Direct 1-bit weighted extensions of outerG9 and G8 ---
    print("\n=== 2. Exact 1-bit Weighted Extensions ===")
    # Fix bit 9 = 0 to g9_tt (masks 0..511), search for bit 9 = 1 (masks 512..1023) with weights (2,2,1^8), D=5!
    fixed_g9 = {mask: g9_tt[mask] for mask in range(512)}
    ext_g9 = solve_weighted_outer_milp(
        (2, 2, 1, 1, 1, 1, 1, 1, 1, 1),
        5,
        time_limit_sec=20.0,
        symmetry_desc="EXTEND_WEI_OUTERG9",
        fixed_values=fixed_g9,
        certify_lp_farkas=True,
    )
    print(
        f"Extend outerG9 -> (14,5): status={ext_g9.status} tier={ext_g9.math_tier} "
        f"vars={ext_g9.num_vars} eqs={ext_g9.num_constraints} t={ext_g9.elapsed_sec:.2f}s "
        f"gap={ext_g9.farkas_gap}"
    )
    report["extensions"].append(
        {
            "name": "extend_wei_outerG9_to_14_5",
            "status": ext_g9.status,
            "tier": ext_g9.math_tier,
            "elapsed": ext_g9.elapsed_sec,
            "farkas_gap": ext_g9.farkas_gap,
        }
    )

    # Fix bit 8 = 0 to g8_tt (masks 0..255), search for bit 8 = 1 (masks 256..511) with weights (3,3,2,2,1^5), D=7 -> (23,7)!
    fixed_g8 = {mask: g8_tt[mask] for mask in range(256)}
    ext_g8 = solve_weighted_outer_milp(
        (3, 3, 2, 2, 1, 1, 1, 1, 1),
        7,
        time_limit_sec=20.0,
        symmetry_desc="EXTEND_R2026_G8",
        fixed_values=fixed_g8,
        certify_lp_farkas=True,
    )
    print(
        f"Extend R2026 G8 -> (23,7): status={ext_g8.status} tier={ext_g8.math_tier} "
        f"vars={ext_g8.num_vars} eqs={ext_g8.num_constraints} t={ext_g8.elapsed_sec:.2f}s "
        f"gap={ext_g8.farkas_gap}"
    )
    report["extensions"].append(
        {
            "name": "extend_r2026_G8_to_23_7",
            "status": ext_g8.status,
            "tier": ext_g8.math_tier,
            "elapsed": ext_g8.elapsed_sec,
            "farkas_gap": ext_g8.farkas_gap,
        }
    )
    if ext_g8.status == "FOUND" and ext_g8.truth_table is not None:
        (out_dir / "witness_23_7_ext_g8.json").write_text(
            json.dumps({"weights": list(ext_g8.weights), "D": 7, "tt": ext_g8.truth_table}),
            encoding="utf-8",
        )

    # --- 3. Systematic Exact Unrestricted Sweep over D = 5, 6, 7, 8, 9 ---
    print("\n=== 3. Systematic Exact Weighted-Outer Sweep (Local Pilot) ===")
    sweep_cfg = [
        (5, 9, 50, 12.0),
        (6, 9, 50, 10.0),
        (7, 8, 60, 4.0),
        (8, 8, 35, 3.0),
        (9, 8, 35, 3.0),
    ]
    for target_d, max_m_d, cap_n, tlim in sweep_cfg:
        profiles = enumerate_breakthrough_weight_profiles(target_d, min_m=3, max_m=max_m_d)[:cap_n]
        print(
            f"\n-- Target D={target_d} (known LB={KNOWN_BEST_SENS[target_d]}): "
            f"testing {len(profiles)} profiles (m<={max_m_d}) --"
        )
        for w_tuple, comp_s in profiles:
            m = len(w_tuple)
            beats = beats_kushilevitz_exact(comp_s, target_d)
            res = solve_weighted_outer_milp(
                w_tuple,
                target_d,
                time_limit_sec=tlim,
                certify_lp_farkas=(m <= 7),
            )
            tag = "KUSH!" if beats else "REC+"
            print(
                f"  [{tag}] D={target_d} s={comp_s:2d} m={m} w={w_tuple}: "
                f"{res.status} ({res.math_tier}) vars={res.num_vars} eqs={res.num_constraints} t={res.elapsed_sec:.2f}s"
            )
            rec = {
                "target_d": target_d,
                "composed_sens": comp_s,
                "beats_kushilevitz": beats,
                "weights": list(w_tuple),
                "m": m,
                "symmetry": res.symmetry_desc,
                "status": res.status,
                "math_tier": res.math_tier,
                "num_vars": res.num_vars,
                "num_constraints": res.num_constraints,
                "elapsed_sec": res.elapsed_sec,
                "farkas_gap": res.farkas_gap,
                "rational_bracket": list(res.rational_bracket) if res.rational_bracket else None,
            }
            if res.status == "FOUND" and res.truth_table is not None:
                alpha_wc, _ = optimize_recursive_weighted_exponent(
                    res.truth_table, m, seed_weights=list(w_tuple)
                )
                rec["alpha_wc"] = alpha_wc
                rec["cert_sha256"] = res.verdict.cert_sha256 if res.verdict else None
                wfile = out_dir / f"witness_D{target_d}_s{comp_s}_m{m}_{'_'.join(map(str, w_tuple))}.json"
                wfile.write_text(
                    json.dumps(
                        {
                            "target_d": target_d,
                            "composed_sens": comp_s,
                            "weights": list(w_tuple),
                            "truth_table": res.truth_table,
                            "beats_kushilevitz": beats,
                            "rational_bracket": rec["rational_bracket"],
                            "alpha_wc": alpha_wc,
                            "cert_sha256": rec["cert_sha256"],
                        },
                        indent=2,
                    ),
                    encoding="utf-8",
                )
                print(f"    *** VERIFIED M2 WITNESS SAVED: {wfile.name} (alpha_wc={alpha_wc:.6f}) ***")
            report["sweep"].append(rec)

            # If m == 9 timed out unrestricted, also try cyclic symmetry on equal-weight blocks
            if m == 9 and res.status == "TIME_LIMIT":
                gens = equal_weight_cyclic_generators(w_tuple, min_block_for_sym=3)
                if gens:
                    res_sym = solve_weighted_outer_milp(
                        w_tuple,
                        target_d,
                        time_limit_sec=10.0,
                        symmetry_generators=gens,
                        symmetry_desc="CYCLIC_EQUAL_WEIGHT_BLOCKS",
                        certify_lp_farkas=True,
                    )
                    print(
                        f"    [SYM] D={target_d} s={comp_s:2d} w={w_tuple}: "
                        f"{res_sym.status} ({res_sym.math_tier}) vars={res_sym.num_vars} t={res_sym.elapsed_sec:.2f}s"
                    )
                    report["sweep"].append(
                        {
                            "target_d": target_d,
                            "composed_sens": comp_s,
                            "beats_kushilevitz": beats,
                            "weights": list(w_tuple),
                            "m": m,
                            "symmetry": res_sym.symmetry_desc,
                            "status": res_sym.status,
                            "math_tier": res_sym.math_tier,
                            "num_vars": res_sym.num_vars,
                            "num_constraints": res_sym.num_constraints,
                            "elapsed_sec": res_sym.elapsed_sec,
                            "farkas_gap": res_sym.farkas_gap,
                        }
                    )

    report["total_elapsed_sec"] = time.perf_counter() - t_start
    (out_dir / "pilot_summary.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nDone in {report['total_elapsed_sec']:.2f}s. Summary saved to {out_dir / 'pilot_summary.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
