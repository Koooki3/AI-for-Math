"""Deep Route A Weighted-Block Symmetrization LP Screen:
1. Exhaustive screen of known-gadget weighted compositions for:
   - D = 5 (up to m = 13, s = 14)
   - D = 6 (up to m = 18, s >= 19)
   - D = 7 (up to m = 16, s >= 23)
   - D = 8 (up to m = 15, s >= 28)
   - D = 9 (up to m = 14, s >= 37)
   - D = 10 (up to m = 12, s >= 42)
2. Pure Self-Recursive Weighted-Composition Scan:
   Check arbitrary integer weight tuples w (2 or 3 distinct weights, m <= 14) with
   Phi_Kush(w, D) = sum_i (w_i / D)^{log_3 6} > 1.0001 to see WHICH (if any!)
   small-m self-recursive profiles even pass the weighted-block symmetrization LP!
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

# Reuse weighted_sym_lp_feasible from screen script
sys.path.insert(0, str(Path(__file__).resolve().parent))
from degsens.weighted_comp import (  # noqa: E402
    KNOWN_BEST_SENS,
    KNOWN_UPPER_BOUNDS,
    enumerate_breakthrough_weight_profiles,
)
from mri.certificates import beats_kushilevitz_exact  # noqa: E402
from run_tier1_weighted_sym_screen import weighted_sym_lp_feasible  # noqa: E402

KUSH = math.log(6.0) / math.log(3.0)


def main() -> int:
    t0 = time.perf_counter()
    out_dir = Path(__file__).resolve().parents[1] / "work" / "tier1-route-a-deep"
    out_dir.mkdir(parents=True, exist_ok=True)
    report: dict = {"gadget_screen": {}, "self_recursive_2block": [], "self_recursive_3block": []}

    # --- 1. Exhaustive known-gadget screen at higher m ---
    print("=== 1. Deep Weighted-Block Symmetrization Screen (Known Gadgets) ===")
    configs = [
        (5, 13, 14, 14),
        (6, 18, 19, 20),
        (7, 16, 23, 28),
        (8, 15, 28, 36),
        (9, 13, 37, 46),
        (10, 11, 43, 60),
    ]
    for target_d, max_m, min_s, max_s in configs:
        t_d = time.perf_counter()
        profiles = enumerate_breakthrough_weight_profiles(
            target_d, min_m=3, max_m=max_m, min_sens=min_s, max_sens=max_s
        )
        # Filter out trivial all-1s (w=(1^m)) since that's unweighted search
        profiles = [p for p in profiles if p[0][0] >= 2]
        survivors = []
        for w_tuple, comp_s in profiles:
            ok, nvars, _ = weighted_sym_lp_feasible(w_tuple, target_d)
            if ok:
                survivors.append(
                    {
                        "weights": list(w_tuple),
                        "m": len(w_tuple),
                        "composed_sens": comp_s,
                        "beats_kushilevitz": beats_kushilevitz_exact(comp_s, target_d),
                        "sym_vars": nvars,
                    }
                )
        dt = time.perf_counter() - t_d
        kush_cnt = sum(1 for s in survivors if s["beats_kushilevitz"])
        print(
            f"\nD={target_d:2d} (m<={max_m:2d}, s in [{min_s},{max_s}], known LB={KNOWN_BEST_SENS.get(target_d, '?')}): "
            f"screened {len(profiles):4d} in {dt:5.2f}s -> {len(survivors):3d} LP-FEASIBLE ({kush_cnt} beat Kush!)"
        )
        # Sort survivors by smallest m, then beats_kush, then highest s
        survivors.sort(key=lambda s: (not s["beats_kushilevitz"], s["m"], -s["composed_sens"]))
        for s in survivors[:20]:
            tag = "KUSH!" if s["beats_kushilevitz"] else "REC+"
            print(f"  [{tag}] s={s['composed_sens']:2d} m={s['m']:2d} sym={s['sym_vars']:3d} w={tuple(s['weights'])}")
        report["gadget_screen"][str(target_d)] = {
            "max_m": max_m,
            "min_s": min_s,
            "max_s": max_s,
            "screened": len(profiles),
            "lp_feasible": len(survivors),
            "kush_lp_feasible": kush_cnt,
            "survivors": survivors,
        }

    # --- 2. Pure Self-Recursive 2-block scan: w = (a^p, b^q) with a > b >= 1, p+q <= 14, Phi_Kush > 1 ---
    print("\n=== 2. Self-Recursive 2-Block Scan: w = (a^p, b^q), p+q <= 14, Phi_Kush > 1 ===")
    tested_2 = 0
    for d in range(4, 15):
        for a in range(2, d):
            if 2 * a > d:
                max_p = 1
            else:
                # restriction bound: coords with weight a have deg <= floor(d / a)
                r = d // a
                max_p = min(13, KNOWN_UPPER_BOUNDS.get(r, 13))
            for b in range(1, a):
                if a + b > d:
                    continue
                if math.gcd(math.gcd(a, b), d) > 1:
                    continue  # primitive ratios only
                ra = (a / d) ** KUSH
                rb = (b / d) ** KUSH
                for p in range(1, max_p + 1):
                    for q in range(1, 15 - p):
                        phi = p * ra + q * rb
                        if phi <= 1.0005:
                            continue
                        w_tuple = (a,) * p + (b,) * q
                        tested_2 += 1
                        ok, nvars, _ = weighted_sym_lp_feasible(w_tuple, d)
                        if ok:
                            rec = {
                                "D": d,
                                "a": a,
                                "p": p,
                                "b": b,
                                "q": q,
                                "m": p + q,
                                "phi_kush": phi,
                                "sym_vars": nvars,
                            }
                            report["self_recursive_2block"].append(rec)
    report["self_recursive_2block"].sort(key=lambda r: (r["m"], -r["phi_kush"]))
    print(f"Tested {tested_2} primitive 2-block profiles (D<=14, m<=14, Phi>1) -> {len(report['self_recursive_2block'])} LP-FEASIBLE!")
    for r in report["self_recursive_2block"][:25]:
        print(
            f"  [2BLK] m={r['m']:2d} D={r['D']:2d} w=({r['a']}^{r['p']}, {r['b']}^{r['q']}) "
            f"Phi_Kush={r['phi_kush']:.5f} sym_vars={r['sym_vars']}"
        )

    report["total_elapsed_sec"] = time.perf_counter() - t0
    (out_dir / "deep_screen_summary.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nCompleted in {report['total_elapsed_sec']:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
