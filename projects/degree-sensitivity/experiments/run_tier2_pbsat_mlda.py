"""Tier-2 MLDA Certified SAT/DRAT/LRAT + OPB Calibration & Weighted-Composition Campaign!

Tasks:
  1. Calibration A: (9, 4) SAT -> verifies shift-derivative CNF encoder finds exact M2 (9,4) witness!
  2. Calibration B: (10, 4) UNSAT -> CaDiCaL 1.9.5 + drat-trim + lrat-check independent LRAT verification!
     (Also writes native OPB file for VeriPB compatibility benchmark!)
  3. Target 1 (Upgrade Tier-1 M1 -> M2!): D=7, m=10, w=(3, 2^4, 1^5) -> CaDiCaL 1.9.5 + drat-trim + lrat-check!
  4. Target 2 (UNIQUE remaining D=5 weighted composition!): D=5, m=12, w=(2, 1^11) WITH our proven-unique
     exact pinned layers (F0[0..2, 9..11], F1[0, 1, 10, 11]) -> CaDiCaL 1.9.5 (300s budget)!
  5. Target 3 (Kushilevitz breakthrough candidate!): D=8, m=11, w=(3, 2^6, 1^4) (if SAT -> s=31, d=8,
     log31/log8 = 1.6514 > 1.6309!) -> CaDiCaL 1.9.5 (300s budget)!
"""
from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.certified_sat import solve_and_certify_sat_weighted, write_opb_file  # noqa: E402


def _run_job(job: dict) -> dict:
    return solve_and_certify_sat_weighted(
        weights=tuple(job["weights"]),
        max_degree=job["max_degree"],
        work_dir=Path(job["work_dir"]),
        tag=job["tag"],
        extra_fixed=job.get("extra_fixed"),
        layer_sums=job.get("layer_sums"),
        drat_trim_bin=job.get("drat_trim_bin"),
        lrat_check_bin=job.get("lrat_check_bin"),
        timeout_sec=job.get("timeout_sec", 180.0),
    )


def main() -> int:
    t0 = time.perf_counter()
    work_dir = Path(sys.argv[1])
    drat_trim = sys.argv[2]
    lrat_check = sys.argv[3]
    work_dir.mkdir(parents=True, exist_ok=True)

    # 1. Write native OPB for (10, 4) and D=7 w=(3,2^4,1^5)
    opb_10_4 = write_opb_file((1,) * 10, 4, work_dir / "calib_10_4.opb")
    opb_d7 = write_opb_file((3, 2, 2, 2, 2, 1, 1, 1, 1, 1), 7, work_dir / "target_d7_3_2x4_1x5.opb")
    print(f"[OPB] (10,4): {opb_10_4['n_constraints']} cons | D=7 (3,2^4,1^5): {opb_d7['n_constraints']} cons", flush=True)

    # Pinned exact layers for w=(2, 1^11), D=5 (proven UNIQUE by coupled degree-3 derivative LP!):
    # Variable 0 has weight 2 (x_1); variables 1..11 have weight 1 (y in {0,1}^11)!
    # F0 = F(0, y): S0[2]=55 (all 1), S0[9]=0 (all 0), S0[10]=0 (all 0), S0[11]=1!
    # F1 = F(1, y): S1[1]=11 (all 1), S1[10]=0 (all 0), S1[11]=0!
    pinned_w2_1_11: dict[int, int] = {}
    for y in range(1 << 11):
        wy = y.bit_count()
        m0 = y << 1  # x_1 = 0
        m1 = (y << 1) | 1  # x_1 = 1
        if wy == 2:
            pinned_w2_1_11[m0] = 1
        elif wy in (9, 10):
            pinned_w2_1_11[m0] = 0
        elif wy == 11:
            pinned_w2_1_11[m0] = 1
        if wy == 1:
            pinned_w2_1_11[m1] = 1
        elif wy in (10, 11):
            pinned_w2_1_11[m1] = 0

    jobs = [
        {
            "tag": "calib_09_4_sat",
            "weights": [1] * 9,
            "max_degree": 4,
            "work_dir": str(work_dir),
            "drat_trim_bin": drat_trim,
            "lrat_check_bin": lrat_check,
            "timeout_sec": 60.0,
        },
        {
            "tag": "calib_10_4_unsat",
            "weights": [1] * 10,
            "max_degree": 4,
            "work_dir": str(work_dir),
            "drat_trim_bin": drat_trim,
            "lrat_check_bin": lrat_check,
            "timeout_sec": 120.0,
        },
        {
            "tag": "target_d7_m10_3_2x4_1x5",
            "weights": [3, 2, 2, 2, 2, 1, 1, 1, 1, 1],
            "max_degree": 7,
            "work_dir": str(work_dir),
            "drat_trim_bin": drat_trim,
            "lrat_check_bin": lrat_check,
            "timeout_sec": 180.0,
        },
        {
            "tag": "target_d5_m12_2_1x11_pinned",
            "weights": [2] + [1] * 11,
            "max_degree": 5,
            "work_dir": str(work_dir),
            "extra_fixed": pinned_w2_1_11,
            "drat_trim_bin": drat_trim,
            "lrat_check_bin": lrat_check,
            "timeout_sec": 240.0,
        },
        {
            "tag": "target_d8_m11_3_2x6_1x4",
            "weights": [3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1],
            "max_degree": 8,
            "work_dir": str(work_dir),
            "drat_trim_bin": drat_trim,
            "lrat_check_bin": lrat_check,
            "timeout_sec": 240.0,
        },
    ]

    print(f"Launching {len(jobs)} certified SAT/DRAT/LRAT jobs in parallel on MLDA...", flush=True)
    results = []
    with ProcessPoolExecutor(max_workers=len(jobs)) as ex:
        for res in ex.map(_run_job, jobs):
            # Strip huge truth_table from stdout summary
            summary = {k: v for k, v in res.items() if k != "truth_table"}
            print(f"  [DONE] {res['tag']}: {json.dumps(summary)}", flush=True)
            results.append(res)

    out_path = work_dir / "tier2_pbsat_campaign_results.json"
    out_path.write_text(
        json.dumps(
            {
                "opb_exports": {"calib_10_4": opb_10_4, "target_d7": opb_d7},
                "results": results,
                "elapsed_sec": round(time.perf_counter() - t0, 3),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nCompleted certified PB/SAT campaign in {time.perf_counter()-t0:.2f}s. Saved to {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
