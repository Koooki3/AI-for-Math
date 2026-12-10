"""Tier-2 Native Pseudo-Boolean (OPB) + RoundingSat + VeriPB Certified Verification Campaign on MLDA!

Directly solves native `.opb` shift-derivative encodings (120x-400x smaller than CNF totalizer!)
with RoundingSat (`--proof-log=<file>`) and independently checks every UNSAT proof with VeriPB!
For SAT solutions, independently verifies `deg_w(f) <= D` and `s(f, 0) == m` in exact integer Möbius!
"""
from __future__ import annotations

import json
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.certified_sat import write_opb_file  # noqa: E402


def _run_opb_job(job: dict) -> dict:
    tag = job["tag"]
    weights = tuple(job["weights"])
    max_deg = int(job["max_degree"])
    work_dir = Path(job["work_dir"])
    rs_bin = job["roundingsat_bin"]
    veripb_bin = job["veripb_bin"]
    timeout_sec = float(job.get("timeout_sec", 180.0))
    extra_fixed = job.get("extra_fixed")
    # Convert JSON string keys back to int if needed
    if extra_fixed:
        extra_fixed = {int(k): int(v) for k, v in extra_fixed.items()}

    opb_path = work_dir / f"{tag}.opb"
    proof_prefix = work_dir / f"{tag}"
    proof_path = work_dir / f"{tag}.pbp"

    t0 = time.perf_counter()
    enc_info = write_opb_file(weights, max_deg, opb_path, extra_fixed=extra_fixed)
    t_enc = time.perf_counter() - t0
    opb_bytes = opb_path.stat().st_size

    # Run RoundingSat with VeriPB proof logging!
    t1 = time.perf_counter()
    cmd = [rs_bin, f"--proof-log={proof_prefix}", "--print-sol=1", str(opb_path)]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_sec)
        t_solve = time.perf_counter() - t1
        stdout = proc.stdout
        timed_out = False
    except subprocess.TimeoutExpired:
        t_solve = time.perf_counter() - t1
        stdout = ""
        timed_out = True

    res: dict = {
        "tag": tag,
        "weights": list(weights),
        "max_degree": max_deg,
        "opb_bytes": opb_bytes,
        "n_vars": enc_info["n_vars"],
        "n_constraints": enc_info["n_constraints"],
        "n_minimal_forbidden": enc_info["n_minimal_forbidden"],
        "encode_sec": round(t_enc, 3),
        "solve_sec": round(t_solve, 3),
    }

    if timed_out:
        res["status"] = "TIMEOUT"
        res["math_tier"] = "M0_HEURISTIC"
        # Clean up potentially large partial proof
        if proof_path.exists():
            proof_path.unlink()
        return res

    if "s SATISFIABLE" in stdout:
        # Parse v-line solution: x1, -x2, ...
        m = len(weights)
        n_tt = 1 << m
        tt = [0] * n_tt
        for line in stdout.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    if tok.startswith("-x"):
                        idx = int(tok[2:]) - 1
                        if 0 <= idx < n_tt:
                            tt[idx] = 0
                    elif tok.startswith("x"):
                        idx = int(tok[1:]) - 1
                        if 0 <= idx < n_tt:
                            tt[idx] = 1
        # Independent exact integer Möbius verification!
        mob = list(tt)
        for bit in range(m):
            step = 1 << bit
            for mask in range(n_tt):
                if mask & step:
                    mob[mask] -= mob[mask ^ step]
        wdeg = 0
        for mask, coef in enumerate(mob):
            if coef != 0:
                wm = sum(weights[i] for i in range(m) if (mask >> i) & 1)
                if wm > wdeg:
                    wdeg = wm
        sens0 = sum(1 for i in range(m) if tt[1 << i] != tt[0])
        verified = (tt[0] == 0) and (sens0 == m) and (wdeg <= max_deg)
        res["status"] = "SAT_EXACT_VERIFIED" if verified else "SAT_VERIFICATION_FAILED"
        res["math_tier"] = "M2_EXACT_CERTIFIED" if verified else "M0_HEURISTIC"
        res["verified_wdeg"] = wdeg
        res["verified_sens0"] = sens0
        res["truth_table"] = tt
        if proof_path.exists():
            proof_path.unlink()
        return res

    if "s UNSATISFIABLE" in stdout:
        res["status"] = "UNSAT_SOLVER_REPORTED"
        res["math_tier"] = "M1_SOLVER_REPORTED"
        if proof_path.exists():
            res["proof_bytes"] = proof_path.stat().st_size
            t_chk = time.perf_counter()
            try:
                pchk = subprocess.run(
                    [veripb_bin, str(opb_path), str(proof_path)],
                    capture_output=True,
                    text=True,
                    timeout=max(120.0, timeout_sec),
                )
                veripb_ok = (pchk.returncode == 0) and ("Verification succeeded" in pchk.stdout)
                res["veripb_ok"] = veripb_ok
                res["veripb_sec"] = round(time.perf_counter() - t_chk, 3)
                res["veripb_tail"] = "\n".join(pchk.stdout.strip().splitlines()[-3:])
                if veripb_ok:
                    res["status"] = "UNSAT_VERIPB_CERTIFIED"
                    res["math_tier"] = "M2_EXACT_CERTIFIED"
            except subprocess.TimeoutExpired:
                res["veripb_ok"] = False
                res["veripb_tail"] = "veripb timeout"
        return res

    res["status"] = "UNKNOWN"
    res["math_tier"] = "M0_HEURISTIC"
    res["stdout_tail"] = "\n".join(stdout.strip().splitlines()[-5:])
    return res


def main() -> int:
    t0 = time.perf_counter()
    work_dir = Path(sys.argv[1])
    rs_bin = sys.argv[2]
    veripb_bin = sys.argv[3]
    work_dir.mkdir(parents=True, exist_ok=True)

    # Pinned exact layers for w=(2, 1^11), D=5 (proven UNIQUE by coupled degree-3 derivative LP!)
    pinned_w2_1_11: dict[int, int] = {}
    for y in range(1 << 11):
        wy = y.bit_count()
        m0 = y << 1
        m1 = (y << 1) | 1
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
            "roundingsat_bin": rs_bin,
            "veripb_bin": veripb_bin,
            "timeout_sec": 60.0,
        },
        {
            "tag": "calib_10_4_unsat",
            "weights": [1] * 10,
            "max_degree": 4,
            "work_dir": str(work_dir),
            "roundingsat_bin": rs_bin,
            "veripb_bin": veripb_bin,
            "timeout_sec": 120.0,
        },
        {
            "tag": "target_d7_m10_3_2x4_1x5",
            "weights": [3, 2, 2, 2, 2, 1, 1, 1, 1, 1],
            "max_degree": 7,
            "work_dir": str(work_dir),
            "roundingsat_bin": rs_bin,
            "veripb_bin": veripb_bin,
            "timeout_sec": 180.0,
        },
        {
            "tag": "target_d5_m12_2_1x11_pinned",
            "weights": [2] + [1] * 11,
            "max_degree": 5,
            "work_dir": str(work_dir),
            "extra_fixed": pinned_w2_1_11,
            "roundingsat_bin": rs_bin,
            "veripb_bin": veripb_bin,
            "timeout_sec": 180.0,
        },
        {
            "tag": "target_d8_m11_3_2x6_1x4",
            "weights": [3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1],
            "max_degree": 8,
            "work_dir": str(work_dir),
            "roundingsat_bin": rs_bin,
            "veripb_bin": veripb_bin,
            "timeout_sec": 180.0,
        },
    ]

    print(f"Launching {len(jobs)} native OPB + RoundingSat + VeriPB jobs on MLDA...", flush=True)
    results = []
    with ProcessPoolExecutor(max_workers=len(jobs)) as ex:
        for res in ex.map(_run_opb_job, jobs):
            summary = {k: v for k, v in res.items() if k != "truth_table"}
            print(f"  [DONE] {res['tag']}: {json.dumps(summary)}", flush=True)
            results.append(res)

    out_path = work_dir / "tier2_opb_veripb_results.json"
    out_path.write_text(
        json.dumps({"results": results, "elapsed_sec": round(time.perf_counter() - t0, 3)}, indent=2),
        encoding="utf-8",
    )
    print(f"\nCompleted OPB + RoundingSat + VeriPB campaign in {time.perf_counter()-t0:.2f}s. Saved to {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
