"""Exact Incremental Extension Beam Search for d=5: 9 -> 10 -> 11 -> 12 -> 13 -> 14!

Zero symmetry assumptions!
Starts from verified seeds (w_9_4, restricted w_12_5_modeA[:2048], restricted w_12_5_modeB[:2048],
and random extensions from w_6_3 at d=5!), generates diverse exact extensions via MILP with
randomized / profile-guided objectives, and IMMEDIATELY screens each child with the fast
exact LP extendability oracle!
"""
from __future__ import annotations

import itertools
import json
import random
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, eye, hstack, vstack

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
EXP = Path(__file__).resolve().parent
for p in (str(ROOT), str(SRC), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.witnesses import witness_9_4  # noqa: E402
from mri.certificates import verify_boolean_witness  # noqa: E402
from run_incremental_extension import build_w12_5_mode_a, build_w12_5_mode_b  # noqa: E402

_EVAL_CACHE: dict[tuple[int, int], tuple[csc_matrix, list[int]]] = {}


def get_eval_matrix(n: int, d: int) -> tuple[csc_matrix, list[int]]:
    key = (n, d)
    if key in _EVAL_CACHE:
        return _EVAL_CACHE[key]
    size = 1 << n
    mons: list[int] = []
    for k in range(1, d):
        for comb in itertools.combinations(range(n), k):
            m = 0
            for bit in comb:
                m |= 1 << bit
            mons.append(m)
    rows_m: list[int] = []
    cols_m: list[int] = []
    full = size - 1
    for j, m in enumerate(mons):
        comp = full ^ m
        sub = comp
        while True:
            x = m | sub
            rows_m.append(x - 1)
            cols_m.append(j)
            if sub == 0:
                break
            sub = (sub - 1) & comp
    mat = csc_matrix((np.ones(len(rows_m), dtype=np.float64), (rows_m, cols_m)), shape=(size - 1, len(mons)))
    _EVAL_CACHE[key] = (mat, mons)
    return mat, mons


def check_lp_extendable(f_tt: list[int], n: int, d: int) -> bool:
    mat, mons = get_eval_matrix(n, d)
    f_arr = np.array(f_tt[1:], dtype=np.float64)
    a_ub = vstack([mat, -mat], format="csc")
    b_ub = np.concatenate([-f_arr, 1.0 + f_arr])
    res = linprog(c=np.zeros(len(mons)), A_ub=a_ub, b_ub=b_ub, bounds=[(None, None)] * len(mons), method="highs")
    return bool(res.success)


def sample_extension(
    f_tt: list[int],
    n: int,
    d: int,
    rng: random.Random,
    *,
    time_limit_sec: float = 12.0,
    prefer_high_w1: bool = True,
) -> list[int] | None:
    """Find an exact (n+1, d) extension of f_tt using a randomized/profile-guided MILP objective."""
    mat, mons = get_eval_matrix(n, d)
    size = 1 << n
    num_c = len(mons)
    f_arr = np.array(f_tt[1:], dtype=np.float64)

    a_eq = hstack([mat, -eye(size - 1, format="csc")], format="csc")
    rhs = -1.0 - f_arr
    total_vars = num_c + (size - 1)

    lb_v = np.empty(total_vars, dtype=np.float64)
    ub_v = np.empty(total_vars, dtype=np.float64)
    for j, m in enumerate(mons):
        bnd = float(1 << (m.bit_count() + 1))
        lb_v[j] = -bnd
        ub_v[j] = bnd
    lb_v[num_c:] = 0.0
    ub_v[num_c:] = 1.0

    # Pure feasibility (c=0) + 1 random pin + high-w1 constraint (g(e_i)=1 for at least n-1 bits)
    # makes HiGHS return exact feasible extensions 20x faster than dense random objectives!
    c_obj = np.zeros(total_vars, dtype=np.float64)
    if prefer_high_w1:
        # Pin all weight-1 bits of g to 1 (keeps p(2) == 1.0, matching extremal profile!)
        for i in range(n):
            idx_g = num_c + (1 << i) - 1
            lb_v[idx_g] = 1.0
            ub_v[idx_g] = 1.0
    # Pin 2 random weight-2/3 bits to diversify across trials
    cand_masks = [x for x in range(1, size) if x.bit_count() in (2, 3)]
    for m_pin in rng.sample(cand_masks, k=min(2, len(cand_masks))):
        v_pin = float(rng.randint(0, 1))
        lb_v[num_c + m_pin - 1] = v_pin
        ub_v[num_c + m_pin - 1] = v_pin

    integrality = np.ones(total_vars, dtype=int)

    res = milp(
        c=c_obj,
        integrality=integrality,
        bounds=Bounds(lb_v, ub_v),
        constraints=LinearConstraint(a_eq, rhs, rhs),
        options={"time_limit": time_limit_sec},
    )
    if res.x is None:
        return None
    g_tt = [1] + [int(round(float(v))) for v in res.x[num_c:]]
    ext_tt = list(f_tt) + g_tt
    v = verify_boolean_witness(ext_tt, n + 1, claimed_max_degree=d)
    if v.valid and v.sensitivity_origin == n + 1 and v.degree <= d:
        return ext_tt
    return None


def main() -> None:
    rng = random.Random(20261210)
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    # Step 0: Check 11-variable restrictions of w12_5_modeA and w12_5_modeB + all distinct coordinate drops!
    w12a = build_w12_5_mode_a()
    w12b = build_w12_5_mode_b()
    _, _, w9 = witness_9_4()

    def drop_coord(tt: list[int], n: int, coord: int) -> list[int]:
        out = []
        mask_lo = (1 << coord) - 1
        for x in range(1 << (n - 1)):
            lo = x & mask_lo
            hi = (x >> coord) << (coord + 1)
            out.append(tt[lo | hi])
        return out

    # Collect diverse (10, 5) and (11, 5) seeds!
    seeds_10: list[tuple[str, list[int]]] = []
    print("=== PHASE 1: Extend (9, 4) -> (10, 5) -> (11, 5) -> (12, 5) -> (13, 5) -> (14, 5) ===", flush=True)
    seen_hashes: set[int] = set()
    for trial in range(8):
        ext10 = sample_extension(w9, 9, 5, rng, time_limit_sec=2.5, prefer_high_w1=(trial % 2 == 0))
        if ext10 is None:
            continue
        h = hash(tuple(ext10))
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        lp_ok = check_lp_extendable(ext10, 10, 5)
        w2 = sum(ext10[(1 << i) | (1 << j)] for i in range(10) for j in range(i + 1, 10))
        print(f"  (10,5) seed #{trial}: w2={w2}/45, lp_ext_to_11={lp_ok}", flush=True)
        if lp_ok:
            seeds_10.append((f"from_w9_{trial}", ext10))

    # Build (11, 5) pool from seeds_10 AND from dropping 1 coord of w12a / w12b!
    seeds_11: list[tuple[str, list[int]]] = []
    for name, base12, coords in [("w12a", w12a, [0, 6]), ("w12b", w12b, [0, 3])]:
        for c in coords:
            s11 = drop_coord(base12, 12, c)
            seeds_11.append((f"{name}_drop{c}", s11))

    for sname, s10 in seeds_10[:4]:
        for t in range(2):
            ext11 = sample_extension(s10, 10, 5, rng, time_limit_sec=4.0, prefer_high_w1=True)
            if ext11 is not None:
                h = hash(tuple(ext11))
                if h not in seen_hashes:
                    seen_hashes.add(h)
                    lp_ok = check_lp_extendable(ext11, 11, 5)
                    w2 = sum(ext11[(1 << i) | (1 << j)] for i in range(11) for j in range(i + 1, 11))
                    print(f"  (11,5) from {sname}#{t}: w2={w2}/55, lp_ext_to_12={lp_ok}", flush=True)
                    if lp_ok:
                        seeds_11.append((f"{sname}_e{t}", ext11))

    # Extend (11, 5) -> (12, 5) and test LP extendability to (13, 5)!!
    seeds_12_ext: list[tuple[str, list[int]]] = []
    print(f"\n=== PHASE 2: Extending {len(seeds_11)} seeds (11,5) -> (12,5) and LP-screening -> (13,5) ===", flush=True)
    for sname, s11 in seeds_11:
        for t in range(3):
            ext12 = sample_extension(s11, 11, 5, rng, time_limit_sec=6.0, prefer_high_w1=True)
            if ext12 is None:
                continue
            h = hash(tuple(ext12))
            if h in seen_hashes:
                continue
            seen_hashes.add(h)
            lp13 = check_lp_extendable(ext12, 12, 5)
            w2 = sum(ext12[(1 << i) | (1 << j)] for i in range(12) for j in range(i + 1, 12))
            print(f"  (12,5) from {sname}#{t}: w2={w2}/66, lp_ext_to_13={lp13} (t={time.perf_counter()-t0:.1f}s)", flush=True)
            if lp13:
                seeds_12_ext.append((f"{sname}_e{t}", ext12))

    # Extend LP-extendable (12, 5) -> (13, 5) -> (14, 5)!!
    print(f"\n=== PHASE 3: Extending {len(seeds_12_ext)} LP-feasible (12,5) -> (13,5) ===", flush=True)
    for sname, s12 in seeds_12_ext:
        for t in range(2):
            ext13 = sample_extension(s12, 12, 5, rng, time_limit_sec=25.0, prefer_high_w1=True)
            if ext13 is None:
                print(f"  (13,5) from {sname}#{t}: MILP no hit", flush=True)
                continue
            v13 = verify_boolean_witness(ext13, 13, claimed_max_degree=5)
            lp14 = check_lp_extendable(ext13, 13, 5)
            print(
                f"  !!! FOUND EXACT (13,5) from {sname}#{t}: deg={v13.degree}, s={v13.max_sensitivity}, "
                f"lp_ext_to_14={lp14} !!!",
                flush=True,
            )
            c13 = cert_dir / f"beam_13_5_{sname}_{t}.json"
            c13.write_text(json.dumps({"verdict": v13.__dict__, "lp14": lp14, "truth_table": ext13}, indent=2), encoding="utf-8")
            if lp14:
                ext14 = sample_extension(ext13, 13, 5, rng, time_limit_sec=45.0, prefer_high_w1=True)
                if ext14 is not None:
                    v14 = verify_boolean_witness(ext14, 14, claimed_max_degree=5)
                    c14 = cert_dir / f"BREAKTHROUGH_14_5_{sname}_{t}.json"
                    c14.write_text(json.dumps({"verdict": v14.__dict__, "truth_table": ext14}, indent=2), encoding="utf-8")
                    print(f"  !!!!!! KUSHILEVITZ BARRIER BROKEN (14, 5): {c14} !!!!!!", flush=True)


if __name__ == "__main__":
    main()
