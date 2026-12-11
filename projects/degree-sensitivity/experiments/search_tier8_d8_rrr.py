#!/usr/bin/env python3
"""Tier-8 Track B Master Search: Fast RRR (Reflect-Reflect-Relax) Witness Search for D=8, w=(2^8, 1^k).

Tests k = 1, 2, 3, 4, 5 (and Light-Evenized k = 5) using alternating projections:
  - P_A: Exact spectral projection onto {F : deg_{(2^8, 1^k)}(F) <= 8} via fast FWHT.
  - P_B: Exact rounding to {0, 1}^{2^{8+k}} with normalization F(0,0)=0, F(e_i,0)=1, F(0,e_j)=1
         (and optional Light-Evenization F(x, ~y) = F(x, y)).

If ANY witness is found for k >= 2 (especially k = 5, which beats Kushilevitz's log_3(6)!),
it is IMMEDIATELY verified in pure Python arbitrary-precision exact integer FWHT!
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier8-d8"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def fwht_inplace(a: np.ndarray) -> np.ndarray:
    """Fast Walsh-Hadamard Transform along axis 0 (in-place, unnormalized)."""
    N = a.shape[0]
    h = 1
    while h < N:
        a = a.reshape(-1, 2, h)
        x = a[:, 0, :].copy()
        y = a[:, 1, :].copy()
        a[:, 0, :] = x + y
        a[:, 1, :] = x - y
        a = a.reshape(N)
        h *= 2
    return a


def verify_exact_int_witness(nh: int, nl: int, bits: np.ndarray, D: int = 8) -> dict[str, Any]:
    """Pure Python arbitrary-precision int FWHT verification."""
    N = 1 << (nh + nl)
    vals = [int(v) for v in bits]
    assert len(vals) == N and all(v in (0, 1) for v in vals)
    assert vals[0] == 0
    for i in range(nh):
        assert vals[1 << i] == 1
    for j in range(nl):
        assert vals[1 << (nh + j)] == 1
    w = list(vals)
    h = 1
    while h < N:
        for i in range(0, N, 2 * h):
            for k in range(h):
                a, b = w[i + k], w[i + k + h]
                w[i + k] = a + b
                w[i + k + h] = a - b
        h *= 2
    max_wd = 0
    for m in range(N):
        if w[m] != 0:
            wa = (m & ((1 << nh) - 1)).bit_count()
            wb = (m >> nh).bit_count()
            wd = 2 * wa + wb
            if wd > max_wd:
                max_wd = wd
    assert max_wd <= D, f"FAILED wdeg: {max_wd} > {D}"
    s2 = sum(vals[(1 << a) | (1 << b)] for a in range(nh) for b in range(a + 1, nh))
    s11 = sum(vals[(1 << i) | (1 << (nh + j))] for i in range(nh) for j in range(nl))
    return {"exact_verified": True, "max_wdeg": max_wd, "s2_f0": s2, "s11": s11, "weight": sum(vals)}


def run_rrr(
    nh: int,
    nl: int,
    D: int = 8,
    even_light: bool = False,
    n_restarts: int = 12,
    max_iters: int = 4000,
    beta: float = 0.5,
) -> dict[str, Any]:
    N = 1 << (nh + nl)
    # Build allowed spectral mask
    idx = np.arange(N, dtype=np.uint32)
    x_part = idx & np.uint32((1 << nh) - 1)
    y_part = idx >> np.uint32(nh)
    pop_x = np.array([int(v).bit_count() for v in x_part], dtype=np.int32)
    pop_y = np.array([int(v).bit_count() for v in y_part], dtype=np.int32)
    allowed = (2 * pop_x + pop_y) <= D
    if even_light:
        allowed &= (pop_y % 2 == 0)

    fixed_idx = [0] + [1 << i for i in range(nh)] + [1 << (nh + j) for j in range(nl)]
    fixed_val = [0.0] + [1.0] * (nh + nl)
    fixed_idx_arr = np.array(fixed_idx, dtype=np.int64)
    fixed_val_arr = np.array(fixed_val, dtype=np.float64)

    # Light-evenization pairing map
    ymask = ((1 << nl) - 1) << nh
    pair_idx = np.arange(N) ^ ymask

    def proj_A(v: np.ndarray) -> np.ndarray:
        w = fwht_inplace(v.copy())
        w[~allowed] = 0.0
        return fwht_inplace(w) / float(N)

    def proj_B(v: np.ndarray) -> np.ndarray:
        if even_light:
            v = 0.5 * (v + v[pair_idx])
        b = (v >= 0.5).astype(np.float64)
        b[fixed_idx_arr] = fixed_val_arr
        if even_light:
            b[fixed_idx_arr ^ ymask] = fixed_val_arr
        return b

    t0 = time.time()
    best_err = 1e9
    best_restart = -1
    for seed in range(n_restarts):
        rng = np.random.default_rng(20261211 + 1000 * nl + seed)
        x = rng.uniform(0.0, 1.0, size=N)
        for it in range(1, max_iters + 1):
            pb = proj_B(x)
            pa = proj_A(2.0 * pb - x)
            diff = pa - pb
            err = float(np.linalg.norm(diff))
            if err < best_err:
                best_err = err
                best_restart = seed
            if err < 1e-6:
                bits = pb.astype(np.int32)
                vcheck = verify_exact_int_witness(nh, nl, bits, D=D)
                elapsed = round(time.time() - t0, 3)
                # Save witness
                wpath = OUT_DIR / f"rrr_witness_2x{nh}_1x{nl}{'_ev' if even_light else ''}.json"
                wpath.write_text(json.dumps({"nh": nh, "nl": nl, "D": D, "even_light": even_light, "seed": seed, "iter": it, **vcheck, "truth_table": bits.tolist()}), encoding="utf-8")
                return {
                    "nh": nh, "nl": nl, "even_light": even_light,
                    "found": True, "seed": seed, "iter": it, "elapsed_s": elapsed,
                    "best_err": err, **vcheck, "witness_file": str(wpath.name),
                }
            x = x + beta * diff
    return {
        "nh": nh, "nl": nl, "even_light": even_light,
        "found": False, "n_restarts": n_restarts, "max_iters": max_iters,
        "elapsed_s": round(time.time() - t0, 3), "best_err": round(best_err, 6), "best_restart": best_restart,
    }


def main() -> None:
    print("=== Tier-8 Track B: RRR Witness Search for D=8, w=(2^8, 1^k) ===")
    configs = [
        (8, 1, False, 6, 3000),
        (8, 2, False, 10, 4000),
        (8, 3, False, 10, 4000),
        (8, 4, False, 12, 5000),
        (8, 5, False, 16, 6000),
        (8, 5, True, 16, 6000),
    ]
    results = []
    for nh, nl, ev, nr, mi in configs:
        r = run_rrr(nh, nl, D=8, even_light=ev, n_restarts=nr, max_iters=mi)
        results.append(r)
        tag = f"FOUND! (seed={r['seed']}, iter={r['iter']}, s2={r['s2_f0']}, s11={r['s11']})" if r["found"] else f"not found (best_err={r['best_err']})"
        print(f"  (2^{nh}, 1^{nl}) even={str(ev):5s} -> {tag} [{r['elapsed_s']}s]", flush=True)

    out_path = OUT_DIR / "tier8_d8_rrr_search.json"
    out_path.write_text(json.dumps({"results": results}, indent=2), encoding="utf-8")
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
