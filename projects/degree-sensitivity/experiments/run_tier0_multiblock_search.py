"""Multi-Block Direct-Product Orbit-Compressed Exact MILP Search.

Searches Boolean functions f: {0,1}^n -> {0,1} invariant under ANY direct product of
block symmetry groups:
    G_1 x G_2 x ... x G_m   (with optional inner wreath blocks like S_3 wr S_3 or A_5 wr S_2)
acting on a partition n = b_1 + b_2 + ... + b_m.

Compresses 2^n states to prod_i (# orbits of block i) and verifies EVERY found witness
with 100% exact zero-floating-point integer arithmetic!
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Sequence

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.block_wreath_search import BlockOrbitModel, build_block_model  # noqa: E402
from mri.certificates import beats_kushilevitz_exact, sha256_obj  # noqa: E402


def _sym(m: int) -> list[tuple[int, ...]]:
    if m <= 1:
        return []
    swap = (1, 0) + tuple(range(2, m))
    cyc = tuple((i + 1) % m for i in range(m))
    return [swap, cyc] if m >= 3 else [swap]


def _dih(m: int) -> list[tuple[int, ...]]:
    return [tuple((i + 1) % m for i in range(m)), tuple((m - 1 - i) % m for i in range(m))]


def _cyc(m: int) -> list[tuple[int, ...]]:
    return [tuple((i + 1) % m for i in range(m))]


def _psl2_5() -> list[tuple[int, ...]]:
    inf = 5
    t = tuple((x + 1) % 5 if x < 5 else inf for x in range(6))
    s = tuple(0 if x == inf else (inf if x == 0 else (-pow(x, -1, 5)) % 5) for x in range(6))
    return [t, s]


def _wreath_model(bm: BlockOrbitModel, k: int) -> BlockOrbitModel:
    """Lift a single-block orbit model into the compressed model for (G wr S_k)."""
    states = list(itertools.combinations_with_replacement(range(len(bm.orbits)), k))
    weights = [sum(bm.weights[u] for u in st) for st in states]
    m = len(states)
    mat = [[0] * m for _ in range(m)]
    eb = bm.eval_matrix
    perms_cache = [sorted(set(itertools.permutations(st))) for st in states]
    for u in range(m):
        su = states[u]
        wu = weights[u]
        for v in range(m):
            if weights[v] > wu:
                continue
            acc = 0
            for pv in perms_cache[v]:
                prod = 1
                for r in range(k):
                    c = eb[su[r]][pv[r]]
                    if c == 0:
                        prod = 0
                        break
                    prod *= c
                acc += prod
            mat[u][v] = acc
    return BlockOrbitModel(size=bm.size * k, orbits=[[i] for i in range(m)], weights=weights, eval_matrix=mat)


def search_multiblock(label: str, models: Sequence[BlockOrbitModel], d: int, time_limit_sec: float = 25.0) -> dict:
    t0 = time.perf_counter()
    n = sum(m.size for m in models)
    num_blocks = len(models)

    ranges = [range(len(m.weights)) for m in models]
    states = list(itertools.product(*ranges))
    state_weights = [sum(models[b].weights[st[b]] for b in range(num_blocks)) for st in states]

    mon_indices = [idx for idx, w in enumerate(state_weights) if 2 <= w <= d]
    val_indices = [idx for idx, w in enumerate(state_weights) if w >= 2]
    num_c = len(mon_indices)
    num_y = len(val_indices)
    total_vars = num_c + num_y

    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    exact_rows: list[list[tuple[int, int]]] = [[] for _ in range(num_y)]
    rhs = np.zeros(num_y, dtype=np.float64)

    mats = [m.eval_matrix for m in models]
    mon_states = [states[idx] for idx in mon_indices]
    mon_weights = [state_weights[idx] for idx in mon_indices]

    for r_idx, s_idx in enumerate(val_indices):
        su = states[s_idx]
        wu = state_weights[s_idx]
        rhs[r_idx] = -float(wu)
        rows.append(r_idx)
        cols.append(num_c + r_idx)
        vals.append(-1.0)
        for j in range(num_c):
            if mon_weights[j] > wu:
                continue
            sv = mon_states[j]
            prod = 1
            for b in range(num_blocks):
                c = mats[b][su[b]][sv[b]]
                if c == 0:
                    prod = 0
                    break
                prod *= c
            if prod:
                exact_rows[r_idx].append((j, prod))
                rows.append(r_idx)
                cols.append(j)
                vals.append(float(prod))

    a_eq = csc_matrix((vals, (rows, cols)), shape=(num_y, total_vars))
    lb = np.empty(total_vars, dtype=np.float64)
    ub = np.empty(total_vars, dtype=np.float64)
    for j in range(num_c):
        bnd = float(1 << mon_weights[j])
        lb[j] = -bnd
        ub[j] = bnd
    lb[num_c:] = 0.0
    ub[num_c:] = 1.0

    res = milp(
        c=np.zeros(total_vars, dtype=np.float64),
        integrality=np.ones(total_vars, dtype=int),
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(a_eq, rhs, rhs),
        options={"time_limit": time_limit_sec},
    )
    elapsed = time.perf_counter() - t0

    if res.success and res.x is not None:
        x_int = [int(round(float(v))) for v in res.x]
        c_int = x_int[:num_c]
        y_int = x_int[num_c:]
        # Exact zero-floating-point integer check across ALL compressed orbits!
        ok = True
        for r_idx, s_idx in enumerate(val_indices):
            wu = state_weights[s_idx]
            val = wu + sum(coeff * c_int[j] for j, coeff in exact_rows[r_idx])
            if val not in (0, 1) or val != y_int[r_idx]:
                ok = False
                break
        if not ok:
            return {"label": label, "n": n, "d": d, "status": "VERIFICATION_FAILED", "elapsed": round(elapsed, 3)}
        exp = math.log(n) / math.log(d)
        beats = beats_kushilevitz_exact(n, d)
        mon_dict = {str(mon_states[j]): c_int[j] for j in range(num_c) if c_int[j] != 0}
        return {
            "label": label,
            "n": n,
            "d": d,
            "num_states": len(states),
            "num_mon": num_c,
            "status": "FOUND_EXACT_VERIFIED",
            "elapsed": round(elapsed, 3),
            "exponent": round(exp, 6),
            "beats_kushilevitz": beats,
            "cert_sha256": sha256_obj({"label": label, "n": n, "d": d, "mon": mon_dict}),
            "monomial_coeffs": mon_dict,
        }

    st = "INFEASIBLE" if res.status == 2 else f"TIMEOUT_{res.status}"
    return {
        "label": label,
        "n": n,
        "d": d,
        "num_states": len(states),
        "num_mon": num_c,
        "status": st,
        "elapsed": round(elapsed, 3),
        "beats_kushilevitz": False,
    }


def main() -> None:
    m1 = build_block_model(1, [])
    m2 = build_block_model(2, _sym(2))
    m3 = build_block_model(3, _sym(3))
    m4s = build_block_model(4, _sym(4))
    m4d = build_block_model(4, _dih(4))
    m5d = build_block_model(5, _dih(5))
    m6a = build_block_model(6, _psl2_5())
    m6d = build_block_model(6, _dih(6))

    w_s3_2 = _wreath_model(m3, 2)
    w_s3_3 = _wreath_model(m3, 3)
    w_a5_2 = _wreath_model(m6a, 2)
    w_a5_3 = _wreath_model(m6a, 3)
    w_s4_2 = _wreath_model(m4s, 2)

    jobs = [
        # Sanity: (12, 5) = f_{3,2}(K_6, f_3, f_3) -> A5 x (S3 wr S2)!
        ("SANITY_12_5_A5_x_S3wrS2", [m6a, w_s3_2], 5, 10.0),
        # Benchmark (13, 5) discovery across rich asymmetric block structures!
        ("B5_13_A5_x_S3wrS2_x_1", [m6a, w_s3_2, m1], 5, 25.0),
        ("B5_13_A5_x_S3_x_S3_x_1", [m6a, m3, m3, m1], 5, 25.0),
        ("B5_13_A5_x_S4_x_S3", [m6a, m4s, m3], 5, 25.0),
        ("B5_13_A5_x_D4_x_S3", [m6a, m4d, m3], 5, 25.0),
        ("B5_13_A5_x_D5_x_S2", [m6a, m5d, m2], 5, 25.0),
        ("B5_13_S3wrS3_x_S3_x_1", [w_s3_3, m3, m1], 5, 25.0),
        ("B5_13_S4_x_S3wrS3", [m4s, w_s3_3], 5, 25.0),
        ("B5_13_D4_x_S3wrS3", [m4d, w_s3_3], 5, 25.0),
        ("B5_13_A5_x_A5_x_1", [m6a, m6a, m1], 5, 25.0),
        ("B5_13_A5_x_D6_x_1", [m6a, m6d, m1], 5, 25.0),
        # H1 Frontier: (14, 5) — BREAKS KUSHILEVITZ!
        ("H1_14_5_A5_x_S3wrS2_x_S2", [m6a, w_s3_2, m2], 5, 25.0),
        ("H1_14_5_A5_x_S3_x_S3_x_S2", [m6a, m3, m3, m2], 5, 25.0),
        ("H1_14_5_A5_x_S4wrS2", [m6a, w_s4_2], 5, 25.0),
        ("H1_14_5_A5_x_D5_x_S3", [m6a, m5d, m3], 5, 25.0),
        ("H1_14_5_A5_x_A5_x_S2", [m6a, m6a, m2], 5, 25.0),
        ("H1_14_5_D5_x_S3wrS3", [m5d, w_s3_3], 5, 25.0),
        ("H1_14_5_S3wrS3_x_S3_x_S2", [w_s3_3, m3, m2], 5, 25.0),
        # H3 Frontier: (19, 6), (20, 6) — BREAKS KUSHILEVITZ!
        ("H3_19_6_A5wrS2_x_S3wrS2_x_1", [w_a5_2, w_s3_2, m1], 6, 30.0),
        ("H3_19_6_A5_x_A5_x_A5_x_1", [m6a, m6a, m6a, m1], 6, 30.0),
        ("H3_19_6_A5wrS2_x_S4_x_S3", [w_a5_2, m4s, m3], 6, 30.0),
        ("H3_20_6_A5wrS2_x_S3wrS2_x_S2", [w_a5_2, w_s3_2, m2], 6, 30.0),
        # H3/H5 Frontier: d = 7! Check (21,7), (22,7), (23,7), (24,7)!!
        ("B7_21_A5wrS3_x_S3", [w_a5_3, m3], 7, 25.0),
        ("B7_22_A5wrS3_x_S4", [w_a5_3, m4s], 7, 25.0),
        ("B7_22_A5wrS3_x_S3_x_1", [w_a5_3, m3, m1], 7, 25.0),
        ("B7_23_A5wrS3_x_D5", [w_a5_3, m5d], 7, 25.0),
        ("B7_23_A5wrS3_x_S3_x_S2", [w_a5_3, m3, m2], 7, 25.0),
        ("H3_24_7_A5wrS3_x_S3wrS2", [w_a5_3, w_s3_2], 7, 30.0),
        ("H3_24_7_A5wrS2_x_A5wrS2", [w_a5_2, w_a5_2], 7, 30.0),
    ]

    out = []
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(__file__).resolve().parents[1] / "work"
    work_dir.mkdir(parents=True, exist_ok=True)

    for label, mods, d, tlim in jobs:
        r = search_multiblock(label, mods, d, time_limit_sec=tlim)
        print(
            f"[n={r['n']:2d}, d={r['d']}] {label:30s} | states={r.get('num_states',0):5d}, mon={r.get('num_mon',0):4d} "
            f"| {r['status']:20s} ({r['elapsed']:5.2f}s) beats={r.get('beats_kushilevitz', False)}",
            flush=True,
        )
        out.append({k: v for k, v in r.items() if k != "monomial_coeffs"})
        if r["status"] == "FOUND_EXACT_VERIFIED":
            cpath = cert_dir / f"multiblock_{label}.json"
            cpath.write_text(json.dumps(r, indent=2), encoding="utf-8")
            if r.get("beats_kushilevitz"):
                print(f"!!! BREAKTHROUGH WITNESS CERTIFIED: {cpath} !!!", flush=True)

    (work_dir / "tier0_multiblock_search.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
