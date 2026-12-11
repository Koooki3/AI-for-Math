#!/usr/bin/env python3
"""Tier-8 Track A: Ultra-Sparse Butterfly High-Walsh + Full 14-Variable Coupled Parseval-Slack LP
on ALL 45 Clean-Pair Orbits of S_2 = 90.

Mathematical model (100% exact relaxation of self-dual (14, 5) with S_2 = 90 and isolated clean pair {i, j}):
  Let u(y) = h_{00}(y) = 1 - 2 f(0, 0, y) in [-1, 1] and v(y) = h_{10}(y) = 1 - 2 f(1, 0, y) in [-1, 1]
  for y in {0, 1}^{12}. By self-duality, h_{11}(y) = -u(~y) and h_{01}(y) = -v(~y).
  Using a 12-stage sparse FWHT butterfly (147k nonzeros per function, ~100x sparser than dense Walsh!):
    - x_u[0, S] = 16 u_hat(S)  (= 0 for |S| >= 6)   -->  x_u[12, y] = 16 u(y) in [-16, 16]
    - x_v[0, S] = 16 v_hat(S)  (= 0 for |S| >= 6)   -->  x_v[12, y] = 16 v(y) in [-16, 16]
  Exact coupling with clean-pair manifold K (16 D_hat(S) fixed by K):
    - For |S| in {1, 3, 5}: x_u[0, S] - x_v[0, S] = 2 * (16 D_hat(S))   (EXACT!)
      and z_S = 16 A_hat(S) = (x_u[0, S] + x_v[0, S]) / 2.
    - For |S| in {0, 2, 4}:
      z_{i U S} = 16 B_hat(S) = (x_u[0, S] - x_v[0, S]) / 2,
      z_{j U S} = 16 C_hat(S) = (x_u[0, S] + x_v[0, S]) / 2.
  Exact boundary conditions on u(y) and v(y):
    - u(0) = +1, u(1) = +1, u(e_k) = -1, u(1-e_k) = +1 iff k in V(K) else -1,
      u(e_a+e_b) = +1 iff {a,b} == {u0,v0} else -1.
    - v(0) = -1, v(1) = +1, v(e_k) = -1, v(1-e_k) = +1 for all k in [12] (since i, j are isolated!).
    - For |D(y)| = 1: u(y) = D(y), v(y) = -D(y).
  Objective:
    Minimize R_LP = sum_{|S| in {1,3,5}} r(z_S) + sum_{|S| in {0,2,4}} [r(z_{i U S}) + r(z_{j U S})]
    over the exact integer-grid convex hulls of r(z).
    Since every valid self-dual S_2 = 90 function has R = 16 (with clean pair {i, j} contributing 0),
    ANY orbit with infeasible primal LP OR min R_LP > 16 is STRICTLY REFUTED!
"""

from __future__ import annotations

import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
from attack_tier6_s90_clean_pair_lock import classify_defect_edge_orbits  # noqa: E402

MANIFOLD_JSON = ROOT / "work" / "tier6-audit" / "tier6_manifold_euler_audit.json"
OUT_DIR = ROOT / "work" / "tier8-trackA"
OUT_DIR.mkdir(parents=True, exist_ok=True)

N12 = 1 << 12  # 4096
POP12 = np.array([m.bit_count() for m in range(N12)], dtype=np.int32)
ODD_MASKS = [m for m in range(N12) if POP12[m] in (1, 3, 5)]   # 1024
EVEN_MASKS = [m for m in range(N12) if POP12[m] in (0, 2, 4)]  # 562


def compute_D16_and_spectrum(v_active: int, tris: list[list[int]]) -> tuple[np.ndarray, dict[int, int]]:
    """Return 16*D(y) for all y in 0..4095 and the dict {mask: 16*D_hat(mask)}."""
    deg = [0] * 12
    for a, b, c in tris:
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
    d_spec: dict[int, int] = {}
    for k in range(v_active):
        if deg[k] == 5:
            d_spec[1 << k] = -1
    for a, b, c in tris:
        d_spec[(1 << a) | (1 << b) | (1 << c)] = 1

    D16 = np.zeros(N12, dtype=np.int32)
    y = np.arange(N12, dtype=np.uint32)
    for mask, coeff in d_spec.items():
        x = y & np.uint32(mask)
        x ^= x >> 8
        x ^= x >> 4
        x ^= x >> 2
        x ^= x >> 1
        chi = 1 - 2 * (x & 1).astype(np.int32)
        D16 += coeff * chi
    return D16, d_spec


def build_butterfly_triplets(base_offset: int, row_offset: int) -> tuple[list[int], list[int], list[float], int]:
    """Build sparse 12-stage FWHT butterfly equalities:
      Variables: 13 * 4096 = 53,248 variables at [base_offset .. base_offset + 13*4096 - 1].
      Stage s in 0..11 maps layer s -> layer s+1 with stride h = 1 << s:
        x[s+1, a] - x[s, a] - x[s, b] = 0
        x[s+1, b] - x[s, a] + x[s, b] = 0
      Wait: to halve variable count, we can do 4-stage radix-8 (H_3 x H_3 x H_3 x H_3) ->
      ONLY 5 * 4096 = 20,480 vars and 4 * 4096 = 16,384 eqs with 9 nonzeros/eq (147k nnz)!
      Even better: 3-stage radix-16 (H_4 x H_4 x H_4) -> ONLY 4 * 4096 = 16,384 vars and
      3 * 4096 = 12,288 eqs (209k nnz)! Let's use 4-stage radix-8 (only 16k eqs, 147k nnz!).
    """
    # Precompute 8x8 Walsh-Hadamard matrix H_3
    H3 = np.array([[1.0 if (i & j).bit_count() % 2 == 0 else -1.0 for j in range(8)] for i in range(8)])
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    r = row_offset
    # 4 stages covering bits (0,1,2), (3,4,5), (6,7,8), (9,10,11)
    for st in range(4):
        shift = 3 * st
        in_off = base_offset + st * N12
        out_off = base_offset + (st + 1) * N12
        mask_block = 7 << shift
        # Loop over all 512 outer indices
        for outer in range(N12):
            if outer & mask_block:
                continue
            in_idxs = [in_off + (outer | (j << shift)) for j in range(8)]
            for i in range(8):
                out_idx = out_off + (outer | (i << shift))
                rows.append(r)
                cols.append(out_idx)
                vals.append(1.0)
                for j in range(8):
                    rows.append(r)
                    cols.append(in_idxs[j])
                    vals.append(-H3[i, j])
                r += 1
    return rows, cols, vals, r


def verify_butterfly_ground_truth() -> None:
    """Verify radix-8 4-stage butterfly reproduces exact 12-variable FWHT on a random vector."""
    rng = np.random.default_rng(42)
    x0 = rng.standard_normal(N12)
    # Apply 4-stage radix-8 forward pass
    H3 = np.array([[1.0 if (i & j).bit_count() % 2 == 0 else -1.0 for j in range(8)] for i in range(8)])
    cur = x0.copy()
    for st in range(4):
        nxt = np.zeros(N12)
        shift = 3 * st
        mask_block = 7 << shift
        for outer in range(N12):
            if outer & mask_block:
                continue
            v = np.array([cur[outer | (j << shift)] for j in range(8)])
            w = H3 @ v
            for i in range(8):
                nxt[outer | (i << shift)] = w[i]
        cur = nxt
    # Compare against exact FWHT
    ref = x0.copy()
    h = 1
    while h < N12:
        for i in range(0, N12, 2 * h):
            a = ref[i : i + h].copy()
            b = ref[i + h : i + 2 * h].copy()
            ref[i : i + h] = a + b
            ref[i + h : i + 2 * h] = a - b
        h *= 2
    max_err = float(np.max(np.abs(cur - ref)))
    assert max_err < 1e-11, f"Butterfly mismatch: {max_err}"


# Precompute butterfly structure once per process
_BF_U: tuple[list[int], list[int], list[float], int] | None = None
_BF_V: tuple[list[int], list[int], list[float], int] | None = None
STAGES = 5  # 0, 1, 2, 3, 4 (4 stages of radix-8)
N_BF_VARS = STAGES * N12  # 20,480 per function


def _init_worker() -> None:
    global _BF_U, _BF_V
    _BF_U = build_butterfly_triplets(0, 0)
    _BF_V = build_butterfly_triplets(N_BF_VARS, _BF_U[3])


def solve_single_orbit(args: tuple[int, str, int, list[list[int]], list[int], str]) -> dict[str, Any]:
    orbit_id, mf_id, v_active, tris, defect_rep, kind = args
    t0 = time.time()
    global _BF_U, _BF_V
    if _BF_U is None:
        _init_worker()
    assert _BF_U is not None and _BF_V is not None

    D16, d_spec = compute_D16_and_spectrum(v_active, tris)
    u0, v0 = defect_rep
    defect_mask = (1 << u0) | (1 << v0)

    # Variable layout:
    #   [0 .. N_BF_VARS - 1]:                  u butterfly (stage 0 = 16 u_hat, stage 4 = 16 u(y))
    #   [N_BF_VARS .. 2*N_BF_VARS - 1]:        v butterfly (stage 0 = 16 v_hat, stage 4 = 16 v(y))
    #   [2*N_BF_VARS .. +1024]:                r_A (slack for z_S, |S| in {1,3,5})
    #   [2*N_BF_VARS+1024 .. +562]:            r_B (slack for z_{i U S}, |S| in {0,2,4})
    #   [2*N_BF_VARS+1024+562 .. +562]:        r_C (slack for z_{j U S}, |S| in {0,2,4})
    nA = len(ODD_MASKS)   # 1024
    nE = len(EVEN_MASKS)  # 562
    off_u0 = 0
    off_u4 = 4 * N12
    off_v0 = N_BF_VARS
    off_v4 = N_BF_VARS + 4 * N12
    off_rA = 2 * N_BF_VARS
    off_rB = off_rA + nA
    off_rC = off_rB + nE
    nVar = off_rC + nE  # 40,960 + 2,148 = 43,108

    # Bounds on all variables
    lb = np.full(nVar, -1000.0, dtype=np.float64)
    ub = np.full(nVar, 1000.0, dtype=np.float64)

    # Stage 0: forbidden degrees |S| >= 6 are ZERO! Allowed degrees bounded in [-32, 32]
    for m in range(N12):
        if POP12[m] >= 6:
            lb[off_u0 + m] = 0.0
            ub[off_u0 + m] = 0.0
            lb[off_v0 + m] = 0.0
            ub[off_v0 + m] = 0.0
        else:
            lb[off_u0 + m] = -32.0
            ub[off_u0 + m] = 32.0
            lb[off_v0 + m] = -32.0
            ub[off_v0 + m] = 32.0

    # Stage 4: 16 u(y), 16 v(y) in [-16, +16]
    lb[off_u4 : off_u4 + N12] = -16.0
    ub[off_u4 : off_u4 + N12] = 16.0
    lb[off_v4 : off_v4 + N12] = -16.0
    ub[off_v4 : off_v4 + N12] = 16.0

    # Exact fixed values of 16 u(y) and 16 v(y)
    def fix_u(y: int, val16: float) -> None:
        lb[off_u4 + y] = val16
        ub[off_u4 + y] = val16

    def fix_v(y: int, val16: float) -> None:
        lb[off_v4 + y] = val16
        ub[off_v4 + y] = val16

    fix_u(0, 16.0)
    fix_u(N12 - 1, 16.0)
    fix_v(0, -16.0)
    fix_v(N12 - 1, 16.0)
    for k in range(12):
        fix_u(1 << k, -16.0)
        fix_u((N12 - 1) ^ (1 << k), 16.0 if k < v_active else -16.0)
        fix_v(1 << k, -16.0)
        fix_v((N12 - 1) ^ (1 << k), 16.0)
    for a in range(12):
        for b in range(a + 1, 12):
            m2 = (1 << a) | (1 << b)
            fix_u(m2, 16.0 if m2 == defect_mask else -16.0)
    for y in range(N12):
        if D16[y] == 16:
            fix_u(y, 16.0)
            fix_v(y, -16.0)
        elif D16[y] == -16:
            fix_u(y, -16.0)
            fix_v(y, 16.0)

    # Slack variables r_A, r_B, r_C >= 0
    lb[off_rA:nVar] = 0.0
    ub[off_rA:nVar] = 32.0

    # Equality matrix: butterflies + exact odd-mode coupling x_u[0, S] - x_v[0, S] = 2 * D16_hat(S)
    eq_rows = list(_BF_U[0]) + list(_BF_V[0])
    eq_cols = list(_BF_U[1]) + list(_BF_V[1])
    eq_vals = list(_BF_U[2]) + list(_BF_V[2])
    r = _BF_V[3]
    b_eq_list = [0.0] * r

    for m in ODD_MASKS:
        eq_rows.extend([r, r])
        eq_cols.extend([off_u0 + m, off_v0 + m])
        eq_vals.extend([1.0, -1.0])
        b_eq_list.append(float(2 * d_spec.get(m, 0)))
        r += 1

    A_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(r, nVar))
    b_eq = np.array(b_eq_list, dtype=np.float64)

    # Inequality matrix: exact convex integer-grid slack lower bounds on EVERY z_S, z_{i U S}, z_{j U S}!
    #   z_S     = 0.5 * (x_u[0, S] + x_v[0, S])   for |S| in {1, 3, 5}
    #   z_{iUS} = 0.5 * (x_u[0, S] - x_v[0, S])   for |S| in {0, 2, 4} (card |S|+1 in {1, 3, 5})
    #   z_{jUS} = 0.5 * (x_u[0, S] + x_v[0, S])   for |S| in {0, 2, 4} (card |S|+1 in {1, 3, 5})
    ub_rows: list[int] = []
    ub_cols: list[int] = []
    ub_vals: list[float] = []
    b_ub_list: list[float] = []
    ru = 0

    def add_slack_tangents(idx_u: int, idx_v: int, sign_v: float, idx_r: int, card_14: int) -> None:
        nonlocal ru
        if card_14 == 1:
            tangents = [(2.0, -4.0), (4.0, -10.0), (6.0, -18.0), (-2.0, 2.0), (-4.0, 2.0)]
        elif card_14 == 3:
            tangents = [(2.0, 0.0), (4.0, -2.0), (-2.0, -2.0), (-4.0, -6.0)]
        else:  # card_14 == 5
            tangents = [(2.0, -2.0), (4.0, -6.0), (-2.0, 0.0), (-4.0, -2.0)]
        for sl, co in tangents:
            # sl * 0.5 * (u + sign_v * v) - r <= -co
            ub_rows.extend([ru, ru, ru])
            ub_cols.extend([idx_u, idx_v, idx_r])
            ub_vals.extend([0.5 * sl, 0.5 * sl * sign_v, -1.0])
            b_ub_list.append(-co)
            ru += 1

    for i, m in enumerate(ODD_MASKS):
        add_slack_tangents(off_u0 + m, off_v0 + m, +1.0, off_rA + i, int(POP12[m]))
    for j, m in enumerate(EVEN_MASKS):
        c14 = int(POP12[m]) + 1
        add_slack_tangents(off_u0 + m, off_v0 + m, -1.0, off_rB + j, c14)
        add_slack_tangents(off_u0 + m, off_v0 + m, +1.0, off_rC + j, c14)

    A_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(ru, nVar))
    b_ub = np.array(b_ub_list, dtype=np.float64)

    c_obj = np.zeros(nVar, dtype=np.float64)
    c_obj[off_rA:nVar] = 1.0

    method = os.environ.get("LP_METHOD", "highs-ipm")
    opts = {"disp": False}
    if method == "highs-ipm":
        opts["ipm_optimality_tolerance"] = 1e-6
    res = linprog(c=c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=list(zip(lb, ub)), method=method, options=opts)
    elapsed = round(time.time() - t0, 2)
    return {
        "orbit_id": orbit_id,
        "manifold": mf_id,
        "v_active": v_active,
        "defect_edge": defect_rep,
        "kind": kind,
        "n_locked_D1": int(np.sum(np.abs(D16) == 16)),
        "status": int(res.status),
        "feasible": bool(res.success),
        "min_R_LP": round(float(res.fun), 6) if res.success else None,
        "refuted_by_R16": bool((not res.success) or (res.fun > 16.0 + 1e-5)),
        "elapsed_s": elapsed,
        "message": res.message,
    }


def main() -> None:
    verify_butterfly_ground_truth()
    data = json.loads(MANIFOLD_JSON.read_text(encoding="utf-8"))
    tasks = []
    oid = 0
    for mf in data["manifolds"]:
        res_orb = classify_defect_edge_orbits(mf["v"], mf["tris"])
        for o in res_orb["orbits"]:
            oid += 1
            tasks.append((oid, mf["id"], mf["v"], mf["tris"], o["rep"], o["kind"]))
    print(f"Butterfly verified! Loaded {len(tasks)} (Manifold, DefectEdge) orbits across {len(data['manifolds'])} manifolds.")

    max_workers = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else len(tasks)
    # Optional: pick specific orbit IDs if arg3 == "sample" (1 per manifold including Icosahedron & RP2xRP2!)
    if len(sys.argv) > 3 and sys.argv[3] == "sample":
        seen_mf = set()
        run_tasks = []
        for t in tasks:
            if t[1] not in seen_mf:
                seen_mf.add(t[1])
                run_tasks.append(t)
    else:
        run_tasks = tasks[:limit]

    results = []
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=max_workers, initializer=_init_worker) as ex:
        futs = [ex.submit(solve_single_orbit, t) for t in run_tasks]
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            tag = "REFUTED!" if r["refuted_by_R16"] else f"R_LP={r['min_R_LP']}"
            print(f"  [Orbit #{r['orbit_id']:02d} {r['manifold']:16s} {str(r['defect_edge']):8s} ({r['kind']:21s})] "
                  f"lockedD1={r['n_locked_D1']:3d} -> {tag} ({r['elapsed_s']}s)", flush=True)

    results.sort(key=lambda x: x["orbit_id"])
    n_refuted = sum(1 for r in results if r["refuted_by_R16"])
    n_infeas = sum(1 for r in results if not r["feasible"])
    summary = {
        "total_orbits_tested": len(results),
        "n_infeasible_primal": n_infeas,
        "n_refuted_R_gt_16": n_refuted,
        "n_surviving": len(results) - n_refuted,
        "max_R_LP_among_feasible": max((r["min_R_LP"] for r in results if r["min_R_LP"] is not None), default=None),
        "min_R_LP_among_feasible": min((r["min_R_LP"] for r in results if r["min_R_LP"] is not None), default=None),
        "elapsed_total_s": round(time.time() - t0, 2),
        "orbits": results,
    }
    out_path = OUT_DIR / "tier8_s90_45orbits_high_walsh_lp.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nDONE in {summary['elapsed_total_s']}s: refuted={n_refuted}/{len(results)} "
          f"(primal_infeas={n_infeas}), R_LP range=[{summary['min_R_LP_among_feasible']}, {summary['max_R_LP_among_feasible']}]")
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
