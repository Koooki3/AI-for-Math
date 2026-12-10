"""Inspect RoundingSat SAT solution for w=(2,1^11) cubic Delta and test exact F0/F1 lift!

1. Parses RoundingSat's `v ...` solution line from roundingsat.log.
2. Independently verifies ALL 2048 values of Delta(y) in {-1, 0, 1}, exact layer sums
   S1[k] - S0[k], degree <= 3, and exact Parseval energy <= 44.
3. Attempts to lift Delta to an actual degree-5 Boolean pair (F0, F1 = F0 + Delta):
   - Wherever Delta(y) = +1: F0(y) = 0, F1(y) = 1 (FIXED!)
   - Wherever Delta(y) = -1: F0(y) = 1, F1(y) = 0 (FIXED!)
   - Wherever Delta(y) =  0: F0(y) = F1(y) in {0, 1} (FREE!)
   - Plus deg(F0) <= 5 (which automatically forces deg(F1) <= 5 since deg(Delta) <= 3!),
   - Plus F0(0) = 0, F0(e_i) = 1, F0(e_i+e_j) = 1 (all 55 pairs), F0(1) = 1!
   - Checks BOTH LP relaxation AND exact MILP (HiGHS) AND checks exact layer-wise
     support constraints on Delta itself!
"""

from __future__ import annotations

import itertools
import json
import pathlib
import sys
import time
from math import comb

import numpy as np

N = 11
S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
S1 = [1, 11, 27,  15,  13, 141, 321, 317, 150, 28, 0, 0]
PAIRS = list(itertools.combinations(range(N), 2))
PAIR_IDX = {p: idx for idx, p in enumerate(PAIRS)}
TRIPLES = list(itertools.combinations(range(N), 3))
TRIPLE_IDX = {t: idx for idx, t in enumerate(TRIPLES)}
U_VALS = [-3, -2, -1, 1, 2]


def parse_roundingsat_solution(log_path: pathlib.Path) -> dict[int, int]:
    vals: dict[int, int] = {}
    for line in log_path.read_text(encoding="utf-8", errors="ignore").splitlines():
        if line.startswith("v "):
            for tok in line[2:].strip().split():
                if tok.startswith("-x"):
                    vals[int(tok[2:])] = 0
                elif tok.startswith("x"):
                    vals[int(tok[1:])] = 1
    return vals


def fwht_int(arr: np.ndarray) -> np.ndarray:
    a = arr.astype(np.int64).copy()
    h = 1
    n = len(a)
    while h < n:
        for i in range(0, n, h * 2):
            x = a[i : i + h].copy()
            y = a[i + h : i + 2 * h].copy()
            a[i : i + h] = x + y
            a[i + h : i + 2 * h] = x - y
        h *= 2
    return a


def mobius_transform_int(arr: np.ndarray) -> np.ndarray:
    """Exact Möbius transform on {0,1}^N."""
    a = arr.astype(np.int64).copy()
    for bit in range(N):
        step = 1 << bit
        for mask in range(1 << N):
            if mask & step:
                a[mask] -= a[mask ^ step]
    return a


def main():
    log_p = pathlib.Path("work/tier3-w2-1-11/roundingsat.log")
    sol = parse_roundingsat_solution(log_p)
    print(f"Parsed {len(sol)} variable assignments from {log_p}")
    if not sol:
        print("No v-line found! Re-running roundingsat with --print-sol=1 ...")
        sys.exit(1)

    n_a = len(PAIRS)
    n_b = len(PAIRS)
    n_d = len(PAIRS)
    n_u = len(TRIPLES)
    off_a = 1
    off_b = off_a + n_a
    off_d = off_b + n_b
    off_z = off_d + n_d

    a = [sol[off_a + i] for i in range(n_a)]
    b = [sol[off_b + i] for i in range(n_b)]
    u = []
    for t_idx in range(n_u):
        val = 0
        for vi, v in enumerate(U_VALS):
            if sol[off_z + t_idx * len(U_VALS) + vi]:
                val += v
        u.append(val)

    # Evaluate Delta on ALL 2048 inputs
    delta = np.zeros(1 << N, dtype=np.int64)
    for mask in range(1 << N):
        bits = [i for i in range(N) if (mask >> i) & 1]
        val = 1 - len(bits)
        for p in itertools.combinations(bits, 2):
            val += 1 - a[PAIR_IDX[p]]
        for t in itertools.combinations(bits, 3):
            val -= u[TRIPLE_IDX[t]]
        delta[mask] = val

    vals_set = sorted(set(int(v) for v in delta))
    mob = mobius_transform_int(delta)
    max_deg = max(bin(m).count("1") for m in range(1 << N) if mob[m] != 0)
    supp = int(np.sum(delta != 0))
    deg_a = [sum(a[PAIR_IDX[(min(i, j), max(i, j))]] for j in range(N) if j != i) for i in range(N)]
    deg_b = [sum(b[PAIR_IDX[(min(i, j), max(i, j))]] for j in range(N) if j != i) for i in range(N)]
    e_sym = sum(abs(a[i] - b[i]) for i in range(n_a))
    energy = sum((r - 6) ** 2 for r in deg_a) + e_sym + sum(v * v for v in u)

    sum_by_k = [0] * (N + 1)
    pos_by_k = [0] * (N + 1)
    neg_by_k = [0] * (N + 1)
    for mask in range(1 << N):
        k = bin(mask).count("1")
        sum_by_k[k] += int(delta[mask])
        if delta[mask] == 1:
            pos_by_k[k] += 1
        elif delta[mask] == -1:
            neg_by_k[k] += 1

    print(f"Delta values set: {vals_set} | max_deg: {max_deg}")
    print(f"supp(Delta) = {supp} (supp/32 = {supp / 32}) | energy = {energy}")
    print(f"deg_a = {deg_a}")
    print(f"deg_b = {deg_b}")
    print(f"|E_a Delta E_b| = {e_sym} | sum u^2 = {sum(v*v for v in u)} | nnz(u) = {sum(v != 0 for v in u)}")
    print(f"sum_by_k = {sum_by_k}")
    print(f"expected = {[S1[k] - S0[k] for k in range(N + 1)]}")
    print(f"pos_by_k = {pos_by_k}")
    print(f"neg_by_k = {neg_by_k}")

    # Check layer-wise compatibility with S0, S1!
    layer_ok = True
    for k in range(N + 1):
        c = comb(N, k)
        # Need pos_by_k[k] <= min(S1[k], c - S0[k]) and neg_by_k[k] <= min(S0[k], c - S1[k])
        p_lim = min(S1[k], c - S0[k])
        n_lim = min(S0[k], c - S1[k])
        if pos_by_k[k] > p_lim or neg_by_k[k] > n_lim:
            print(f"  LAYER {k} VIOLATION: pos={pos_by_k[k]} (max {p_lim}), neg={neg_by_k[k]} (max {n_lim})")
            layer_ok = False
    print(f"Layer-wise S0/S1 compatibility: {layer_ok}")

    # Now test if ANY degree <= 5 Boolean F0 exists with F1 = F0 + Delta also Boolean!
    # Wait: F0(y) in {0, 1}, fixed on supp(Delta):
    #   Delta(y) = +1 => F0(y) = 0
    #   Delta(y) = -1 => F0(y) = 1
    #   Delta(y) =  0 => F0(y) in {0, 1}
    # Plus F0(0)=0, F0(e_i)=1, F0(e_i+e_j)=1 (since S0[2]=55!), F0(1)=1, F0(1-e_i)=0, F0(1-e_i-e_j)=0 (since S0[9]=0, S0[10]=0!).
    # Wait: deg(F0) <= 5 iff all Walsh-Fourier coefficients hat(F0)(S) = 0 for |S| >= 6!
    # THAT IS A PURE LINEAR SYSTEM ON F0(y) in [0, 1] (LP) AND {0, 1} (MILP)!!
    from scipy.optimize import Bounds, LinearConstraint, milp

    fixed = {}
    for mask in range(1 << N):
        k = bin(mask).count("1")
        if delta[mask] == 1:
            fixed[mask] = 0
        elif delta[mask] == -1:
            fixed[mask] = 1
        elif k == 0 or k == 9 or k == 10:
            fixed[mask] = 0
        elif k == 1 or k == 2 or k == 11:
            fixed[mask] = 1

    # Check consistency of fixed values!
    conflict = False
    for mask in range(1 << N):
        k = bin(mask).count("1")
        if delta[mask] == 1 and k in (1, 2, 11):
            print(f"  CONFLICT at mask={mask} (k={k}): delta=+1 vs F0=1")
            conflict = True
        if delta[mask] == -1 and k in (0, 9, 10):
            print(f"  CONFLICT at mask={mask} (k={k}): delta=-1 vs F0=0")
            conflict = True
    print(f"Fixed variables for F0: {len(fixed)} / {1 << N}, free: {(1 << N) - len(fixed)}, conflicts: {conflict}")

    free_masks = [m for m in range(1 << N) if m not in fixed]
    n_free = len(free_masks)
    high_S = [S for S in range(1 << N) if bin(S).count("1") >= 6]
    print(f"Building exact degree<=5 Fourier system: {len(high_S)} eqs (+12 layer sums) x {n_free} free vars ...")

    # Build Walsh matrix for |S| >= 6: sum_x F0(x) * (-1)^{popcount(x & S)} = 0
    # Vectorized via popcount parity!
    all_masks = np.arange(1 << N, dtype=np.int32)
    f0_fixed_vec = np.zeros(1 << N, dtype=np.float64)
    for m, val in fixed.items():
        f0_fixed_vec[m] = float(val)

    A_eq = np.zeros((len(high_S) + N + 1, n_free), dtype=np.float64)
    b_eq = np.zeros(len(high_S) + N + 1, dtype=np.float64)
    free_arr = np.array(free_masks, dtype=np.int32)

    # Precompute parity table
    parity = np.array([1.0 if (bin(i).count("1") % 2 == 0) else -1.0 for i in range(1 << N)], dtype=np.float64)
    for r, S in enumerate(high_S):
        signs_all = parity[all_masks & S]
        b_eq[r] = -float(np.dot(signs_all, f0_fixed_vec))
        A_eq[r, :] = parity[free_arr & S]

    # Exact layer sum constraints sum_{|x|=k} F0(x) = S0[k]
    for k in range(N + 1):
        r = len(high_S) + k
        fixed_sum = sum(v for m, v in fixed.items() if bin(m).count("1") == k)
        b_eq[r] = float(S0[k] - fixed_sum)
        for c, m in enumerate(free_masks):
            if bin(m).count("1") == k:
                A_eq[r, c] = 1.0

    t_lp = time.perf_counter()
    res_lp = milp(
        c=np.zeros(n_free),
        integrality=np.zeros(n_free, dtype=int),
        bounds=Bounds(np.zeros(n_free), np.ones(n_free)),
        constraints=LinearConstraint(A_eq, b_eq, b_eq),
        options={"time_limit": 30.0},
    )
    print(f"F0 LP lift status={res_lp.status} ({res_lp.message}) in {time.perf_counter()-t_lp:.2f}s")
    if res_lp.status == 0:
        t_m = time.perf_counter()
        res_m = milp(
            c=np.zeros(n_free),
            integrality=np.ones(n_free, dtype=int),
            bounds=Bounds(np.zeros(n_free), np.ones(n_free)),
            constraints=LinearConstraint(A_eq, b_eq, b_eq),
            options={"time_limit": 60.0},
        )
        print(f"F0 MILP lift status={res_m.status} ({res_m.message}) in {time.perf_counter()-t_m:.2f}s")
        if res_m.x is not None:
            print("!!! FOUND EXACT BOOLEAN LIFT F0 AND F1 !!!")
            f0 = np.zeros(1 << N, dtype=np.int64)
            for m, v in fixed.items():
                f0[m] = v
            for c, m in enumerate(free_masks):
                f0[m] = int(round(res_m.x[c]))
            f1 = f0 + delta
            print("F0 values:", set(int(v) for v in f0), "F1 values:", set(int(v) for v in f1))
            mob0 = mobius_transform_int(f0)
            mob1 = mobius_transform_int(f1)
            deg0 = max(bin(m).count("1") for m in range(1 << N) if mob0[m] != 0)
            deg1 = max(bin(m).count("1") for m in range(1 << N) if mob1[m] != 0)
            print(f"deg(F0)={deg0}, deg(F1)={deg1}")
            pathlib.Path("work/tier3-w2-1-11/found_f0_f1.json").write_text(
                json.dumps({"f0": f0.tolist(), "f1": f1.tolist(), "delta": delta.tolist()}),
                encoding="utf-8",
            )


if __name__ == "__main__":
    main()
