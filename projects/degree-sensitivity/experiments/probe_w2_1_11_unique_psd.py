"""Test the UNIQUE surviving `(S0, S1)` profile for `w = (2, 1^11), D = 5`:
  S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
  S1 = [1, 11, 27,  15,  13, 141, 321, 317, 150, 28, 0, 0]

1. Run 11-variable Terwilliger PSD on F_0 (and on F_1 via 1 - F_1? Note F_1(0)=1, F_1(e_j)=1 ->
   let h_1(y) = 1 - F_1(y): then h_1(0)=0, h_1(e_j)=0, NOT normalized, so test F_1 directly with
   generalized B_tilde^(k) PSD on fixed S1!).
2. Run 11-variable coupled (F_0, F_1) LP WITH Terwilliger PSD cuts on BOTH B_tilde^(k)(F_0) >= 0
   AND B_tilde^(k)(F_1) >= 0!
3. If PSD kills it -> IMMEDIATELY certify in exact `fractions.Fraction` -> COMPLETE M2 NO-GO THEOREM
   eliminating ALL non-trivial weighted compositions for (14, 5)!!
4. If PSD survives -> test exact MILP with the exact forced layer sums S0, S1 (which pins all of
   layers 0,1,2,9,10,11 of F_0 and 0,1,10,11 of F_1!) to EITHER find a (14,5) BREAKTHROUGH or
   prove UNSAT!
"""
from __future__ import annotations

import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import (  # noqa: E402
    build_binomial_terwilliger,
    build_terwilliger_btilde_matrix,
)

S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]
S1 = [1, 11, 27, 15, 13, 141, 321, 317, 150, 28, 0, 0]


def test_11var_psd_fixed_S(S: list[int], name: str, max_rounds: int = 60) -> dict:
    """General 11-var Terwilliger PSD (for ANY fixed layer sums S[0..11], even non-normalized!)."""
    n = 11
    d = 5
    p = [S[k] / math.comb(n, k) for k in range(n + 1)]
    c_idx: dict[tuple[int, int, int], int] = {}
    nxt = 0
    for j in range(n + 1):
        for r in range(d + 1):
            for s in range(d + 1 - r):
                c_idx[(j, r, s)] = nxt
                nxt += 1
    nvars = nxt

    def eval_h(j: int, a: int, b: int) -> dict[int, float]:
        out: dict[int, float] = {}
        for r in range(min(d, j, a) + 1):
            ca = math.comb(a, r)
            if not ca:
                continue
            for s in range(min(d - r, n - j, b) + 1):
                cb = math.comb(b, s)
                if cb:
                    out[c_idx[(j, r, s)]] = float(ca * cb)
        return out

    def eval_m(i: int, j: int, t: int) -> dict[int, float]:
        i0, j0 = (i, j) if i <= j else (j, i)
        return eval_h(j0, t, i0 - t)

    eq_r, eq_c, eq_v, b_eq = [], [], [], []
    ub_r, ub_c, ub_v, b_ub = [], [], [], []
    neq = nub = 0

    def add_eq(rd: dict[int, float], rhs: float):
        nonlocal neq
        mx = max((abs(v) for v in rd.values()), default=1.0)
        if mx == 0:
            return
        for c, v in rd.items():
            eq_r.append(neq)
            eq_c.append(c)
            eq_v.append(v / mx)
        b_eq.append(rhs / mx)
        neq += 1

    def add_ub(rd: dict[int, float], rhs: float):
        nonlocal nub
        mx = max((abs(v) for v in rd.values()), default=1.0)
        if mx == 0:
            return
        for c, v in rd.items():
            ub_r.append(nub)
            ub_c.append(c)
            ub_v.append(v / mx)
        b_ub.append(rhs / mx)
        nub += 1

    # Symmetry
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            for t in range(max(0, i + j - n), min(i, j) + 1):
                h1 = eval_h(j, t, i - t)
                h2 = eval_h(i, t, j - t)
                rd = dict(h1)
                for c, v in h2.items():
                    rd[c] = rd.get(c, 0.0) - v
                add_eq(rd, 0.0)
    # Diag
    for i in range(n + 1):
        add_eq(eval_m(i, i, i), p[i])
    # Hypergeometric layer product
    for i in range(n + 1):
        for j in range(i, n + 1):
            rd: dict[int, float] = {}
            for t in range(max(0, i + j - n), min(i, j) + 1):
                w = float(math.comb(i, t) * math.comb(n - i, j - t))
                for c, v in eval_m(i, j, t).items():
                    rd[c] = rd.get(c, 0.0) + w * v
            add_eq(rd, float(math.comb(n, j)) * p[i] * p[j])
    # Box/Frechet
    for i in range(n + 1):
        for j in range(i, n + 1):
            lo = max(0.0, p[i] + p[j] - 1.0)
            hi = min(p[i], p[j])
            for t in range(max(0, i + j - n), min(i, j) + 1):
                em = eval_m(i, j, t)
                add_ub(em, hi)
                add_ub({c: -v for c, v in em.items()}, -lo)

    A_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(neq, nvars))
    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(nub, nvars))
    b_eq_arr = np.array(b_eq, dtype=np.float64)
    b_ub_arr = np.array(b_ub, dtype=np.float64)

    def build_btilde(x: np.ndarray, k: int) -> np.ndarray:
        m_dim = n - 2 * k
        sz = m_dim + 1
        M = np.zeros((sz, sz), dtype=np.float64)
        for r in range(sz):
            for c_i in range(r, sz):
                val = 0.0
                for b in range(max(0, r + c_i - m_dim), min(r, c_i) + 1):
                    pc = math.comb(m_dim, b) * math.comb(m_dim - b, r - b) * math.comb(m_dim - r, c_i - b)
                    for a in range(k + 1):
                        sgn = 1.0 if ((k - a) & 1) == 0 else -1.0
                        em = eval_m(k + r, k + c_i, a + b)
                        mv = sum(v * x[col] for col, v in em.items())
                        val += pc * sgn * math.comb(k, a) * mv
                M[r, c_i] = M[c_i, r] = val
        return M

    cuts = 0
    for rnd in range(max_rounds):
        res = linprog(c=np.zeros(nvars), A_ub=A_ub, b_ub=b_ub_arr, A_eq=A_eq, b_eq=b_eq_arr, bounds=(None, None), method="highs")
        if not res.success:
            print(f"  [{name}] PSD INFEASIBLE at round {rnd} (status={res.status}, cuts={cuts})!!", flush=True)
            return {"name": name, "feasible": False, "status": int(res.status), "cuts": cuts}
        x = res.x
        worst_eig = 0.0
        worst = None
        for k in range(0, 6):
            M = build_btilde(x, k)
            evals, evecs = np.linalg.eigh(M)
            if evals[0] < worst_eig:
                worst_eig = float(evals[0])
                worst = (k, evecs[:, 0])
        if worst_eig >= -1e-7 or worst is None:
            print(f"  [{name}] PSD FEASIBLE (converged, min_eig={worst_eig:.2e}, cuts={cuts})", flush=True)
            return {"name": name, "feasible": True, "min_eig": worst_eig, "cuts": cuts}
        k, v = worst
        v = v / np.max(np.abs(v))
        m_dim = n - 2 * k
        sz = m_dim + 1
        row: dict[int, float] = {}
        for r in range(sz):
            for c_i in range(sz):
                vrc = float(v[r] * v[c_i])
                if abs(vrc) < 1e-14:
                    continue
                for b in range(max(0, r + c_i - m_dim), min(r, c_i) + 1):
                    pc = math.comb(m_dim, b) * math.comb(m_dim - b, r - b) * math.comb(m_dim - r, c_i - b)
                    for a in range(k + 1):
                        sgn = 1.0 if ((k - a) & 1) == 0 else -1.0
                        mult = -vrc * pc * sgn * math.comb(k, a)
                        for col, val in eval_m(k + r, k + c_i, a + b).items():
                            row[col] = row.get(col, 0.0) + mult * val
        mx = max((abs(val) for val in row.values()), default=1.0)
        cols = list(row.keys())
        vals = [row[c] / mx for c in cols]
        A_ub = vstack([A_ub, csc_matrix((vals, ([0] * len(cols), cols)), shape=(1, nvars))], format="csc")
        b_ub_arr = np.concatenate([b_ub_arr, np.array([0.0])])
        cuts += 1
    print(f"  [{name}] PSD still feasible after {max_rounds} cuts (min_eig={worst_eig:.3e})", flush=True)
    return {"name": name, "feasible": True, "min_eig": worst_eig, "cuts": cuts}


def main() -> int:
    t0 = time.perf_counter()
    print("=== Testing UNIQUE surviving w=(2,1^11) D=5 profile under 11-var Terwilliger PSD ===", flush=True)
    r0 = test_11var_psd_fixed_S(S0, "F0 (norm 11,5)", max_rounds=60)
    r1 = test_11var_psd_fixed_S(S1, "F1 (11,5)", max_rounds=60)
    # Also test H = F(NAE_3, y) on n=14 with S_H = [0,14,91,234,312,364,819,1716,2184,1638,689,130,0,0,1]!
    print(f"Elapsed: {time.perf_counter() - t0:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
