"""Export exact small-integer Lean 4 `BinTree BinoStep` & `BinTree PsdBinoStep` certificates
for:
  1. Unconditional `S_2 >= 85` on (14, 5) (`s2Ge85Cert`: `p(2) > 84/91`).
  2. Forced Antipode Theorem on (14, 5) (`f(1^14) = 1`):
     - `faStep1aCert`: `p(14)=0 => p(2) > 90/91 => S_2 = 91`.
     - `faStep1bCert`: `p(14)=0 => p(13) < 1/14 => S_13 = 0`.
     - `faStep2aCert`: `p(2)=1, p(13)=0, p(14)=0 => p(3) > 223/364 => S_3 >= 224`.
     - `faStep2bCert`: `p(2)=1, p(13)=0, p(14)=0 => p(3) < 225/364 => S_3 <= 224`.
     - `faStep3Cert`:  fixed `S_k` + 5 exact integer PSD vectors => `m(3,4,3) - m(3,3,2) > -6161/48048`.

Every certificate is independently checked in Python using an exact mirror of
`IntTrieVerifier.checkBinoBoundU` / `checkBinoCForJ` and
`TerwilligerPSD.checkPsdBinoBoundHeader` / `checkPsdBinoSlice` BEFORE writing the `.lean` file!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

OUT_LEAN = Path(__file__).resolve().parents[1] / "lean-m4" / "DegreeSensitivity" / "ForcedAntipodeCertData.lean"
OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-lean-m4" / "cert_export_verification.json"

# Exact unique layer sums for (14, 5) when p(14) = 0 (S_2=91, S_3=224, S_4=231, S_13=0, S_14=0)
FA_S_PROFILE = [0, 14, 91, 224, 231, 84, 294, 1176, 1974, 1806, 959, 280, 35, 0, 0]


def valid_triple(n: int, i: int, j: int, t: int) -> bool:
    return 0 <= i <= n and 0 <= j <= n and 0 <= t <= i and t <= j and i + j <= n + t


def build_bino_step_lp(
    n: int,
    d: int,
    j_slices: list[int],
    extra_fix: list[tuple[int, int]],
    obj_k: int,
    obj_sign: int,
):
    """Build LP in EXACT correspondence with `IntTrieVerifier.BinoStep`!

    Variables:
      u[r] for r in 0..d  (d+1 vars)
      c[j, r, s] for j in j_slices, r+s <= d  (each j has (d+1)(d+2)/2 vars)
    """
    u_idx = {r: r for r in range(d + 1)}
    c_idx: dict[tuple[int, int, int], int] = {}
    nxt = d + 1
    for j in j_slices:
        for r in range(d + 1):
            for s in range(d + 1 - r):
                c_idx[(j, r, s)] = nxt
                nxt += 1
    nvars = nxt

    def eval_p(k: int) -> dict[int, int]:
        out: dict[int, int] = {}
        for r in range(min(d, k) + 1):
            v = math.comb(k, r)
            if v:
                out[u_idx[r]] = v
        return out

    def eval_h(j: int, a: int, b: int) -> dict[int, int]:
        out: dict[int, int] = {}
        for r in range(min(d, j, a) + 1):
            ca = math.comb(a, r)
            if not ca:
                continue
            for s in range(min(d - r, n - j, b) + 1):
                cb = math.comb(b, s)
                if cb:
                    out[c_idx[(j, r, s)]] = ca * cb
        return out

    def add_comb(a: dict[int, int], b: dict[int, int], sa: int = 1, sb: int = 1) -> dict[int, int]:
        out: dict[int, int] = {}
        for k, v in a.items():
            out[k] = out.get(k, 0) + sa * v
        for k, v in b.items():
            out[k] = out.get(k, 0) + sb * v
        return {k: v for k, v in out.items() if v != 0}

    # Each equality: (tag, row_dict, rhs_int) encoding row^T x = rhs (dual mu free: mu * rhs <= mu * row^T x)
    eqs: list[tuple[tuple, dict[int, int], int]] = []
    # Each inequality: (tag, row_dict, rhs_int) encoding row^T x >= rhs (dual lam >= 0: lam * rhs <= lam * row^T x)
    # Note: for scipy A_ub x <= b_ub, we store (-row, -rhs)!
    ges: list[tuple[tuple, dict[int, int], int]] = []

    eqs.append((("eqP0",), eval_p(0), 0))
    eqs.append((("eqP1",), eval_p(1), 1))
    for k_fix, v_fix in extra_fix:
        eqs.append((("eqPFix", k_fix, v_fix), eval_p(k_fix), v_fix))

    for k in range(n + 1):
        ges.append((("ubPLo", k), eval_p(k), 0))
        ges.append((("ubPHi", k), add_comb({}, eval_p(k), 0, -1), -1))

    j_set = set(j_slices)
    for j in j_slices:
        eqs.append((("eqDiag", j), add_comb(eval_h(j, j, 0), eval_p(j), 1, -1), 0))
        eqs.append((("eqB00", j), eval_h(j, 0, 0), 0))
        if j >= 1:
            eqs.append((("eqB10", j), add_comb(eval_h(j, 1, 0), eval_p(j), 1, -1), 0))
        if j + 1 <= n:
            eqs.append((("eqB01", j), add_comb(eval_h(j, 0, 1), eval_p(j), 1, -1), 0))
        for a in range(j + 1):
            for b in range(n - j + 1):
                h = eval_h(j, a, b)
                pi = eval_p(a + b)
                pj = eval_p(j)
                ges.append((("ubHGe0", j, a, b), h, 0))
                ges.append((("ubHLePi", j, a, b), add_comb(pi, h, 1, -1), 0))
                ges.append((("ubHLePj", j, a, b), add_comb(pj, h, 1, -1), 0))
                ges.append((("ubHMcc", j, a, b), add_comb(h, add_comb(pi, pj, 1, 1), 1, -1), -1))

    for idx_a, i in enumerate(j_slices):
        for j in j_slices[idx_a + 1 :]:
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                # eqSym i j t: h_j(t, i-t) - h_i(t, j-t) = 0
                eqs.append((("eqSym", i, j, t), add_comb(eval_h(j, t, i - t), eval_h(i, t, j - t), 1, -1), 0))

    target = {col: obj_sign * val for col, val in eval_p(obj_k).items()}
    return nvars, u_idx, c_idx, eqs, ges, target


def solve_exact_dual_steps(
    nvars: int,
    eqs: list[tuple[tuple, dict[int, int], int]],
    ges: list[tuple[tuple, dict[int, int], int]],
    target: dict[int, int],
    strict_lb: Fraction,
    round_scale: int | None = None,
) -> tuple[int, int, list[tuple[tuple, int]], Fraction]:
    """Solve LP and extract exact integer dual certificate `(scale, expected_lb, steps, exact_lb_frac)`.

    Returns:
      scale (Nat > 0), expected_lb (Int), steps = [(tag, int_mult), ...], proven_lb (Fraction)
    such that:
      sum_s mult_s * row_s == scale * target
      sum_s mult_s * rhs_s == expected_lb
      expected_lb / scale > strict_lb
    """
    c_f = np.zeros(nvars, dtype=np.float64)
    for col, v in target.items():
        c_f[col] = float(v)

    # Normalize rows for HiGHS conditioning
    eq_rows, eq_cols, eq_vals, b_eq = [], [], [], []
    for r_i, (_, rd, rhs) in enumerate(eqs):
        mx = max((abs(v) for v in rd.values()), default=1)
        for col, v in rd.items():
            eq_rows.append(r_i)
            eq_cols.append(col)
            eq_vals.append(v / mx)
        b_eq.append(rhs / mx)

    ub_rows, ub_cols, ub_vals, b_ub = [], [], [], []
    for r_i, (_, rd, rhs) in enumerate(ges):
        mx = max((abs(v) for v in rd.values()), default=1)
        for col, v in rd.items():
            ub_rows.append(r_i)
            ub_cols.append(col)
            ub_vals.append(-v / mx)
        b_ub.append(-rhs / mx)

    A_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(len(eqs), nvars))
    A_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(len(ges), nvars))
    res = linprog(c=c_f, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
    if not res.success:
        raise RuntimeError(f"LP failed: status={res.status} msg={res.message}")
    if res.fun <= float(strict_lb):
        raise RuntimeError(f"Primal optimum {res.fun} <= strict_lb {float(strict_lb)}")

    y_eq = res.eqlin.marginals
    y_ub = res.ineqlin.marginals
    act_eq = [i for i, v in enumerate(y_eq) if abs(v) > 1e-11]
    act_ge = [i for i, v in enumerate(y_ub) if v < -1e-11]

    # Build candidate pool: (tag, row_dict, rhs_int, is_ge, norm_float_row)
    cands = []
    for i in act_eq:
        tag, rd, rhs = eqs[i]
        arr = np.zeros(nvars, dtype=np.float64)
        for col, v in rd.items():
            arr[col] = float(v)
        mx = max(1.0, float(np.max(np.abs(arr))))
        cands.append((tag, rd, rhs, False, arr / mx))
    for i in act_ge:
        tag, rd, rhs = ges[i]
        arr = np.zeros(nvars, dtype=np.float64)
        for col, v in rd.items():
            arr[col] = float(v)
        mx = max(1.0, float(np.max(np.abs(arr))))
        cands.append((tag, rd, rhs, True, arr / mx))

    mat_f = np.array([c[4] for c in cands], dtype=np.float64)
    _, R_qr, piv = qr(mat_f.T, pivoting=True)
    diag = np.abs(np.diag(R_qr))
    rank = int(np.sum(diag > 1e-10 * (diag[0] if len(diag) else 1.0)))
    chosen = list(piv[:rank])

    mt_entries = {}
    for ci, oi in enumerate(chosen):
        for col, v in cands[oi][1].items():
            mt_entries[(col, ci)] = sp.Integer(v)
    mt_sp = sp.SparseMatrix(nvars, len(chosen), mt_entries)
    rhs_sp = sp.Matrix(nvars, 1, lambda r, _: sp.Integer(target.get(r, 0)))

    sol, params = mt_sp.gauss_jordan_solve(rhs_sp)
    if params:
        sol = sol.subs({p: 0 for p in params})

    y_fracs: list[tuple[tuple, dict[int, int], int, bool, Fraction]] = []
    for ci, oi in enumerate(chosen):
        val = sol[ci, 0]
        qf = Fraction(int(val.p), int(val.q))
        tag, rd, rhs, is_ge, _ = cands[oi]
        if is_ge and qf < 0:
            raise RuntimeError(f"Negative dual {qf} on inequality {tag}")
        if qf != 0:
            y_fracs.append((tag, rd, rhs, is_ge, qf))

    # Clear LCM of all denominators to get exact integer certificate!
    denom_lcm = 1
    for _, _, _, _, qf in y_fracs:
        denom_lcm = math.lcm(denom_lcm, qf.denominator)

    # Check if denom_lcm is huge; if requested or > 10^25, try integer-rounded perturbation
    # Wait: first check exact LCM size!
    scale = denom_lcm
    steps: list[tuple[tuple, int]] = []
    recon: dict[int, int] = defaultdict(int)
    expected_lb = 0
    for tag, rd, rhs, is_ge, qf in y_fracs:
        mult = int(qf * scale)
        assert mult == qf * scale
        if is_ge:
            assert mult >= 0
        steps.append((tag, mult))
        for col, v in rd.items():
            recon[col] += mult * v
        expected_lb += mult * rhs

    for col in range(nvars):
        assert recon.get(col, 0) == scale * target.get(col, 0), f"Mismatch at col {col}"

    # Simplify by GCD of scale, expected_lb, and all mults
    g = math.gcd(scale, abs(expected_lb))
    for _, m in steps:
        g = math.gcd(g, abs(m))
    if g > 1:
        scale //= g
        expected_lb //= g
        steps = [(t, m // g) for t, m in steps]

    proven_lb = Fraction(expected_lb, scale)
    assert proven_lb > strict_lb, f"proven_lb {proven_lb} <= strict_lb {strict_lb}"
    return scale, expected_lb, steps, proven_lb


def build_psd_bino_step_lp(
    n: int,
    d: int,
    S: list[int],
    psd_cuts: list[tuple[int, list[tuple[int, int]]]],
    target_m: list[tuple[int, int, int, int]],
):
    """Build Step-3 LP in EXACT correspondence with `TerwilligerPSD.PsdBinoStep`!

    Variables: c[j, r, s] for j in 0..n, r+s <= d  ((n+1)*(d+1)*(d+2)/2 vars).
    """
    c_idx: dict[tuple[int, int, int], int] = {}
    nxt = 0
    for j in range(n + 1):
        for r in range(d + 1):
            for s in range(d + 1 - r):
                c_idx[(j, r, s)] = nxt
                nxt += 1
    nvars = nxt

    def eval_h(j: int, a: int, b: int) -> dict[int, int]:
        out: dict[int, int] = {}
        for r in range(min(d, j, a) + 1):
            ca = math.comb(a, r)
            if not ca:
                continue
            for s in range(min(d - r, n - j, b) + 1):
                cb = math.comb(b, s)
                if cb:
                    out[c_idx[(j, r, s)]] = ca * cb
        return out

    def eval_m(i: int, j: int, t: int) -> dict[int, int]:
        i0, j0 = (i, j) if i <= j else (j, i)
        return eval_h(j0, t, i0 - t)

    def add_scaled(acc: dict[int, int], d_in: dict[int, int], sc: int) -> None:
        if sc == 0:
            return
        for k, v in d_in.items():
            nv = acc.get(k, 0) + sc * v
            if nv == 0:
                acc.pop(k, None)
            else:
                acc[k] = nv

    eqs: list[tuple[tuple, dict[int, int], int]] = []
    ges: list[tuple[tuple, dict[int, int], int]] = []

    # eqSym i j t (i < j): eval_h(j, t, i-t) - eval_h(i, t, j-t) = 0
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                rd: dict[int, int] = {}
                add_scaled(rd, eval_h(j, t, i - t), 1)
                add_scaled(rd, eval_h(i, t, j - t), -1)
                if rd:
                    eqs.append((("eqSym", i, j, t), rd, 0))

    # eqDiag i: C(n, i) * m(i, i, i) = S[i]
    for i in range(n + 1):
        rd = {}
        add_scaled(rd, eval_m(i, i, i), math.comb(n, i))
        eqs.append((("eqDiag", i), rd, S[i]))

    # eqHyp i j (i <= j): C(n, i) * sum_t C(i,t) C(n-i, j-t) m(i, j, t) = S[i] * S[j]
    for i in range(n + 1):
        for j in range(i, n + 1):
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            cni = math.comb(n, i)
            rd = {}
            for t in range(t_lo, t_hi + 1):
                w = cni * math.comb(i, t) * math.comb(n - i, j - t)
                add_scaled(rd, eval_m(i, j, t), w)
            eqs.append((("eqHyp", i, j), rd, S[i] * S[j]))

    # Box / Frechet inequalities for i <= j, valid (i, j, t)
    for i in range(n + 1):
        cni = math.comb(n, i)
        for j in range(i, n + 1):
            cnj = math.comb(n, j)
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                em = eval_m(i, j, t)
                # ubMLo0: m >= 0
                ges.append((("ubMLo0", i, j, t), dict(em), 0))
                # ubMLePi: -C(n, i) * m >= -S[i]
                rd1 = {col: -cni * v for col, v in em.items()}
                ges.append((("ubMLePi", i, j, t), rd1, -S[i]))
                # ubMLePj: -C(n, j) * m >= -S[j]
                rd2 = {col: -cnj * v for col, v in em.items()}
                ges.append((("ubMLePj", i, j, t), rd2, -S[j]))
                # ubMMcc: C(n, i)*C(n, j) * m >= S[i]*C(n, j) + S[j]*C(n, i) - C(n, i)*C(n, j)
                rd3 = {col: cni * cnj * v for col, v in em.items()}
                rhs3 = S[i] * cnj + S[j] * cni - cni * cnj
                ges.append((("ubMMcc", i, j, t), rd3, rhs3))

    # ubPsd k w: w^T B_tilde^(k) w >= 0
    for k, w_sparse in psd_cuts:
        n2k = n - 2 * k
        rd = {}
        for idx_a, (r, wr) in enumerate(w_sparse):
            for idx_b in range(idx_a, len(w_sparse)):
                c_i, wc = w_sparse[idx_b]
                scale_rc = wr * wr if idx_a == idx_b else 2 * wr * wc
                r0, c0 = (r, c_i) if r <= c_i else (c_i, r)
                cn2kr = math.comb(n2k, r0)
                b_lo = max(0, r0 + c0 - n2k)
                b_hi = min(r0, c0)
                for b in range(b_lo, b_hi + 1):
                    mult_b = cn2kr * math.comb(r0, b) * math.comb(n2k - r0, c0 - b)
                    for a in range(k + 1):
                        sgn = 1 if ((k - a) & 1) == 0 else -1
                        coef = scale_rc * mult_b * sgn * math.comb(k, a)
                        add_scaled(rd, eval_m(k + r0, k + c0, a + b), coef)
        ges.append((("ubPsd", k, tuple(w_sparse)), rd, 0))

    target: dict[int, int] = {}
    for i, j, t, coef in target_m:
        add_scaled(target, eval_m(i, j, t), coef)

    return nvars, c_idx, eqs, ges, target


def verify_bino_steps_exact(
    n: int,
    d: int,
    extra_fix: list[tuple[int, int]],
    steps: list[tuple[tuple, int]],
    obj_k: int,
    obj_sign: int,
    scale: int,
    expected_lb: int,
) -> dict:
    """Exact Python mirror of Lean's `checkBinoBoundU` + `checkBinoCForJ` for all j <= n!"""
    u_trie: dict[int, int] = defaultdict(int)
    c_slices: dict[int, dict[tuple[int, int], int]] = {j: defaultdict(int) for j in range(n + 1)}
    obj_sum = 0

    def add_p(k: int, sc: int) -> None:
        for r in range(min(d, k) + 1):
            u_trie[r] += sc * math.comb(k, r)

    def add_h(j: int, a: int, b: int, sc: int) -> None:
        sl = c_slices[j]
        for r in range(min(d, j, a) + 1):
            ca = math.comb(a, r)
            for s in range(min(d - r, n - j, b) + 1):
                sl[(r, s)] += sc * ca * math.comb(b, s)

    for tag, m in steps:
        kind = tag[0]
        if kind == "eqP0":
            add_p(0, m)
        elif kind == "eqP1":
            add_p(1, m)
            obj_sum += m
        elif kind == "eqPFix":
            _, k, v = tag
            assert (k, v) in extra_fix
            add_p(k, m)
            obj_sum += m * v
        elif kind == "eqDiag":
            _, j = tag
            add_p(j, -m)
            add_h(j, j, 0, m)
        elif kind == "eqB00":
            _, j = tag
            add_h(j, 0, 0, m)
        elif kind == "eqB10":
            _, j = tag
            assert 1 <= j <= n
            add_p(j, -m)
            add_h(j, 1, 0, m)
        elif kind == "eqB01":
            _, j = tag
            assert j + 1 <= n
            add_p(j, -m)
            add_h(j, 0, 1, m)
        elif kind == "eqSym":
            _, i, j, t = tag
            assert valid_triple(n, i, j, t)
            add_h(j, t, i - t, m)
            add_h(i, t, j - t, -m)
        elif kind == "ubPLo":
            _, k = tag
            assert m >= 0
            add_p(k, m)
        elif kind == "ubPHi":
            _, k = tag
            assert m >= 0
            add_p(k, -m)
            obj_sum -= m
        elif kind == "ubHGe0":
            _, j, a, b = tag
            assert m >= 0
            add_h(j, a, b, m)
        elif kind == "ubHLePi":
            _, j, a, b = tag
            assert m >= 0
            add_p(a + b, m)
            add_h(j, a, b, -m)
        elif kind == "ubHLePj":
            _, j, a, b = tag
            assert m >= 0
            add_p(j, m)
            add_h(j, a, b, -m)
        elif kind == "ubHMcc":
            _, j, a, b = tag
            assert m >= 0
            add_p(a + b, -m)
            add_p(j, -m)
            add_h(j, a, b, m)
            obj_sum -= m
        else:
            raise ValueError(kind)

    add_p(obj_k, -scale * obj_sign)
    u_zero = all(v == 0 for v in u_trie.values())
    c_zero = all(all(v == 0 for v in c_slices[j].values()) for j in range(n + 1))
    assert u_zero, f"uTrie nonzero: {dict(u_trie)}"
    assert c_zero, "cTrie nonzero!"
    assert expected_lb <= obj_sum
    max_digits = max([len(str(abs(scale))), len(str(abs(expected_lb)))] + [len(str(abs(m))) for _, m in steps])
    return {"ok": True, "n_steps": len(steps), "max_digits": max_digits, "obj_sum": obj_sum}


def verify_psd_bino_steps_exact(
    n: int,
    d: int,
    S: list[int],
    steps: list[tuple[tuple, int]],
    target_m: list[tuple[int, int, int, int]],
    scale: int,
    expected_lb: int,
) -> dict:
    """Exact Python mirror of Lean's `checkPsdBinoBoundHeader` + `checkPsdBinoSlice` for all j <= n!"""
    c_slices: dict[int, dict[tuple[int, int], int]] = {j: defaultdict(int) for j in range(n + 1)}
    m_slices: dict[int, dict[tuple[int, int], int]] = {j: defaultdict(int) for j in range(n + 1)}
    obj_sum = 0

    def add_h(j: int, a: int, b: int, sc: int) -> None:
        sl = c_slices[j]
        for r in range(min(d, j, a) + 1):
            ca = math.comb(a, r)
            for s in range(min(d - r, n - j, b) + 1):
                sl[(r, s)] += sc * ca * math.comb(b, s)

    def add_m(i: int, j: int, t: int, sc: int) -> None:
        i0, j0 = (i, j) if i <= j else (j, i)
        m_slices[j0][(i0, t)] += sc

    for tag, m in steps:
        kind = tag[0]
        if kind == "eqSym":
            _, i, j, t = tag
            assert valid_triple(n, i, j, t)
            add_h(j, t, i - t, m)
            add_h(i, t, j - t, -m)
        elif kind == "eqDiag":
            _, i = tag
            add_m(i, i, i, m * math.comb(n, i))
            obj_sum += m * S[i]
        elif kind == "eqHyp":
            _, i, j = tag
            cni = math.comb(n, i)
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                w = math.comb(i, t) * math.comb(n - i, j - t)
                add_m(i, j, t, m * cni * w)
            obj_sum += m * (S[i] * S[j])
        elif kind == "ubMLo0":
            _, i, j, t = tag
            assert m >= 0
            add_m(i, j, t, m)
        elif kind == "ubMMcc":
            _, i, j, t = tag
            assert m >= 0
            cni = math.comb(n, i)
            cnj = math.comb(n, j)
            add_m(i, j, t, m * cni * cnj)
            obj_sum += m * (S[i] * cnj + S[j] * cni - cni * cnj)
        elif kind == "ubMLePi":
            _, i, j, t = tag
            assert m >= 0
            add_m(i, j, t, -m * math.comb(n, i))
            obj_sum -= m * S[i]
        elif kind == "ubMLePj":
            _, i, j, t = tag
            assert m >= 0
            add_m(i, j, t, -m * math.comb(n, j))
            obj_sum -= m * S[j]
        elif kind == "ubPsd":
            _, k, w_sparse = tag
            assert m >= 0
            n2k = n - 2 * k
            for idx_a, (r, wr) in enumerate(w_sparse):
                for idx_b in range(idx_a, len(w_sparse)):
                    c_i, wc = w_sparse[idx_b]
                    sc_rc = wr * wr if idx_a == idx_b else 2 * wr * wc
                    r0, c0 = (r, c_i) if r <= c_i else (c_i, r)
                    cn2kr = math.comb(n2k, r0)
                    b_lo = max(0, r0 + c0 - n2k)
                    b_hi = min(r0, c0)
                    for b in range(b_lo, b_hi + 1):
                        mult_b = cn2kr * math.comb(r0, b) * math.comb(n2k - r0, c0 - b)
                        for a in range(k + 1):
                            sgn = 1 if ((k - a) & 1) == 0 else -1
                            add_m(k + r0, k + c0, a + b, m * sc_rc * mult_b * sgn * math.comb(k, a))
        else:
            raise ValueError(kind)

    for i, j, t, coef in target_m:
        add_m(i, j, t, -scale * coef)

    for j in range(n + 1):
        for (i0, t), v in m_slices[j].items():
            if v != 0:
                assert i0 <= j and valid_triple(n, i0, j, t)
                add_h(j, t, i0 - t, v)
        assert all(v == 0 for v in c_slices[j].values()), f"Slice j={j} nonzero!"

    assert expected_lb <= obj_sum
    max_digits = max([len(str(abs(scale))), len(str(abs(expected_lb)))] + [len(str(abs(m))) for _, m in steps])
    return {"ok": True, "n_steps": len(steps), "max_digits": max_digits, "obj_sum": obj_sum}


def fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def fmt_bino_step(tag: tuple, m: int) -> str:
    k = tag[0]
    if k in ("eqP0", "eqP1"):
        return f".{k} {fmt_int(m)}"
    if k == "eqPFix":
        return f".eqPFix {tag[1]} {tag[2]} {fmt_int(m)}"
    if k in ("eqDiag", "eqB00", "eqB10", "eqB01"):
        return f".{k} {tag[1]} {fmt_int(m)}"
    if k == "eqSym":
        return f".eqSym {tag[1]} {tag[2]} {tag[3]} {fmt_int(m)}"
    if k in ("ubPLo", "ubPHi"):
        return f".{k} {tag[1]} {m}"
    if k in ("ubHGe0", "ubHLePi", "ubHLePj", "ubHMcc"):
        return f".{k} {tag[1]} {tag[2]} {tag[3]} {m}"
    raise ValueError(k)


def fmt_psd_step(tag: tuple, m: int) -> str:
    k = tag[0]
    if k == "eqSym":
        return f".eqSym {tag[1]} {tag[2]} {tag[3]} {fmt_int(m)}"
    if k == "eqDiag":
        return f".eqDiag {tag[1]} {fmt_int(m)}"
    if k == "eqHyp":
        return f".eqHyp {tag[1]} {tag[2]} {fmt_int(m)}"
    if k in ("ubMLo0", "ubMMcc", "ubMLePi", "ubMLePj"):
        return f".{k} {tag[1]} {tag[2]} {tag[3]} {m}"
    if k == "ubPsd":
        w_str = "[" + ", ".join(f"({r}, {fmt_int(w)})" for r, w in tag[2]) + "]"
        return f".ubPsd {tag[1]} {w_str} {m}"
    raise ValueError(k)


def build_balanced_tree_str(leaves: list[str], indent: int = 2) -> str:
    if not leaves:
        return ".empty"
    if len(leaves) == 1:
        return f"(.leaf ({leaves[0]}))"
    mid = len(leaves) // 2
    left = build_balanced_tree_str(leaves[:mid], indent + 2)
    right = build_balanced_tree_str(leaves[mid:], indent + 2)
    if len(leaves) <= 4:
        return f"(.node {left} {right})"
    pad = " " * indent
    return f"(.node\n{pad}{left}\n{pad}{right})"


def main() -> int:
    t0 = time.perf_counter()
    summary: dict = {}
    lean_blocks: list[str] = []

    bino_specs = [
        # (name, j_slices, extra_fix, obj_k, obj_sign, strict_lb, strict_num, strict_den, comment)
        (
            "s2Ge85",
            [2, 3, 4, 5, 6, 7],
            [],
            2,
            1,
            Fraction(84, 91),
            84,
            91,
            "Unconditional (14,5): p(2) > 84/91 => S_2 >= 85 (eliminates S_2 = 84)",
        ),
        (
            "faStep1a",
            [2, 3, 4],
            [(14, 0)],
            2,
            1,
            Fraction(90, 91),
            90,
            91,
            "Forced Antipode Step 1A: p(14) = 0 => p(2) > 90/91 => S_2 = 91",
        ),
        (
            "faStep1b",
            [2, 3, 4],
            [(14, 0)],
            13,
            -1,
            Fraction(-1, 14),
            -1,
            14,
            "Forced Antipode Step 1B: p(14) = 0 => -p(13) > -1/14 => S_13 = 0",
        ),
        (
            "faStep2a",
            [2, 3, 4, 5, 6, 7],
            [(2, 1), (13, 0), (14, 0)],
            3,
            1,
            Fraction(223, 364),
            223,
            364,
            "Forced Antipode Step 2A: p(2)=1, p(13)=0, p(14)=0 => p(3) > 223/364 => S_3 >= 224",
        ),
        (
            "faStep2b",
            [2, 3, 4, 5, 6, 7],
            [(2, 1), (13, 0), (14, 0)],
            3,
            -1,
            Fraction(-225, 364),
            -225,
            364,
            "Forced Antipode Step 2B: p(2)=1, p(13)=0, p(14)=0 => -p(3) > -225/364 => S_3 <= 224",
        ),
    ]

    for name, j_sl, extra_fix, obj_k, obj_sign, strict_lb, s_num, s_den, comment in bino_specs:
        nvars, _, _, eqs, ges, target = build_bino_step_lp(14, 5, j_sl, extra_fix, obj_k, obj_sign)
        scale, lb, steps, proven = solve_exact_dual_steps(nvars, eqs, ges, target, strict_lb)
        chk = verify_bino_steps_exact(14, 5, extra_fix, steps, obj_k, obj_sign, scale, lb)
        print(
            f"[OK] {name:10s}: n_steps={chk['n_steps']:3d} max_digits={chk['max_digits']:3d} "
            f"proven={float(proven):.8f} > {float(strict_lb):.8f}"
        )
        summary[name] = {
            "kind": "BinoStep",
            "j_slices": j_sl,
            "extra_fix": extra_fix,
            "obj_k": obj_k,
            "obj_sign": obj_sign,
            "scale_digits": len(str(scale)),
            "n_steps": chk["n_steps"],
            "max_digits": chk["max_digits"],
            "proven_float": float(proven),
            "strict_lb_str": str(strict_lb),
        }
        leaves = [fmt_bino_step(tag, m) for tag, m in steps]
        tree_str = build_balanced_tree_str(leaves, 2)
        ef_str = "[" + ", ".join(f"({k}, {v})" for k, v in extra_fix) + "]"
        sign_str = fmt_int(obj_sign)
        j_lemmas = []
        for j in range(15):
            j_lemmas.append(f"private theorem {name}Cert_c_{j} : checkBinoCForJ 14 5 {j} {name}Cert = true := by decide")
        j_cases = "\n  ".join(f"| {j}, _ => {name}Cert_c_{j}" for j in range(15))
        block = f"""/-! ### {comment} -/

def {name}Scale : ℕ := {scale}
def {name}Lb : ℤ := {fmt_int(lb)}
def {name}Cert : BinTree BinoStep :=
  {tree_str}

theorem {name}Scale_pos : 0 < {name}Scale := by decide
theorem {name}Lb_strict : ({fmt_int(s_num)} : ℤ) * ({name}Scale : ℤ) < ({s_den} : ℤ) * {name}Lb := by decide
theorem {name}Cert_u_ok :
    checkBinoBoundU 14 5 {ef_str} {name}Cert {obj_k} {sign_str} {name}Scale {name}Lb = true := by
  decide

{chr(10).join(j_lemmas)}

theorem {name}Cert_c_ok : ∀ j ≤ 14, checkBinoCForJ 14 5 j {name}Cert = true
  {j_cases}
  | _ + 15, h => absurd h (by omega)
"""
        lean_blocks.append(block)

    # --- Step 3: PsdBinoStep using our exact 5 integer PSD vectors from Tier-1 ---
    fa_cert_path = Path(__file__).resolve().parents[1] / "outputs" / "forced-antipode-14-5-m2-certificate.json"
    fa_data = json.loads(fa_cert_path.read_text(encoding="utf-8"))
    raw_psd = fa_data["step3_rigidity_psd"]["integer_psd_vectors"]
    psd_cuts: list[tuple[int, list[tuple[int, int]]]] = []
    for item in raw_psd:
        k = int(item["k"])
        w_sparse = [(idx, int(val)) for idx, val in enumerate(item["w_int"]) if int(val) != 0]
        psd_cuts.append((k, w_sparse))

    target_m = [(3, 4, 3, 1), (3, 3, 2, -1)]
    nvars3, _, eqs3, ges3, target3 = build_psd_bino_step_lp(14, 5, FA_S_PROFILE, psd_cuts, target_m)
    scale3, lb3, steps3, proven3 = solve_exact_dual_steps(
        nvars3, eqs3, ges3, target3, Fraction(-6161, 48048)
    )
    chk3 = verify_psd_bino_steps_exact(14, 5, FA_S_PROFILE, steps3, target_m, scale3, lb3)
    print(
        f"[OK] {'faStep3':10s}: n_steps={chk3['n_steps']:3d} max_digits={chk3['max_digits']:3d} "
        f"proven={float(proven3):.8f} > {-6161/48048:.8f} (gap={float(proven3 + Fraction(6161,48048)):.3e})"
    )
    summary["faStep3"] = {
        "kind": "PsdBinoStep",
        "n_steps": chk3["n_steps"],
        "max_digits": chk3["max_digits"],
        "scale_digits": len(str(scale3)),
        "proven_float": float(proven3),
        "strict_lb_str": "-6161/48048",
        "psd_cuts_used": sum(1 for tag, _ in steps3 if tag[0] == "ubPsd"),
    }

    leaves3 = [fmt_psd_step(tag, m) for tag, m in steps3]
    tree3_str = build_balanced_tree_str(leaves3, 2)
    s_cases = "\n  ".join(f"| {k} => {v}" for k, v in enumerate(FA_S_PROFILE))
    s3_lemmas = []
    for j in range(15):
        s3_lemmas.append(
            f"private theorem faStep3Cert_s_{j} :\n"
            f"    checkPsdBinoSlice 14 5 {j} faStep3Cert faStep3TargetM faStep3Scale = true := by\n"
            f"  decide"
        )
    s3_cases = "\n  ".join(f"| {j}, _ => faStep3Cert_s_{j}" for j in range(15))
    block3 = f"""/-! ### Forced Antipode Step 3: Exact Integer PSD+Binomial Rigidity Bound -/

def faSProfile : ℕ → ℕ
  {s_cases}
  | _ => 0

def faStep3TargetM : List (ℕ × ℕ × ℕ × ℤ) := [(3, 4, 3, 1), (3, 3, 2, -1)]
def faStep3Scale : ℕ := {scale3}
def faStep3Lb : ℤ := {fmt_int(lb3)}
def faStep3Cert : BinTree PsdBinoStep :=
  {tree3_str}

theorem faStep3Scale_pos : 0 < faStep3Scale := by decide
theorem faStep3Lb_strict : (-6161 : ℤ) * (faStep3Scale : ℤ) < 48048 * faStep3Lb := by decide
theorem faStep3Cert_hdr_ok :
    checkPsdBinoBoundHeader 14 5 faSProfile faStep3Cert faStep3TargetM faStep3Lb = true := by
  decide

{chr(10).join(s3_lemmas)}

theorem faStep3Cert_slices_ok :
    ∀ j ≤ 14, checkPsdBinoSlice 14 5 j faStep3Cert faStep3TargetM faStep3Scale = true
  {s3_cases}
  | _ + 15, h => absurd h (by omega)
"""
    lean_blocks.append(block3)

    header = """module

public import DegreeSensitivity.IntTrieVerifier
public import DegreeSensitivity.TerwilligerPSD

@[expose] public section

/-!
# Exact Integer Certificates for Forced Antipode & `S_2 ≥ 85` on `(n = 14, d = 5)`

All 6 certificates are exact pure-integer balanced `BinTree` dual certificates verified
entirely inside the Lean kernel via `j`-sliced `by decide` lemmas (zero `sorry`, zero `native_decide`):
- `s2Ge85Cert`: Unconditional `p(2) > 84/91` (`S_2 ≥ 85`) for every normalized `(14, 5)` function.
- `faStep1aCert`: Under `p(14) = 0`, `p(2) > 90/91` (`S_2 = 91`).
- `faStep1bCert`: Under `p(14) = 0`, `p(13) < 1/14` (`S_13 = 0`).
- `faStep2aCert`: Under `p(2) = 1, p(13) = 0, p(14) = 0`, `p(3) > 223/364` (`S_3 ≥ 224`).
- `faStep2bCert`: Under `p(2) = 1, p(13) = 0, p(14) = 0`, `p(3) < 225/364` (`S_3 ≤ 224`).
- `faStep3Cert`: Under fixed `faSProfile` + 5 integer PSD vectors, `m(3,4,3) - m(3,3,2) > -6161/48048`.
-/

namespace DegreeSensitivity

"""
    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    OUT_LEAN.write_text(header + "\n".join(lean_blocks) + "\nend DegreeSensitivity\n", encoding="utf-8")

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    summary["elapsed_sec"] = round(time.perf_counter() - t0, 3)
    summary["lean_file"] = str(OUT_LEAN)
    OUT_JSON.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nExported {OUT_LEAN} ({OUT_LEAN.stat().st_size} bytes) in {summary['elapsed_sec']}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
