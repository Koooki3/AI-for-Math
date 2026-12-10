"""Probe S_2 = 85 and S_2 = 86 (and vertex degrees delta = 0..6) via:
  1. 13-variable Terwilliger PSD on f_0 (and antipodal g_1 when S1[12]=0).
  2. Coupled (f_0, f_1) 13-variable Binomial-Basis Terwilliger LP enforcing:
     - deg(f_0) <= 5, deg(f_1) <= 5,
     - deg(f_1 - f_0) <= 4 on BOTH layer averages AND cross-correlations M_{01}(i, j, t)!
       Specifically:
         h^{(00)}_j(a, b) = pairCorr(f_0, f_0; a+b, j, a)   (bivar deg <= 5)
         h^{(11)}_j(a, b) = pairCorr(f_1, f_1; a+b, j, a)   (bivar deg <= 5)
         h^{(01)}_j(a, b) = pairCorr(f_0, f_1; a+b, j, a)   (bivar deg <= 5, y in L_j has f_1, x in L_{a+b} has f_0)
         h^{(10)}_j(a, b) = pairCorr(f_1, f_0; a+b, j, a)   (bivar deg <= 5, y in L_j has f_0, x in L_{a+b} has f_1)
       EXACT DEGREE-4 DERIVATIVE COUPLING:
         For every fixed j:
           h^{(10)}_j(a, b) - h^{(00)}_j(a, b) = E[ (f_1(x) - f_0(x)) f_0(y) ] has bivar degree <= 4 in (a, b)!!
           h^{(11)}_j(a, b) - h^{(01)}_j(a, b) = E[ (f_1(x) - f_0(x)) f_1(y) ] has bivar degree <= 4 in (a, b)!!
         That means for ALL j and ALL r + s == 5:
           c^{(10)}_{j, r, s} == c^{(00)}_{j, r, s}   AND   c^{(11)}_{j, r, s} == c^{(01)}_{j, r, s}!!
       AND EXACT SYMMETRY:
         h^{(01)}_j(t, i-t) == h^{(10)}_i(t, j-t)  for all valid (i, j, t)!!
       AND EXACT BOOLEAN / FRECHET BOX CONSTRAINTS on ALL 4 correlations, including:
         0 <= m_{01}(i, j, t) <= min(p_0(i), p_1(j)),
         m_{01}(i, j, t) >= p_0(i) + p_1(j) - 1,
         AND exact hypergeometric layer-product equations for (00), (11), (01)!
       AND EXACT 13-var PSD cuts on B_tilde^(k)(f_0) >= 0 and B_tilde^(k)(f_1) >= 0!

Soundness:
  100% SOUND (zero symmetry assumption on f_0 or f_1 — only S_13 averaging of a single fixed coordinate split!).
"""
from __future__ import annotations

import json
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
from explore_tier2_defect_graph_and_deriv import enumerate_vertex_splits  # noqa: E402

AUDIT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-profile-audit" / "tier2_240_profile_audit.json"
OUT_JSON = Path(__file__).resolve().parents[1] / "work" / "tier2-defect-graph" / "s2_85_86_coupled_probe.json"


def check_13var_psd(S0: list[int], max_rounds: int = 25) -> dict:
    """Check if normalized (13, 5) with exact layer sums S0 survives top-1 Terwilliger PSD."""
    fixed_p = {k: S0[k] / math.comb(13, k) for k in range(2, 14)}
    m = build_binomial_terwilliger(13, 5, j_slices=list(range(2, 13)), fixed_p=fixed_p)
    a_ub = m.a_ub
    b_ub = m.b_ub
    nvars = m.nvars
    cuts = 0
    for rnd in range(max_rounds):
        res = linprog(
            c=np.zeros(nvars),
            A_ub=a_ub,
            b_ub=b_ub,
            A_eq=m.a_eq,
            b_eq=m.b_eq,
            bounds=(None, None),
            method="highs",
        )
        if not res.success:
            return {"feasible": False, "status": int(res.status), "cuts": cuts, "round": rnd}
        x = res.x
        worst_eig = 0.0
        worst_cut = None
        for k in range(1, 7):
            M_k = build_terwilliger_btilde_matrix(m, x, k)
            evals, evecs = np.linalg.eigh(M_k)
            if evals[0] < worst_eig:
                worst_eig = float(evals[0])
                worst_cut = (k, evecs[:, 0])
        if worst_eig >= -1e-7 or worst_cut is None:
            return {"feasible": True, "status": 0, "cuts": cuts, "min_eig": worst_eig}
        k, v = worst_cut
        v = v / np.max(np.abs(v))
        # Build exact float cut -v^T B_tilde^(k) v <= 0
        m_dim = 13 - 2 * k
        size = m_dim + 1
        row: dict[int, float] = {}
        const = 0.0
        for r in range(size):
            if abs(v[r]) < 1e-12:
                continue
            for c_i in range(size):
                if abs(v[c_i]) < 1e-12:
                    continue
                vrc = float(v[r] * v[c_i])
                b_lo = max(0, r + c_i - m_dim)
                b_hi = min(r, c_i)
                for b in range(b_lo, b_hi + 1):
                    pc = math.comb(m_dim, b) * math.comb(m_dim - b, r - b) * math.comb(m_dim - r, c_i - b)
                    for a in range(k + 1):
                        sgn = 1.0 if ((k - a) & 1) == 0 else -1.0
                        mult = -vrc * pc * sgn * math.comb(k, a)
                        i_m, j_m, t_m = k + r, k + c_i, a + b
                        if i_m == 0 or j_m == 0:
                            continue
                        if i_m == 1:
                            pv, pc_v = m.p_form[j_m]
                            for col, val in pv.items():
                                row[col] = row.get(col, 0.0) + mult * val
                            const += mult * pc_v
                        elif j_m == 1:
                            pv, pc_v = m.p_form[i_m]
                            for col, val in pv.items():
                                row[col] = row.get(col, 0.0) + mult * val
                            const += mult * pc_v
                        elif i_m == 13 and j_m == 13:
                            pv, pc_v = m.p_form[13]
                            for col, val in pv.items():
                                row[col] = row.get(col, 0.0) + mult * val
                            const += mult * pc_v
                        else:
                            hv, hc_v = m.h_form[(j_m, t_m, i_m - t_m)] if (j_m, t_m, i_m - t_m) in m.h_form else m.h_form[(i_m, t_m, j_m - t_m)]
                            for col, val in hv.items():
                                row[col] = row.get(col, 0.0) + mult * val
                            const += mult * hc_v
        mx = max((abs(val) for val in row.values()), default=1.0)
        cols = list(row.keys())
        vals = [row[c] / mx for c in cols]
        a_ub = vstack([a_ub, csc_matrix((vals, ([0] * len(cols), cols)), shape=(1, nvars))], format="csc")
        b_ub = np.concatenate([b_ub, np.array([-const / mx])])
        cuts += 1
    return {"feasible": True, "status": 0, "cuts": cuts, "min_eig": worst_eig}


def check_coupled_f0_f1_lp(S0: list[int], S1: list[int], j_slices: list[int] | None = None) -> dict:
    """Build and solve the COUPLED (f_0, f_1) 13-variable Terwilliger LP with deg(f_1 - f_0) <= 4!

    Variables:
      For each j in j_slices and r+s <= 5:
        c00[j, r, s], c11[j, r, s], c01[j, r, s], c10[j, r, s]
      Wait: because deg(f_1 - f_0) <= 4:
        for r+s == 5: c10[j, r, s] == c00[j, r, s] and c11[j, r, s] == c01[j, r, s]!!
      We directly share those variables (eliminating redundant columns AND improving conditioning!).
    """
    n = 13
    d = 5
    if j_slices is None:
        j_slices = list(range(1, 13))
    p0 = [S0[k] / math.comb(n, k) for k in range(n + 1)]
    p1 = [S1[k] / math.comb(n, k) for k in range(n + 1)]

    # Index variables: 4 families ("00", "11", "01", "10")
    # Degree-4 derivative coupling:
    #   for r + s == 5: ("10", j, r, s) shares variable with ("00", j, r, s)!
    #                   ("11", j, r, s) shares variable with ("01", j, r, s)!
    var_idx: dict[tuple[str, int, int, int], int] = {}
    nxt = 0
    for j in j_slices:
        for r in range(d + 1):
            for s in range(d + 1 - r):
                if r + s == d:
                    idx_a = nxt
                    nxt += 1
                    idx_b = nxt
                    nxt += 1
                    var_idx[("00", j, r, s)] = idx_a
                    var_idx[("10", j, r, s)] = idx_a
                    var_idx[("01", j, r, s)] = idx_b
                    var_idx[("11", j, r, s)] = idx_b
                else:
                    for fam in ("00", "11", "01", "10"):
                        var_idx[(fam, j, r, s)] = nxt
                        nxt += 1
    nvars = nxt

    def eval_h(fam: str, j: int, a: int, b: int) -> dict[int, float]:
        out: dict[int, float] = {}
        for r in range(min(d, j, a) + 1):
            ca = math.comb(a, r)
            if not ca:
                continue
            for s in range(min(d - r, n - j, b) + 1):
                cb = math.comb(b, s)
                if cb:
                    col = var_idx[(fam, j, r, s)]
                    out[col] = out.get(col, 0.0) + float(ca * cb)
        return out

    eq_rows, eq_cols, eq_vals, b_eq = [], [], [], []
    ub_rows, ub_cols, ub_vals, b_ub = [], [], [], []
    neq = 0
    nub = 0

    def add_eq(rd: dict[int, float], rhs: float):
        nonlocal neq
        mx = max((abs(v) for v in rd.values()), default=1.0)
        if mx == 0:
            return
        for col, v in rd.items():
            eq_rows.append(neq)
            eq_cols.append(col)
            eq_vals.append(v / mx)
        b_eq.append(rhs / mx)
        neq += 1

    def add_ub(rd: dict[int, float], rhs: float):
        nonlocal nub
        mx = max((abs(v) for v in rd.values()), default=1.0)
        if mx == 0:
            return
        for col, v in rd.items():
            ub_rows.append(nub)
            ub_cols.append(col)
            ub_vals.append(v / mx)
        b_ub.append(rhs / mx)
        nub += 1

    # 1. Exact diagonals & boundary identities for each j in j_slices
    for j in j_slices:
        # h00(j, j, 0) = p0(j), h11(j, j, 0) = p1(j)
        add_eq(eval_h("00", j, j, 0), p0[j])
        add_eq(eval_h("11", j, j, 0), p1[j])
        # Since f0(0) = 0: h00(j, 0, 0) = 0, h01(j, 0, 0) = E[f0(0) f1(y)] = 0!
        add_eq(eval_h("00", j, 0, 0), 0.0)
        add_eq(eval_h("01", j, 0, 0), 0.0)
        # Since f1(0) = 1: h11(j, 0, 0) = p1(j), h10(j, 0, 0) = E[f1(0) f0(y)] = p0(j)!
        add_eq(eval_h("11", j, 0, 0), p1[j])
        add_eq(eval_h("10", j, 0, 0), p0[j])
        # Since f0(e_i) = 1 for ALL i in [13]:
        #   h00(j, 1, 0) = p0(j), h00(j, 0, 1) = p0(j)
        #   h01(j, 1, 0) = E[f0(e_i) f1(y) | i in y] = p1(j), h01(j, 0, 1) = p1(j)!
        if j >= 1:
            add_eq(eval_h("00", j, 1, 0), p0[j])
            add_eq(eval_h("01", j, 1, 0), p1[j])
        if j + 1 <= n:
            add_eq(eval_h("00", j, 0, 1), p0[j])
            add_eq(eval_h("01", j, 0, 1), p1[j])
        # Since f1(1^13) = 1:
        #   h11(j, j, n-j) = E[f1(1^13) f1(y)] = p1(j)
        #   h10(j, j, n-j) = E[f1(1^13) f0(y)] = p0(j)!
        add_eq(eval_h("11", j, j, n - j), p1[j])
        add_eq(eval_h("10", j, j, n - j), p0[j])
        # Since f0(1^13) = S0[13] in {0, 1}:
        #   h00(j, j, n-j) = S0[13] * p0(j), h01(j, j, n-j) = S0[13] * p1(j)!
        add_eq(eval_h("00", j, j, n - j), float(S0[13]) * p0[j])
        add_eq(eval_h("01", j, j, n - j), float(S0[13]) * p1[j])
        # Also if S1[1] == 13 (isolated vertex, f1(e_i) = 1 for ALL i!):
        if S1[1] == 13:
            if j >= 1:
                add_eq(eval_h("11", j, 1, 0), p1[j])
                add_eq(eval_h("10", j, 1, 0), p0[j])
            if j + 1 <= n:
                add_eq(eval_h("11", j, 0, 1), p1[j])
                add_eq(eval_h("10", j, 0, 1), p0[j])
        # Also if S0[12] == 0: f0(x)=0 for all |x|=12 => h00(j, a, b)=0 and h01(j, a, b)=0 whenever a+b=12!
        if S0[12] == 0:
            for a in range(j + 1):
                b = 12 - a
                if 0 <= b <= n - j:
                    add_eq(eval_h("00", j, a, b), 0.0)
                    add_eq(eval_h("01", j, a, b), 0.0)
        # Also if S1[12] == 0: f1(x)=0 for all |x|=12 => h11(j, a, b)=0 and h10(j, a, b)=0 whenever a+b=12!
        if S1[12] == 0:
            for a in range(j + 1):
                b = 12 - a
                if 0 <= b <= n - j:
                    add_eq(eval_h("11", j, a, b), 0.0)
                    add_eq(eval_h("10", j, a, b), 0.0)

        # Hypergeometric layer-product equations for every i in 0..n:
        #   sum_t C(j, t) C(n-j, i-t) h^{AB}_j(t, i-t) = C(n, i) * p_A(i) * p_B(j)
        for i in range(n + 1):
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            cni = math.comb(n, i)
            for fam, pa, pb in (("00", p0, p0), ("11", p1, p1), ("01", p0, p1), ("10", p1, p0)):
                rd: dict[int, float] = {}
                for t in range(t_lo, t_hi + 1):
                    w = float(math.comb(j, t) * math.comb(n - j, i - t))
                    for col, v in eval_h(fam, j, t, i - t).items():
                        rd[col] = rd.get(col, 0.0) + w * v
                add_eq(rd, float(cni) * pa[i] * pb[j])

        # Boolean / Frechet box bounds for all valid (a, b)
        for a in range(j + 1):
            for b in range(n - j + 1):
                i = a + b
                for fam, pa, pb in (("00", p0, p0), ("11", p1, p1), ("01", p0, p1), ("10", p1, p0)):
                    h = eval_h(fam, j, a, b)
                    lo = max(0.0, pa[i] + pb[j] - 1.0)
                    hi = min(pa[i], pb[j])
                    add_ub(h, hi)
                    add_ub({c: -v for c, v in h.items()}, -lo)

    # 2. Exact cross-slice symmetries!
    #    h00_j(t, i-t) = h00_i(t, j-t)
    #    h11_j(t, i-t) = h11_i(t, j-t)
    #    h01_j(t, i-t) = h10_i(t, j-t)   (for ALL i, j in j_slices, including i == j!!)
    for idx_a, i in enumerate(j_slices):
        for idx_b in range(idx_a, len(j_slices)):
            j = j_slices[idx_b]
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                if i < j:
                    for fam in ("00", "11"):
                        h1 = eval_h(fam, j, t, i - t)
                        h2 = eval_h(fam, i, t, j - t)
                        rd = dict(h1)
                        for c, v in h2.items():
                            rd[c] = rd.get(c, 0.0) - v
                        add_eq(rd, 0.0)
                # Cross-symmetry h01_j(t, i-t) == h10_i(t, j-t) (even for i == j!)
                h01 = eval_h("01", j, t, i - t)
                h10 = eval_h("10", i, t, j - t)
                rd = dict(h01)
                for c, v in h10.items():
                    rd[c] = rd.get(c, 0.0) - v
                add_eq(rd, 0.0)
                if i < j:
                    h01b = eval_h("01", i, t, j - t)
                    h10b = eval_h("10", j, t, i - t)
                    rd2 = dict(h01b)
                    for c, v in h10b.items():
                        rd2[c] = rd2.get(c, 0.0) - v
                    add_eq(rd2, 0.0)

    # 3. Pointwise diagonal coupling: h01_j(j, 0) = E_{|y|=j}[f0(y) f1(y)]!
    #    Note: we already have 0 <= h01_j(j,0) <= min(p0[j], p1[j]) and >= p0[j]+p1[j]-1,
    #    AND h01_j(j,0) == h10_j(j,0) (covered above for i==j, t==j!).
    #    EVEN BETTER: triangle / 3-Boolean-variable Fréchet on {f0(x), f1(x), f0(y)}:
    #      For any x in L_i, y in L_j with |x ∩ y| = t:
    #        f0(x) + f1(x) - f0(x)f1(x) <= 1 (already covered),
    #        AND: (f1(x) - f0(x)) in {-1, 0, 1} => |f1(x) - f0(x)| = f0(x) + f1(x) - 2 f0(x) f1(x)
    #        Wait: f0(x) f1(x) f0(y) <= min(f0(x)f1(x), f0(x)f0(y), f1(x)f0(y)) ->
    #        f0(x)f0(y) + f1(x)f0(y) - f0(x)f1(x) <= f0(y)  =>
    #          m00(i,j,t) + m10(i,j,t) - m01(i,i,i) <= p0(j)  !!
    #        AND symmetrically:
    #          m01(i,j,t) + m11(i,j,t) - m01(i,i,i) <= p1(j)  !!
    #        AND:
    #          m00(i,j,t) - m10(i,j,t) <= p0(i) - m01(i,i,i)  (since (f0(x)-f1(x))f0(y) <= f0(x)(1-f1(x))!)
    #          m10(i,j,t) - m00(i,j,t) <= p1(i) - m01(i,i,i)  (since (f1(x)-f0(x))f0(y) <= f1(x)(1-f0(x))!)
    #          m01(i,j,t) - m11(i,j,t) <= p0(i) - m01(i,i,i)
    #          m11(i,j,t) - m01(i,j,t) <= p1(i) - m01(i,i,i)
    #    WHOA!! THOSE FOUR CUTTING PLANES COUPLE (f_1 - f_0) DIRECTLY TO THE OVERLAP m01(i,i,i)!!
    for j in j_slices:
        for i in j_slices:
            diag_i = eval_h("01", i, i, 0)
            t_lo = max(0, i + j - n)
            t_hi = min(i, j)
            for t in range(t_lo, t_hi + 1):
                h00 = eval_h("00", j, t, i - t)
                h10 = eval_h("10", j, t, i - t)
                h01 = eval_h("01", j, t, i - t)
                h11 = eval_h("11", j, t, i - t)
                # m00 - m10 + m01(i,i,i) <= p0(i)
                rd = dict(h00)
                for c, v in h10.items():
                    rd[c] = rd.get(c, 0.0) - v
                for c, v in diag_i.items():
                    rd[c] = rd.get(c, 0.0) + v
                add_ub(rd, p0[i])
                # m10 - m00 + m01(i,i,i) <= p1(i)
                rd = dict(h10)
                for c, v in h00.items():
                    rd[c] = rd.get(c, 0.0) - v
                for c, v in diag_i.items():
                    rd[c] = rd.get(c, 0.0) + v
                add_ub(rd, p1[i])
                # m01 - m11 + m01(i,i,i) <= p0(i)
                rd = dict(h01)
                for c, v in h11.items():
                    rd[c] = rd.get(c, 0.0) - v
                for c, v in diag_i.items():
                    rd[c] = rd.get(c, 0.0) + v
                add_ub(rd, p0[i])
                # m11 - m01 + m01(i,i,i) <= p1(i)
                rd = dict(h11)
                for c, v in h01.items():
                    rd[c] = rd.get(c, 0.0) - v
                for c, v in diag_i.items():
                    rd[c] = rd.get(c, 0.0) + v
                add_ub(rd, p1[i])

    A_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(neq, nvars))
    A_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(nub, nvars))
    res = linprog(
        c=np.zeros(nvars),
        A_ub=A_ub,
        b_ub=np.array(b_ub, dtype=np.float64),
        A_eq=A_eq,
        b_eq=np.array(b_eq, dtype=np.float64),
        bounds=(None, None),
        method="highs",
    )
    return {"feasible": bool(res.success), "status": int(res.status), "nvars": nvars, "neq": neq, "nub": nub}


def main() -> int:
    t0 = time.perf_counter()
    audit = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))
    surviving = audit["surviving_profiles"]
    s85 = [S for S in surviving if S[2] == 85][0]
    s86_list = [S for S in surviving if S[2] == 86]

    report: dict = {"s85": {}, "s86": []}

    print("=== 1. Deep Audit of S_2 = 85 (Unique Self-Dual Profile) Across ALL Vertex Degrees delta = 0..6 ===")
    for delta in range(7):
        splits = enumerate_vertex_splits(s85, delta=delta)
        surv_coupled = 0
        surv_psd = 0
        details = []
        for S0, S1 in splits:
            # Quick 13-var coupled LP first!
            c_res = check_coupled_f0_f1_lp(S0, S1, j_slices=list(range(2, 12)))
            p_res = None
            if c_res["feasible"]:
                surv_coupled += 1
                p_res = check_13var_psd(S0, max_rounds=20)
                if p_res["feasible"]:
                    surv_psd += 1
            details.append({"S0": S0, "S1": S1, "coupled_lp": c_res, "psd13": p_res})
        print(f"  S_2=85 delta={delta}: int_splits={len(splits):2d} -> coupled_LP_feas={surv_coupled:2d} -> psd13_feas={surv_psd:2d}")
        for d_item in details:
            if d_item["coupled_lp"]["feasible"]:
                print(f"      S0={d_item['S0']} | psd13={d_item['psd13']}")
        report["s85"][f"delta_{delta}"] = {
            "int_splits": len(splits),
            "coupled_lp_feas": surv_coupled,
            "psd13_feas": surv_psd,
            "details": details,
        }

    print("\n=== 2. Isolated-Vertex (delta=0) Coupled (f_0, f_1) LP on ALL 5 S_2 = 86 Profiles ===")
    for S in s86_list:
        splits = enumerate_vertex_splits(S, delta=0)
        surv_coupled = 0
        surv_psd = 0
        for S0, S1 in splits:
            c_res = check_coupled_f0_f1_lp(S0, S1, j_slices=list(range(2, 12)))
            if c_res["feasible"]:
                surv_coupled += 1
                p_res = check_13var_psd(S0, max_rounds=15)
                if p_res["feasible"]:
                    surv_psd += 1
        print(
            f"  S_2=86 S_3={S[3]} S_12={S[12]:2d} S_13={S[13]}: "
            f"int_splits={len(splits):2d} -> coupled_LP_feas={surv_coupled:2d} -> psd13_feas={surv_psd:2d}"
        )
        report["s86"].append(
            {"S": S, "int_splits": len(splits), "coupled_lp_feas": surv_coupled, "psd13_feas": surv_psd}
        )

    report["elapsed_sec"] = round(time.perf_counter() - t0, 3)
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nCompleted in {report['elapsed_sec']}s. Saved to {OUT_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
