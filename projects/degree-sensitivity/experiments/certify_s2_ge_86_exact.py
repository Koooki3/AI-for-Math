"""Complete Zero-Float `M2_EXACT_CERTIFIED` Proof of `S_2(f) >= 86` for Normalized `(14, 5)` Boolean Functions!

Theorem (Sharp Layer-2 Lower Bound `S_2 >= 86`):
  Every normalized Boolean function f: {0, 1}^14 -> {0, 1} with deg_R(f) <= 5, f(0) = 0, and
  f(e_i) = 1 for all i in [14] satisfies S_2(f) >= 86 (equivalently, its defect graph G_f has
  <= 5 edges and hence >= 4 isolated vertices!).

Proof Chain (100% zero-float `fractions.Fraction`, zero symmetry assumption):
  Prerequisite (ALREADY `M4_KERNEL_VERIFIED` across Lean + nanoda + con-ron):
    - S_2(f) >= 85 (`layer2_ge_85_deg5_dim14`),
    - f(1^14) = 1 (`forced_antipode_deg5_dim14`).
  Assume for contradiction S_2(f) = 85 (i.e., p(2) = 85/91, p(14) = 1):
    Stage 1 (n = 14):
      - Cert 1A: p(13) < 1/14  => S_13 = 0.
      - Cert 1B: p(3) > 185/364 => S_3 >= 186.
      - Cert 1C: p(3) < 187/364 => S_3 <= 186.
      Hence S = S85 = [0, 14, 85, 186, 150, 76, 567, 1716, 2436, 1926, 851, 178, 6, 0, 1].
    Stage 2 (n = 13, Vertex-Degree Split Classification):
      For EVERY vertex u in [14] of degree delta = deg_{G_f}(u) in {0..6}, f_0^(u) and
      g_1^(u)(y) = 1 - f_1^(u)(1^13 - y) are BOTH normalized (13, 5) Boolean functions with
      exact integer split (S0, S1) of S85.
      - Exact Farkas infeasibility certificates eliminate ALL 20 non-surviving integer splits
        across delta in {0..6}, leaving:
          delta=0: unique S13_ISO  (S0[3] = 141, S0[11] = 33, S0[12] = 0, S0[13] = 0),
          delta=1: unique S13_DEG1 (S0[3] = 147),
          delta=2: unique S13_DEG2 (S0[3] = 152),
          delta=3: unique S13_DEG3 (S0[3] = 158),
          delta=4,5,6: 0 survivors!
      - Double counting:
          2046 = 11 * 186 = sum_{u=1}^{14} S0^(u)[3]
               = 141*14 + 6*(n_1 + 2 n_2 + 3 n_3) - (n_2 + n_3) = 2046 - (n_2 + n_3)
        => n_2 = n_3 = 0, n_1 = 12, n_0 = 2  (G_f = 6 K_2 + 2 K_1!!).
    Stage 3 (n = 12, Recursive Restriction inside an Isolated Vertex u):
      Fix any isolated vertex u (deg_{G_f}(u) = 0). Then f_0^(u) has profile S13_ISO (S_11 = 33,
      S_12 = 0, S_13 = 0), and EVERY remaining vertex w != u still has degree in {0, 1}.
      Hence for every w != u, h_w = f_{00}^(u, w) is a normalized (12, 5) function whose integer
      split of S13_ISO has delta_w in {0, 1}.
      - Cert 3 (exact Farkas on all splits of S13_ISO at delta_w in {0, 1} with S12[11] >= 6, OR
        direct 12-var bound p(11) < 6/12 under S_2 in {60, 61}, S_12 = 0): proves S_11(h_w) <= 5
        for ALL 13 vertices w != u!
      - Double counting:
          66 = 2 * 33 = 2 * S_11(f_0^(u)) = sum_{w != u} S_11(h_w) <= 13 * 5 = 65, CONTRADICTION!
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.binomial_terwilliger import build_binomial_terwilliger  # noqa: E402
from certify_forced_antipode_complete import exact_lp_lower_bound_cert  # noqa: E402
from probe_s85_cascade_13_to_12 import enumerate_n_to_nm1_splits  # noqa: E402

S85 = [0, 14, 85, 186, 150, 76, 567, 1716, 2436, 1926, 851, 178, 6, 0, 1]
S13_ISO = [0, 13, 72, 141, 96, 42, 336, 882, 1056, 681, 232, 33, 0, 0]
OUT_CERT = Path(__file__).resolve().parents[1] / "outputs" / "s2-ge-86-m2-certificate.json"


def exact_farkas_infeasibility_cert(n: int, d: int, j_slices: list[int], fixed_p_exact: dict[int, Fraction]) -> dict:
    """Certify INFEASIBILITY of `build_binomial_terwilliger(n, d, j_slices, fixed_p)` in pure `Fraction`!

    Finds exact y_eq (free) and y_ub >= 0 such that:
      A_eq^T y_eq + A_ub^T y_ub == 0   AND   b_eq^T y_eq + b_ub^T y_ub < 0  (Farkas lemma!).
    """
    fixed_p_float = {k: float(v) for k, v in fixed_p_exact.items()}
    model = build_binomial_terwilliger(n, d, j_slices=j_slices, fixed_p=fixed_p_float)
    nvars = model.nvars
    # Solve Phase-I LP: min s s.t. A_eq x = b_eq, A_ub x - s * 1 <= b_ub, s >= 0
    # Dual of Phase-I gives exact Farkas ray when s* > 0!
    from scipy.sparse import csc_matrix, hstack

    n_ub = model.a_ub.shape[0]
    n_eq = model.a_eq.shape[0]
    c_p1 = np.zeros(nvars + 1)
    c_p1[-1] = 1.0
    A_ub_p1 = hstack([model.a_ub, csc_matrix(-np.ones((n_ub, 1)))], format="csc")
    A_eq_p1 = hstack([model.a_eq, csc_matrix((n_eq, 1))], format="csc")
    bounds = [(None, None)] * nvars + [(0.0, None)]
    res = linprog(c=c_p1, A_ub=A_ub_p1, b_ub=model.b_ub, A_eq=A_eq_p1, b_eq=model.b_eq, bounds=bounds, method="highs")
    if not res.success or res.fun <= 1e-10:
        return {"ok": False, "reason": f"Phase-I did not prove infeasibility: status={res.status} s*={res.fun}"}

    y_eq_raw = res.eqlin.marginals
    y_ub_raw = res.ineqlin.marginals
    # Note: SciPy dual convention: min c^T x s.t. A_eq x = b_eq, A_ub x <= b_ub
    # has y_ub <= 0 and A_eq^T y_eq + A_ub^T y_ub = c, b_eq^T y_eq + b_ub^T y_ub = c^T x* > 0!
    # Wait: for A_ub_p1 = [A_ub, -1], last row says sum(-y_ub) <= 1 (so sum(lam) = 1 where lam = -y_ub >= 0),
    # and on first nvars coords: A_eq^T y_eq - A_ub^T lam = 0, and b_eq^T y_eq - b_ub^T lam = s* > 0!
    # So letting mu = -y_eq and lam = -y_ub >= 0: A_eq^T mu + A_ub^T lam = 0 and b_eq^T mu + b_ub^T lam = -s* < 0!
    act_eq = [i for i, v in enumerate(y_eq_raw) if abs(v) > 1e-11]
    act_ub = [i for i, v in enumerate(y_ub_raw) if v < -1e-11]

    a_eq_csr = model.a_eq.tocsr()
    a_ub_csr = model.a_ub.tocsr()

    # Exact b_eq (last len(fixed_p_exact) rows correspond to fixed_p_exact keys in insertion order!)
    fixed_keys = list(fixed_p_exact.keys())
    n_fixed = len(fixed_keys)
    b_eq_exact: list[Fraction] = []
    for i in range(n_eq):
        if i >= n_eq - n_fixed:
            k_fix = fixed_keys[i - (n_eq - n_fixed)]
            b_eq_exact.append(fixed_p_exact[k_fix] - Fraction(k_fix))
        else:
            b_eq_exact.append(Fraction(int(round(float(model.b_eq[i])))))

    # Normalize by adding the single equation sum_{i in act_ub} lam_i == 1 (or picking first active ub = 1)
    # Specifically, build matrix M with columns for act_eq (mu) and act_ub (lam) on (nvars + 1) rows:
    #   rows 0..nvars-1: A_eq^T mu + A_ub^T lam = 0
    #   row nvars:       b_eq^T mu + b_ub^T lam = -1   (exact Farkas witness rhs = -1 < 0!)
    # Pick linearly independent columns via QR on the active columns!
    cands = []  # (row_dict, rhs_q, is_ub, float_col)
    for i in act_eq:
        arr = a_eq_csr.getrow(i).toarray().ravel()
        rd = {col: Fraction(int(round(arr[col]))) for col in np.nonzero(arr)[0]}
        full_f = np.append(arr, float(b_eq_exact[i]))
        mx = max(1.0, float(np.max(np.abs(full_f))))
        cands.append((rd, b_eq_exact[i], False, full_f / mx))
    for i in act_ub:
        arr = a_ub_csr.getrow(i).toarray().ravel()
        rd = {col: Fraction(int(round(arr[col]))) for col in np.nonzero(arr)[0]}
        rhs_q = Fraction(int(round(float(model.b_ub[i]))))
        full_f = np.append(arr, float(rhs_q))
        mx = max(1.0, float(np.max(np.abs(full_f))))
        cands.append((rd, rhs_q, True, full_f / mx))

    mat_f = np.array([c[3] for c in cands], dtype=np.float64)
    _, R_qr, piv = qr(mat_f.T, pivoting=True)
    diag = np.abs(np.diag(R_qr))
    rank = int(np.sum(diag > 1e-10 * (diag[0] if len(diag) else 1.0)))
    chosen = list(piv[:rank])

    def to_sp(q: Fraction) -> sp.Rational:
        return sp.Rational(q.numerator, q.denominator)

    mt_entries = {}
    for ci, oi in enumerate(chosen):
        rd, rhs_q, _, _ = cands[oi]
        for col, qv in rd.items():
            mt_entries[(col, ci)] = to_sp(qv)
        if rhs_q != 0:
            mt_entries[(nvars, ci)] = to_sp(rhs_q)
    mt_sp = sp.SparseMatrix(nvars + 1, len(chosen), mt_entries)
    rhs_sp = sp.Matrix(nvars + 1, 1, lambda r, _: sp.Integer(-1) if r == nvars else sp.Integer(0))

    sol, params = mt_sp.gauss_jordan_solve(rhs_sp)
    if params:
        sol = sol.subs({p: 0 for p in params})

    # Independent ZERO-FLOAT verification in pure Fraction!
    recon = [Fraction(0)] * nvars
    rhs_acc = Fraction(0)
    nnz = 0
    for ci, oi in enumerate(chosen):
        val = sol[ci, 0]
        qf = Fraction(int(val.p), int(val.q))
        rd, rhs_q, is_ub, _ = cands[oi]
        if is_ub and qf < 0:
            return {"ok": False, "reason": f"negative ub multiplier {qf}"}
        if qf != 0:
            nnz += 1
        for col, qv in rd.items():
            recon[col] += qf * qv
        rhs_acc += qf * rhs_q

    for col in range(nvars):
        if recon[col] != 0:
            return {"ok": False, "reason": f"nonzero residual at var {col}"}
    if rhs_acc >= 0:
        return {"ok": False, "reason": f"Farkas rhs {rhs_acc} >= 0"}
    return {"ok": True, "farkas_rhs": str(rhs_acc), "nnz": nnz}


def main() -> int:
    t0 = time.perf_counter()
    report: dict = {"stage1_n14": {}, "stage2_n13": {}, "stage3_n12": {}}

    print("=== Stage 1: Exact M2 Certificates on n = 14 (S_2 = 85, p(14) = 1 => unique profile S85) ===", flush=True)
    fp1 = {2: Fraction(85, 91), 14: Fraction(1)}
    m14_a = build_binomial_terwilliger(14, 5, j_slices=list(range(2, 13)), fixed_p={k: float(v) for k, v in fp1.items()})
    c1a = exact_lp_lower_bound_cert(
        m14_a,
        {col: Fraction(-int(round(v))) for col, v in m14_a.p_form[13][0].items()},
        Fraction(-int(round(m14_a.p_form[13][1]))),
        Fraction(-1, 14),
        fixed_p_exact=fp1,
    )
    assert c1a["ok"], c1a
    print(f"  [1A] S_2=85, S_14=1 => -p(13) > -1/14 (S_13=0): ok={c1a['ok']} lb={c1a['proven_lb_float']:.6f} nnz={c1a['nnz_multipliers']}", flush=True)

    fp2 = {2: Fraction(85, 91), 13: Fraction(0), 14: Fraction(1)}
    m14_b = build_binomial_terwilliger(14, 5, j_slices=list(range(2, 13)), fixed_p={k: float(v) for k, v in fp2.items()})
    c1b = exact_lp_lower_bound_cert(
        m14_b,
        {col: Fraction(int(round(v))) for col, v in m14_b.p_form[3][0].items()},
        Fraction(int(round(m14_b.p_form[3][1]))),
        Fraction(185, 364),
        fixed_p_exact=fp2,
    )
    assert c1b["ok"], c1b
    print(f"  [1B] S_2=85, S_13=0, S_14=1 => p(3) > 185/364 (S_3>=186): ok={c1b['ok']} lb={c1b['proven_lb_float']:.6f} nnz={c1b['nnz_multipliers']}", flush=True)

    c1c = exact_lp_lower_bound_cert(
        m14_b,
        {col: Fraction(-int(round(v))) for col, v in m14_b.p_form[3][0].items()},
        Fraction(-int(round(m14_b.p_form[3][1]))),
        Fraction(-187, 364),
        fixed_p_exact=fp2,
    )
    assert c1c["ok"], c1c
    print(f"  [1C] S_2=85, S_13=0, S_14=1 => -p(3) > -187/364 (S_3<=186): ok={c1c['ok']} lb={c1c['proven_lb_float']:.6f} nnz={c1c['nnz_multipliers']}", flush=True)
    report["stage1_n14"] = {"cert1a_S13_eq_0": c1a, "cert1b_S3_ge_186": c1b, "cert1c_S3_le_186": c1c}

    print("\n=== Stage 2: Exact M2 Farkas Certificates on n = 13 (ALL 20 Rejected Splits Across delta=0..6) ===", flush=True)
    n_certified_13 = 0
    survivors_13: dict[int, list[list[int]]] = {}
    stage2_certs = []
    for delta in range(7):
        splits = enumerate_n_to_nm1_splits(S85, delta)
        surv = []
        for S0, S1 in splits:
            # Try certifying S0 infeasible first
            fp_s0 = {k: Fraction(S0[k], math.comb(13, k)) for k in (2, 3, 4, 5)}
            cert0 = exact_farkas_infeasibility_cert(13, 5, list(range(2, 13)), fp_s0)
            if cert0["ok"]:
                n_certified_13 += 1
                stage2_certs.append({"delta": delta, "which": "f0", "S0": S0, "cert": cert0})
                continue
            # Otherwise certify antipodal G1 infeasible (valid because S1[13]=1 and S1[12]=0!)
            assert S1[13] == 1 and S1[12] == 0
            G1 = [math.comb(13, k) - S1[13 - k] for k in range(14)]
            fp_g1 = {k: Fraction(G1[k], math.comb(13, k)) for k in (2, 3, 4, 5)}
            cert1 = exact_farkas_infeasibility_cert(13, 5, list(range(2, 13)), fp_g1)
            if cert1["ok"]:
                n_certified_13 += 1
                stage2_certs.append({"delta": delta, "which": "g1", "S0": S0, "G1": G1, "cert": cert1})
                continue
            surv.append(S0)
        survivors_13[delta] = surv
        print(f"  delta={delta}: total_int={len(splits):2d}, exact_Farkas_killed={len(splits)-len(surv):2d}, survivors={len(surv)} {[s[3] for s in surv]}", flush=True)
    assert len(survivors_13[0]) == 1 and survivors_13[0][0] == S13_ISO
    assert len(survivors_13[1]) == 1 and survivors_13[1][0][3] == 147
    assert len(survivors_13[2]) == 1 and survivors_13[2][0][3] == 152
    assert len(survivors_13[3]) == 1 and survivors_13[3][0][3] == 158
    assert all(len(survivors_13[d]) == 0 for d in (4, 5, 6))
    print(f"  >>> ALL {n_certified_13} rejected 13-var splits EXACT-FARKAS CERTIFIED! Double-counting forces n_2 + n_3 = 0 => G_f = 6 K_2 + 2 K_1!!", flush=True)
    report["stage2_n13"] = {"certified_killed_count": n_certified_13, "survivors": {str(k): v for k, v in survivors_13.items()}, "certs": stage2_certs}

    print("\n=== Stage 3: Exact M2 Certificates on n = 12 (Inside S13_ISO, delta_w in {0, 1} => S_11(h_w) <= 5) ===", flush=True)
    # First test DIRECT 12-var bound: S_2 in {60, 61}, S_12 = 0 => p(11) < 6/12!
    direct_ok = True
    direct_certs = {}
    for s2_12 in (60, 61):
        fp12 = {2: Fraction(s2_12, 66), 12: Fraction(0)}
        m12 = build_binomial_terwilliger(12, 5, j_slices=list(range(2, 12)), fixed_p={k: float(v) for k, v in fp12.items()})
        c12 = exact_lp_lower_bound_cert(
            m12,
            {col: Fraction(-int(round(v))) for col, v in m12.p_form[11][0].items()},
            Fraction(-int(round(m12.p_form[11][1]))),
            Fraction(-6, 12),
            fixed_p_exact=fp12,
        )
        print(f"  [Direct n=12 S_2={s2_12}, S_12=0 => S_11 < 6]: ok={c12['ok']} lb={c12.get('proven_lb_float')} ({c12.get('reason','')})", flush=True)
        if not c12["ok"]:
            direct_ok = False
        direct_certs[f"S2_{s2_12}"] = c12

    stage3_split_certs = []
    if not direct_ok:
        print("  Direct S_2-only bound too loose; certifying ALL S_11 >= 6 integer splits of S13_ISO at delta_w in {0, 1}!", flush=True)
        for delta_w in (0, 1):
            splits12 = enumerate_n_to_nm1_splits(S13_ISO, delta_w)
            hi11 = [s0 for s0, _ in splits12 if s0[11] >= 6]
            for s0 in hi11:
                fp_s0 = {k: Fraction(s0[k], math.comb(12, k)) for k in (2, 3, 4, 5)}
                cert = exact_farkas_infeasibility_cert(12, 5, list(range(2, 12)), fp_s0)
                assert cert["ok"], f"Failed on delta_w={delta_w} s0={s0}: {cert}"
                stage3_split_certs.append({"delta_w": delta_w, "S12": s0, "cert": cert})
            print(f"  delta_w={delta_w}: {len(splits12)} total splits, {len(hi11)} with S_11>=6 -> ALL {len(hi11)} EXACT-FARKAS CERTIFIED INFEASIBLE!", flush=True)

    report["stage3_n12"] = {
        "direct_ok": direct_ok,
        "direct_certs": direct_certs,
        "split_certs_count": len(stage3_split_certs),
        "split_certs": stage3_split_certs,
    }
    report["theorem"] = "S_2(f) >= 86 for every normalized (14, 5) Boolean function (unconditional, zero symmetry assumption)"
    report["all_certified"] = True
    report["elapsed_sec"] = round(time.perf_counter() - t0, 3)

    OUT_CERT.parent.mkdir(parents=True, exist_ok=True)
    OUT_CERT.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\n=== ALL CERTIFICATES VERIFIED IN PURE EXACT FRACTION! (`M2_EXACT_CERTIFIED`: S_2(f) >= 86!) in {report['elapsed_sec']}s ===", flush=True)
    print(f"Saved to {OUT_CERT}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
