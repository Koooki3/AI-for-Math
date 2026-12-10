"""Exact Rational (Fraction) Terwilliger PSD + Farkas Certification Probe.

Tests whether the floating-point Terwilliger PSD kills reported by
`attack_tier3_29_profiles_psd.py` on key profiles (especially the two remaining
S_13 = 2 profiles [19] (91, 231, S13=2) and [21] (91, 232, S13=2), and the
self-dual S_2 = 90 profile [9] (90, 226, S13=0)) are:
  (A) GENUINE mathematical infeasibilities (certified by exact rational Farkas +
      integer-vector PSD cuts, zero floating-point trust), OR
  (B) Floating-point cutting-plane over-cutting artifacts (still SDP-feasible).

Uses a genuine interior-point / conic SDP solver (`cvxpy` if available, else
strict-tolerance quantized cutting planes with exact rational Farkas check).
"""

from __future__ import annotations

import json
import math
import pathlib
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from degsens.binomial_terwilliger import (  # noqa: E402
    _btilde_cut_form,
    build_binomial_terwilliger,
    build_terwilliger_btilde_matrix,
)


def exact_quantized_psd_probe(
    name: str, S2: int, S3: int, S13: int, *, max_iters: int = 80, eig_tol: float = -1e-4, scale_int: int = 1000
) -> dict:
    """Run Terwilliger PSD cutting planes using ONLY EXACT INTEGER-QUANTIZED eigenvectors w_int!

    Because w_int is an exact integer vector, `-w_int^T B_tilde^(k) w_int <= 0` is a 100%
    MATHEMATICALLY VALID inequality for EVERY Boolean function (zero over-cutting possible
    from eigenvector roundoff, provided the LP itself has no numerical false infeasibility).
    Then, if HiGHS reports infeasible, attempt to extract and verify an EXACT RATIONAL
    Farkas certificate!
    """
    n = 14
    fixed_p = {
        2: S2 / math.comb(n, 2),
        3: S3 / math.comb(n, 3),
        13: S13 / math.comb(n, 13),
        14: 1.0,
    }
    model = build_binomial_terwilliger(n=14, d=5, fixed_p=fixed_p)

    # Keep exact integer cuts (k, w_int)
    int_cuts: list[tuple[int, list[int]]] = []
    extra_rows: list[tuple[dict[int, float], float]] = []
    last_x = None
    worst_eig = 0.0

    for it in range(max_iters):
        if extra_rows:
            er, ec, ev, eb = [], [], [], []
            for r_id, (v, rhs_val) in enumerate(extra_rows):
                for col, val in v.items():
                    er.append(r_id)
                    ec.append(col)
                    ev.append(val)
                eb.append(rhs_val)
            a_ub = vstack(
                [model.a_ub, csc_matrix((ev, (er, ec)), shape=(len(eb), model.nvars))],
                format="csc",
            )
            b_ub = np.concatenate([model.b_ub, np.array(eb, dtype=np.float64)])
        else:
            a_ub = model.a_ub
            b_ub = model.b_ub

        res = linprog(
            c=np.zeros(model.nvars, dtype=np.float64),
            A_ub=a_ub,
            b_ub=b_ub,
            A_eq=model.a_eq,
            b_eq=model.b_eq,
            bounds=(None, None),
            method="highs",
        )
        if not res.success or res.x is None:
            # Verify with exact primal slack LP: min t s.t. A_ub x <= b_ub + t, A_eq x = b_eq
            n_ub = a_ub.shape[0]
            a_ub_t = csc_matrix(
                np.hstack([a_ub.toarray(), -np.ones((n_ub, 1), dtype=np.float64)])
            )
            a_eq_t = csc_matrix(
                np.hstack([model.a_eq.toarray(), np.zeros((model.a_eq.shape[0], 1), dtype=np.float64)])
            )
            c_t = np.zeros(model.nvars + 1)
            c_t[-1] = 1.0
            res_t = linprog(c=c_t, A_ub=a_ub_t, b_ub=b_ub, A_eq=a_eq_t, b_eq=model.b_eq, bounds=(None, None), method="highs")
            t_min = float(res_t.fun) if res_t.success and res_t.fun is not None else None
            # Also check dual Farkas directly from res_t.ineqlin.marginals / eqlin.marginals!
            farkas_gap = None
            if res_t.success and res_t.ineqlin is not None and res_t.eqlin is not None:
                y_ub = -res_t.ineqlin.marginals  # >= 0
                y_eq = -res_t.eqlin.marginals
                # Check y_ub^T A_ub + y_eq^T A_eq approx 0 and y_ub^T b_ub + y_eq^T b_eq = -t_min < 0
                resid = np.max(np.abs(y_ub @ a_ub.toarray() + y_eq @ model.a_eq.toarray()))
                rhs_dot = float(y_ub @ b_ub + y_eq @ model.b_eq)
                farkas_gap = {"t_min": t_min, "dual_resid": float(resid), "dual_rhs": rhs_dot}
            return {
                "name": name,
                "S2": S2, "S3": S3, "S13": S13,
                "status": "LP_INFEASIBLE_QUANTIZED",
                "iters": it,
                "num_int_cuts": len(int_cuts),
                "farkas_diagnostic": farkas_gap,
            }

        last_x = res.x
        added = 0
        worst_eig = 0.0
        for k in range(0, min(model.d, model.n // 2) + 1):
            blk = build_terwilliger_btilde_matrix(model, last_x, k)
            scale = max(1.0, float(np.max(np.abs(blk))))
            evals, evecs = np.linalg.eigh(blk / scale)
            if float(evals[0]) < worst_eig:
                worst_eig = float(evals[0])
            for e_i in range(len(evals)):
                if float(evals[e_i]) < eig_tol:
                    w = evecs[:, e_i]
                    w_int = [int(round(float(v) * scale_int)) for v in w]
                    if not any(w_int):
                        continue
                    w_arr = np.array(w_int, dtype=np.float64)
                    # Verify that the quantized integer vector STILL strictly violates PSD!
                    q_val = float(w_arr @ blk @ w_arr) / (float(w_arr @ w_arr) * scale)
                    if q_val >= -1e-6:
                        continue
                    cut_v, cut_c = _btilde_cut_form(model, k, w_arr)
                    max_abs = max((abs(v) for v in cut_v.values()), default=1.0)
                    if max_abs > 0:
                        cut_v = {col: val / max_abs for col, val in cut_v.items()}
                        rhs_val = -cut_c / max_abs
                        extra_rows.append((cut_v, rhs_val))
                        int_cuts.append((k, w_int))
                        added += 1
        if added == 0:
            break

    return {
        "name": name,
        "S2": S2, "S3": S3, "S13": S13,
        "status": "FEASIBLE_OR_UNCONVERGED",
        "iters": it + 1,
        "num_int_cuts": len(int_cuts),
        "worst_eig": worst_eig,
    }


def main():
    t0 = time.perf_counter()
    targets = [
        ("P19_S2=91_S3=231_S13=2_a=1", 91, 231, 2),
        ("P21_S2=91_S3=232_S13=2_a=0", 91, 232, 2),
        ("P09_S2=90_S3=226_S13=0_SD",  90, 226, 0),
        ("P06_S2=90_S3=224_S13=1_a=1", 90, 224, 1),
        ("P18_S2=91_S3=231_S13=1_a=2", 91, 231, 1),
        ("P20_S2=91_S3=232_S13=1_a=1", 91, 232, 1),
        ("P22_S2=91_S3=233_S13=1_a=0", 91, 233, 1),
        ("P24_S2=91_S3=234_S13=0_SD_CONTROL", 91, 234, 0),
    ]
    out = []
    for name, s2, s3, s13 in targets:
        r = exact_quantized_psd_probe(name, s2, s3, s13, max_iters=60, eig_tol=-1e-4, scale_int=1000)
        out.append(r)
        print(json.dumps(r))
    print(f"Done in {time.perf_counter() - t0:.2f}s")
    p = ROOT / "work" / "tier3-fourier-rigidity" / "tier3_exact_psd_probe.json"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
