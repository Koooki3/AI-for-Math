"""Route B (P0): Clean Binomial-Basis Terwilliger LP + PSD Engine for (14, 5) and (20, 6).

Parameterizes:
  - Univariate layer average p(k) = sum_{r=0}^d u_r C(k, r)  (u_0=0, u_1=1; only d-1 free vars!)
  - Bivariate slice h_j(a, b) = m(a+b, j, a) = sum_{r+s <= d} c_{j,r,s} C(a, r) C(b, s)
    for j in J (c_{j,0,0}=0, c_{j,1,0}=c_{j,0,1}=p(j)).

Zero redundant finite-difference rows -> rock-solid numerical conditioning in HiGHS,
plus direct support for:
  - Layer-sum bounds (min/max S_k),
  - Exact integer-profile branching (e.g., S_n in {0, 1}, S_2, S_3),
  - Cutting-plane Terwilliger PSD blocks B_tilde^(k) >= 0 (using Wei's exact formula),
  - Direct comparison against exact witnesses (e.g., (13, 5)).
"""
from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


@dataclass
class BinomialTerwilligerModel:
    n: int
    d: int
    j_slices: list[int]
    nvars: int
    u_idx: dict[int, int]                 # r in 2..d -> var idx
    c_idx: dict[tuple[int, int, int], int]  # (j, r, s) -> var idx
    a_eq: csc_matrix
    b_eq: np.ndarray
    a_ub: csc_matrix
    b_ub: np.ndarray
    # Helper maps to evaluate p(k) and h_j(a, b) as linear forms (dict[var_idx, float], const)
    p_form: dict[int, tuple[dict[int, float], float]]
    h_form: dict[tuple[int, int, int], tuple[dict[int, float], float]]


def _add_scaled(dst: dict[int, float], src: dict[int, float], scale: float) -> None:
    if scale == 0.0:
        return
    for k, v in src.items():
        nv = dst.get(k, 0.0) + v * scale
        if abs(nv) < 1e-15:
            dst.pop(k, None)
        else:
            dst[k] = nv


def build_binomial_terwilliger(
    n: int,
    d: int,
    j_slices: list[int] | None = None,
    fixed_p: dict[int, float] | None = None,
) -> BinomialTerwilligerModel:
    """Construct the clean Binomial-Basis Subset-J Terwilliger LP."""
    if j_slices is None:
        j_slices = list(range(2, n))  # 2..n-1 (j=0,1 are fixed; j=n is trivial/1 point)
    j_slices = sorted(set(j for j in j_slices if 2 <= j <= n))

    # Variables:
    # u_2 .. u_d  (u_0 = 0, u_1 = 1)
    u_idx: dict[int, int] = {}
    nv = 0
    for r in range(2, d + 1):
        u_idx[r] = nv
        nv += 1

    # Linear form for p(k) = k + sum_{r=2}^d C(k, r) u_r
    p_form: dict[int, tuple[dict[int, float], float]] = {}
    for k in range(n + 1):
        vec: dict[int, float] = {}
        for r in range(2, d + 1):
            ckr = math.comb(k, r)
            if ckr:
                vec[u_idx[r]] = float(ckr)
        p_form[k] = (vec, float(k))

    # For each j in j_slices: c_{j, r, s} for r+s <= d, excluding (0,0), (1,0), (0,1)
    # because c_{j,0,0} = 0, c_{j,1,0} = p(j), c_{j,0,1} = p(j).
    c_idx: dict[tuple[int, int, int], int] = {}
    for j in j_slices:
        for r in range(d + 1):
            if r > j:
                continue
            for s in range(d + 1 - r):
                if s > n - j:
                    continue
                if (r, s) in ((0, 0), (1, 0), (0, 1)):
                    continue
                c_idx[(j, r, s)] = nv
                nv += 1

    # Linear form for h_j(a, b) = (a + b) * p(j) + sum_{(r,s) free} C(a, r) C(b, s) c_{j,r,s}
    h_form: dict[tuple[int, int, int], tuple[dict[int, float], float]] = {}
    for j in j_slices:
        pj_vec, pj_const = p_form[j]
        for a in range(j + 1):
            for b in range(n - j + 1):
                vec: dict[int, float] = {}
                const = float(a + b) * pj_const
                _add_scaled(vec, pj_vec, float(a + b))
                for r in range(min(d, a) + 1):
                    car = math.comb(a, r)
                    if not car:
                        continue
                    for s in range(min(d - r, b) + 1):
                        if (r, s) in ((0, 0), (1, 0), (0, 1)):
                            continue
                        idx = c_idx.get((j, r, s))
                        if idx is None:
                            continue
                        cbs = math.comb(b, s)
                        if cbs:
                            vec[idx] = vec.get(idx, 0.0) + float(car * cbs)
                h_form[(j, a, b)] = (vec, const)

    eq_rows: list[int] = []
    eq_cols: list[int] = []
    eq_vals: list[float] = []
    eq_rhs: list[float] = []

    def add_eq(vec: dict[int, float], rhs_val: float) -> None:
        if not vec:
            return
        r_id = len(eq_rhs)
        for col, val in vec.items():
            eq_rows.append(r_id)
            eq_cols.append(col)
            eq_vals.append(val)
        eq_rhs.append(rhs_val)

    # 1. Diagonal equality: h_j(j, 0) = p(j)
    for j in j_slices:
        hv, hc = h_form[(j, j, 0)]
        pv, pc = p_form[j]
        diff = dict(hv)
        _add_scaled(diff, pv, -1.0)
        add_eq(diff, pc - hc)

    # 2. Symmetry equality: for j1 < j2 in j_slices and valid t: h_{j1}(t, j2 - t) = h_{j2}(t, j1 - t)
    for idx1, j1 in enumerate(j_slices):
        for j2 in j_slices[idx1 + 1 :]:
            t_lo = max(0, j1 + j2 - n)
            t_hi = min(j1, j2)
            for t in range(t_lo, t_hi + 1):
                v1, c1 = h_form[(j1, t, j2 - t)]
                v2, c2 = h_form[(j2, t, j1 - t)]
                diff = dict(v1)
                _add_scaled(diff, v2, -1.0)
                add_eq(diff, c2 - c1)

    # 3. Optional fixed_p
    if fixed_p:
        for k, val in fixed_p.items():
            pv, pc = p_form[k]
            add_eq(dict(pv), float(val) - pc)

    ub_rows: list[int] = []
    ub_cols: list[int] = []
    ub_vals: list[float] = []
    ub_rhs: list[float] = []

    def add_ub(vec: dict[int, float], rhs_val: float) -> None:
        if not vec:
            return
        r_id = len(ub_rhs)
        for col, val in vec.items():
            ub_rows.append(r_id)
            ub_cols.append(col)
            ub_vals.append(val)
        ub_rhs.append(rhs_val)

    # 4. Univariate bounds: 0 <= p(k) <= 1 for k = 2..n
    for k in range(2, n + 1):
        pv, pc = p_form[k]
        # -p(k) <= 0  -> -pv x <= pc
        add_ub({c: -v for c, v in pv.items()}, pc)
        # p(k) <= 1   -> pv x <= 1 - pc
        add_ub(dict(pv), 1.0 - pc)

    # 5. Bivariate Frechet / McCormick bounds for every j in j_slices, valid (a, b):
    #    h >= 0,  h <= p(j),  h <= p(a+b),  h >= p(j) + p(a+b) - 1
    for j in j_slices:
        pj_v, pj_c = p_form[j]
        for a in range(j + 1):
            for b in range(n - j + 1):
                i = a + b
                if i <= 1 or (i == j and a == j):
                    continue
                hv, hc = h_form[(j, a, b)]
                pi_v, pi_c = p_form[i]
                # -h <= 0
                add_ub({c: -v for c, v in hv.items()}, hc)
                # h - p(j) <= 0
                v1 = dict(hv)
                _add_scaled(v1, pj_v, -1.0)
                add_ub(v1, pj_c - hc)
                # h - p(i) <= 0
                v2 = dict(hv)
                _add_scaled(v2, pi_v, -1.0)
                add_ub(v2, pi_c - hc)
                # p(i) + p(j) - h <= 1
                v3 = dict(pi_v)
                _add_scaled(v3, pj_v, 1.0)
                _add_scaled(v3, hv, -1.0)
                add_ub(v3, 1.0 - pi_c - pj_c + hc)

    a_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(len(eq_rhs), nv))
    b_eq = np.array(eq_rhs, dtype=np.float64)
    a_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(len(ub_rhs), nv))
    b_ub = np.array(ub_rhs, dtype=np.float64)
    return BinomialTerwilligerModel(
        n=n,
        d=d,
        j_slices=j_slices,
        nvars=nv,
        u_idx=u_idx,
        c_idx=c_idx,
        a_eq=a_eq,
        b_eq=b_eq,
        a_ub=a_ub,
        b_ub=b_ub,
        p_form=p_form,
        h_form=h_form,
    )


def _eval_form(x: np.ndarray, form: tuple[dict[int, float], float]) -> float:
    vec, const = form
    val = const
    for col, coeff in vec.items():
        val += coeff * float(x[col])
    return val


def build_terwilliger_btilde_matrix(
    model: BinomialTerwilligerModel, x: np.ndarray, k: int
) -> np.ndarray:
    """Build Wei's scaled Terwilliger PSD matrix B_tilde^(k) (size (n-2k+1) x (n-2k+1)) from LP solution x."""
    n = model.n
    m_dim = n - 2 * k
    size = m_dim + 1
    mat = np.zeros((size, size), dtype=np.float64)

    def get_m(i: int, j: int, t: int) -> float:
        if i == 0 or j == 0:
            return 0.0
        if i == 1:
            return _eval_form(x, model.p_form[j])
        if j == 1:
            return _eval_form(x, model.p_form[i])
        if i == n and j == n:
            return _eval_form(x, model.p_form[n])
        if (j, t, i - t) in model.h_form:
            return _eval_form(x, model.h_form[(j, t, i - t)])
        if (i, t, j - t) in model.h_form:
            return _eval_form(x, model.h_form[(i, t, j - t)])
        raise KeyError(f"Missing slice for m({i},{j},{t})")

    for r in range(size):
        for c in range(r, size):
            total = 0.0
            b_lo = max(0, r + c - m_dim)
            b_hi = min(r, c)
            for b in range(b_lo, b_hi + 1):
                pc = math.comb(m_dim, b) * math.comb(m_dim - b, r - b) * math.comb(m_dim - r, c - b)
                inner = 0.0
                for a in range(k + 1):
                    sgn = 1.0 if ((k - a) & 1) == 0 else -1.0
                    inner += sgn * math.comb(k, a) * get_m(k + r, k + c, a + b)
                total += pc * inner
            mat[r, c] = total
            mat[c, r] = total
    return mat


def _btilde_cut_form(
    model: BinomialTerwilligerModel, k: int, w: np.ndarray
) -> tuple[dict[int, float], float]:
    """Return linear form for -w^T B_tilde^(k) w <= 0."""
    n = model.n
    m_dim = n - 2 * k
    size = m_dim + 1
    vec: dict[int, float] = {}
    const = 0.0

    def get_m_form(i: int, j: int, t: int) -> tuple[dict[int, float], float]:
        if i == 0 or j == 0:
            return ({}, 0.0)
        if i == 1:
            return model.p_form[j]
        if j == 1:
            return model.p_form[i]
        if i == n and j == n:
            return model.p_form[n]
        if (j, t, i - t) in model.h_form:
            return model.h_form[(j, t, i - t)]
        return model.h_form[(i, t, j - t)]

    for r in range(size):
        wr = float(w[r])
        if abs(wr) < 1e-12:
            continue
        for c in range(size):
            wc = float(w[c])
            if abs(wc) < 1e-12:
                continue
            wrc = wr * wc
            b_lo = max(0, r + c - m_dim)
            b_hi = min(r, c)
            for b in range(b_lo, b_hi + 1):
                pc = math.comb(m_dim, b) * math.comb(m_dim - b, r - b) * math.comb(m_dim - r, c - b)
                for a in range(k + 1):
                    sgn = 1.0 if ((k - a) & 1) == 0 else -1.0
                    mult = -wrc * pc * sgn * math.comb(k, a)
                    mv, mc = get_m_form(k + r, k + c, a + b)
                    _add_scaled(vec, mv, mult)
                    const += mult * mc
    return vec, const


def optimize_with_psd_cuts(
    model: BinomialTerwilligerModel,
    obj_form: tuple[dict[int, float], float],
    *,
    sense: str = "min",  # "min" or "max"
    use_psd: bool = True,
    max_psd_iters: int = 25,
    eig_tol: float = -1e-7,
) -> dict:
    """Optimize a linear form over the Binomial-Basis Terwilliger LP (+ optional PSD cutting planes)."""
    c = np.zeros(model.nvars, dtype=np.float64)
    sign = 1.0 if sense == "min" else -1.0
    for col, val in obj_form[0].items():
        c[col] = sign * val

    extra_rows: list[tuple[dict[int, float], float]] = []
    cuts_added = 0
    last_x: np.ndarray | None = None
    min_eig_seen = 0.0

    for _it in range(max_psd_iters if use_psd else 1):
        if extra_rows:
            er, ec, ev, eb = [], [], [], []
            for r_id, (v, rhs_val) in enumerate(extra_rows):
                for col, val in v.items():
                    er.append(r_id)
                    ec.append(col)
                    ev.append(val)
                eb.append(rhs_val)
            from scipy.sparse import vstack

            a_ub_cur = vstack(
                [model.a_ub, csc_matrix((ev, (er, ec)), shape=(len(eb), model.nvars))],
                format="csc",
            )
            b_ub_cur = np.concatenate([model.b_ub, np.array(eb, dtype=np.float64)])
        else:
            a_ub_cur = model.a_ub
            b_ub_cur = model.b_ub

        res = linprog(
            c=c,
            A_ub=a_ub_cur,
            b_ub=b_ub_cur,
            A_eq=model.a_eq,
            b_eq=model.b_eq,
            bounds=(None, None),
            method="highs",
        )
        if not res.success or res.x is None:
            return {
                "feasible": False,
                "status": int(res.status),
                "cuts_added": cuts_added,
                "value": None,
                "min_eig": min_eig_seen,
            }
        last_x = res.x
        if not use_psd:
            val = _eval_form(last_x, obj_form)
            return {
                "feasible": True,
                "status": 0,
                "cuts_added": 0,
                "value": val,
                "min_eig": 0.0,
                "x": last_x,
            }

        # Check all PSD blocks B_tilde^(k) for k = 0 .. min(model.d, model.n // 2)
        added_this_round = 0
        worst_eig = 0.0
        for k in range(0, min(model.d, model.n // 2) + 1):
            blk = build_terwilliger_btilde_matrix(model, last_x, k)
            # Normalize scale for stable eigenvalue detection
            scale = max(1.0, float(np.max(np.abs(blk))))
            evals, evecs = np.linalg.eigh(blk / scale)
            if float(evals[0]) < worst_eig:
                worst_eig = float(evals[0])
            for e_i in range(len(evals)):
                if float(evals[e_i]) < eig_tol:
                    w = evecs[:, e_i]
                    cut_v, cut_c = _btilde_cut_form(model, k, w)
                    # -w^T B w <= 0 -> cut_v x <= -cut_c
                    # Normalize cut row by max abs coeff
                    max_abs = max((abs(v) for v in cut_v.values()), default=1.0)
                    if max_abs > 0:
                        cut_v = {col: val / max_abs for col, val in cut_v.items()}
                        rhs_val = -cut_c / max_abs
                        extra_rows.append((cut_v, rhs_val))
                        added_this_round += 1
                        cuts_added += 1
        min_eig_seen = worst_eig
        if added_this_round == 0:
            break

    val = _eval_form(last_x, obj_form) if last_x is not None else None
    return {
        "feasible": True,
        "status": 0,
        "cuts_added": cuts_added,
        "value": val,
        "min_eig": min_eig_seen,
        "x": last_x,
    }
