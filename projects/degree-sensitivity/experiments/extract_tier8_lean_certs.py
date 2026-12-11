# ruff: noqa: E741
"""Extract compact pure-integer certificates ready for Lean 4 M4 formalization:
1. D=12, w=(3^6, 2^7): two exact cleared-integer bi-graded Krawtchouk-Farkas dual weight
   vectors proving F(1^13) > 0 and F(1^13) < 1 (replacing M2 exact-Q with M4 Lean 4!).
2. Orbit #41 unique Delta*: search for a SPARSE pure-integer High-Walsh dual vector c_hi
   (minimizing L1 norm of c_hi directly!) so Orbit #41 can also be verified in Lean 4!
"""

from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def krawtchouk(n: int, j: int, k: int) -> int:
    total = 0
    for r in range(j + 1):
        if r <= k and (j - r) <= (n - k):
            total += ((-1) ** r) * math.comb(k, r) * math.comb(n - k, j - r)
    return total


def extract_d12_3x6_2x7_integer_duals() -> dict:
    """Compute exact pure-integer cleared-denominator weights W_lb, W_ub on un-averaged
    bi-graded layer sums L_{k,l} = sum_{|x|=k, |y|=l} h(x, y) for D=12, w=(3^6, 2^7),
    giving strict bounds H_{6,7} < 1 (i.e. F(1^13) > 0) and H_{6,7} > -1 (i.e. F(1^13) < 1)!
    Recall h = 1 - 2F, so F(1^13) = 0 <=> L_{6,7} = 1, and F(1^13) = 1 <=> L_{6,7} = -1!
    """
    nh, nl, D = 6, 7, 12
    layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
    layer_idx = {kl: i for i, kl in enumerate(layers)}
    n_layers = len(layers)  # 7 * 8 = 56
    blocks = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b <= D]

    # Build K_sum[block, layer] = sum_{|x|=k, |y|=l} chi_T(x, y) = K_sum(nh, a, k) * K_sum(nl, b, l)
    # Wait: K_sum(n, a, k) = sum_{|x|=k} chi_T(x) for |T|=a = krawtchouk(n, k, a)!
    # Let's check: sum_{|x|=k} chi_T(x) = sum_r (-1)^r C(a, r) C(n-a, k-r) = krawtchouk(n, k, a)?
    # Check: krawtchouk(n, j, k) = sum_r (-1)^r C(k, r) C(n-k, j-r), so with j=k and k=a:
    # sum_r (-1)^r C(a, r) C(n-a, k-r) = krawtchouk(n, k, a)! YES!
    # Check at a=0: krawtchouk(n, k, 0) = C(n, k). At k=0: krawtchouk(n, 0, a) = 1. Exact!
    Kmat = np.zeros((len(blocks), n_layers), dtype=float)
    for bi, (a, b) in enumerate(blocks):
        for li, (k, l) in enumerate(layers):
            Kmat[bi, li] = float(krawtchouk(nh, k, a) * krawtchouk(nl, l, b))

    # Fixed layers for h = 1 - 2F:
    # (0, 0): L_{0,0} = 1
    # (1, 0): L_{1,0} = -6
    # (0, 1): L_{0,1} = -7
    # Target layer: (6, 7), where L_{6,7} in {-1, +1} (size 1!).
    # Bounds on free layers: |L_{k,l}| <= C(6, k) * C(7, l).
    caps = np.array([math.comb(nh, k) * math.comb(nl, l) for k, l in layers], dtype=float)
    fixed_layers = {(0, 0): 1, (1, 0): -6, (0, 1): -7}
    target = (6, 7)

    # Solve dual LP directly for W in R^56 with:
    #   Kmat @ W = 0  (orthogonality to all allowed Fourier blocks!)
    #   W[target] = -1  (for upper bound on L_{6,7}: L_{6,7} = sum_{i!=target} W_i L_i <= fixed_contrib + sum_{free} |W_i| cap_i)
    # Wait: if sum_i W_i L_i = 0 and W[target] = -1, then L_{6,7} = sum_{fixed} W_i L_i + sum_{free} W_i L_i
    #   <= sum_{fixed} W_i L_i + sum_{free} |W_i| cap_i!
    # To get upper bound < +1 (ruling out L_{6,7} = +1, i.e., F(1)=0), minimize sum_{fixed} W_i L_i + sum_{free} |W_i| cap_i!
    # To get lower bound > -1 (ruling out L_{6,7} = -1, i.e., F(1)=1), set W[target] = +1 and minimize
    #   sum_{fixed} W_i L_i + sum_{free} |W_i| cap_i (which bounds -L_{6,7} < +1, i.e., L_{6,7} > -1)!
    def solve_exact_dual(target_sign: int) -> dict:
        # Variables: w_pos[0..55] >= 0, w_neg[0..55] >= 0, W = w_pos - w_neg
        c = np.zeros(2 * n_layers, dtype=float)
        for i, kl in enumerate(layers):
            if kl == target:
                continue
            elif kl in fixed_layers:
                c[i] = float(fixed_layers[kl])
                c[n_layers + i] = -float(fixed_layers[kl])
            else:
                c[i] = caps[i]
                c[n_layers + i] = caps[i]
        A_eq = np.zeros((len(blocks) + 1, 2 * n_layers), dtype=float)
        A_eq[: len(blocks), :n_layers] = Kmat
        A_eq[: len(blocks), n_layers:] = -Kmat
        t_idx = layer_idx[target]
        A_eq[len(blocks), t_idx] = 1.0
        A_eq[len(blocks), n_layers + t_idx] = -1.0
        b_eq = np.zeros(len(blocks) + 1, dtype=float)
        b_eq[len(blocks)] = float(target_sign)
        res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
        assert res.success, f"LP failed: {res.message}"
        W_flt = res.x[:n_layers] - res.x[n_layers:]
        # Identify exact nonzero support (basis!) and solve the exact rational linear system!
        nz = [i for i in range(n_layers) if abs(W_flt[i]) > 1e-10]
        # Build exact Fraction linear system on nz columns: Kmat[:, nz] @ w_nz = 0, w[target] = target_sign
        # Note: if |nz| > rank + 1, pick a minimal subset or solve via sympy/exact RREF!
        # Let's check rank and solve using exact Gaussian elimination in Fraction!
        rows_F = []
        rhs_F = []
        for bi, (a, b) in enumerate(blocks):
            rows_F.append([Fraction(krawtchouk(nh, layers[i][0], a) * krawtchouk(nl, layers[i][1], b)) for i in nz])
            rhs_F.append(Fraction(0))
        t_pos = nz.index(t_idx)
        rows_F.append([Fraction(1 if j == t_pos else 0) for j in range(len(nz))])
        rhs_F.append(Fraction(target_sign))

        # Exact RREF
        m_r, n_c = len(rows_F), len(nz)
        M = [rows_F[r] + [rhs_F[r]] for r in range(m_r)]
        piv_cols = []
        row = 0
        for col in range(n_c):
            piv = None
            for r in range(row, m_r):
                if M[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            M[row], M[piv] = M[piv], M[row]
            pv = M[row][col]
            M[row] = [x / pv for x in M[row]]
            for r in range(m_r):
                if r != row and M[r][col] != 0:
                    fac = M[r][col]
                    M[r] = [M[r][c2] - fac * M[row][c2] for c2 in range(n_c + 1)]
            piv_cols.append(col)
            row += 1
        assert len(piv_cols) == n_c, f"Underdetermined basis: rank {len(piv_cols)} vs {n_c}"
        w_rat = [M[r][n_c] for r in range(n_c)]
        # Clear denominators to pure integers!
        lcm_d = 1
        for x in w_rat:
            lcm_d = math.lcm(lcm_d, x.denominator)
        w_int_nz = [int(x * lcm_d) for x in w_rat]
        g = math.gcd(*[abs(v) for v in w_int_nz])
        w_int_nz = [v // g for v in w_int_nz]
        W_int = {layers[nz[j]]: w_int_nz[j] for j in range(n_c) if w_int_nz[j] != 0}

        # Exact pure-integer verification!
        for a, b in blocks:
            s = sum(w * krawtchouk(nh, k, a) * krawtchouk(nl, l, b) for (k, l), w in W_int.items())
            assert s == 0, f"Orthogonality failed on {(a, b)}: {s}"
        w_tgt = W_int[target]
        assert (w_tgt < 0) if target_sign == -1 else (w_tgt > 0)
        fixed_sum = sum(W_int.get(kl, 0) * val for kl, val in fixed_layers.items())
        free_abs = sum(
            abs(w) * math.comb(nh, k) * math.comb(nl, l)
            for (k, l), w in W_int.items()
            if (k, l) != target and (k, l) not in fixed_layers
        )
        # (-target_sign) * |w_tgt| * L_{6,7} = fixed_sum + free_sum <= fixed_sum + free_abs
        rhs_bound = fixed_sum + free_abs
        denom = abs(w_tgt)
        assert rhs_bound < denom, f"Not strict! {rhs_bound} vs {denom}"
        return {
            "target_sign": target_sign,
            "nnz": len(W_int),
            "W_target": w_tgt,
            "rhs_bound": rhs_bound,
            "denom": denom,
            "strict_margin": denom - rhs_bound,
            "ratio": str(Fraction(rhs_bound, denom)),
            "weights": {f"{k}_{l}": w for (k, l), w in sorted(W_int.items())},
        }

    # target_sign = -1 rules out L_{6,7} = +1 (i.e. F(1^13) = 0);
    # target_sign = +1 rules out L_{6,7} = -1 (i.e. F(1^13) = 1)!
    d_no_F0 = solve_exact_dual(-1)
    d_no_F1 = solve_exact_dual(+1)
    return {"rule_out_F1_eq_0": d_no_F0, "rule_out_F1_eq_1": d_no_F1}


def find_sparse_orbit41_high_walsh() -> dict:
    """Find a SPARSE integer High-Walsh dual vector c_hi for Orbit #41 unique Delta*
    by minimizing L1(c_hi) subject to lhs_fixed - rhs_free >= 1!"""
    cert_path = Path("projects/degree-sensitivity/work/tier7-delta/orbit41_unique_delta_farkas_cert.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    N_full = 1 << 11
    u1 = [int(v) for v in cert["u1"]]
    u3_nz = [([int(x) for x in t], int(v)) for t, v in cert["u3_nonzero"]]

    # Half-cube y_0 = 0 (1024 points)
    half_ys = [y for y in range(N_full) if (y & 1) == 0]
    fixed_mask = np.zeros(1024, dtype=bool)
    fixed_h = np.zeros(1024, dtype=int)
    for idx, y in enumerate(half_ys):
        s = 0
        for j, v in enumerate(u1):
            if v:
                s += -v if ((y >> j) & 1) else v
        for tri, v in u3_nz:
            p = ((y >> tri[0]) ^ (y >> tri[1]) ^ (y >> tri[2])) & 1
            s += -v if p else v
        d = s // 8
        w = y.bit_count()
        req = 1 if d == 1 else (-1 if d == -1 else None)
        req2 = 1 if w in (0, 9, 10) else (-1 if w in (1, 2) else None)
        val = req if req is not None else req2
        if val is not None:
            fixed_mask[idx] = True
            fixed_h[idx] = val

    high_subsets = (
        list(itertools.combinations(range(11), 7))
        + list(itertools.combinations(range(11), 9))
        + list(itertools.combinations(range(11), 11))
    )
    M_hi = len(high_subsets)  # 386
    W_hi = np.empty((1024, M_hi), dtype=np.int8)
    ys_arr = np.array(half_ys, dtype=np.int64)
    for col, S in enumerate(high_subsets):
        p = np.zeros(1024, dtype=np.int64)
        for j in S:
            p ^= (ys_arr >> j) & 1
        W_hi[:, col] = np.where(p, -1, 1)

    # LP: variables [c_pos (386), c_neg (386), t_free (n_free)] >= 0
    # Y = W_hi @ (c_pos - c_neg)
    # Constraints:
    #   -t_free <= Y_free <= t_free
    #   (fixed_h^T W_hi_fix) (c_pos - c_neg) - sum(t_free) >= 1.0
    # Minimize: sum(c_pos + c_neg)  (L1 sparsity on c_hi!)
    free_idxs = np.where(~fixed_mask)[0]
    n_free = len(free_idxs)
    n_vars = 2 * M_hi + n_free
    c_obj = np.zeros(n_vars)
    c_obj[: 2 * M_hi] = 1.0

    # Rows:
    # 1) Y_free - t_free <= 0
    # 2) -Y_free - t_free <= 0
    # 3) -fixed_h^T Y_fix + sum(t_free) <= -1.0
    A_ub = np.zeros((2 * n_free + 1, n_vars), dtype=float)
    b_ub = np.zeros(2 * n_free + 1, dtype=float)
    W_free = W_hi[free_idxs, :].astype(float)
    A_ub[:n_free, :M_hi] = W_free
    A_ub[:n_free, M_hi : 2 * M_hi] = -W_free
    A_ub[:n_free, 2 * M_hi :] = -np.eye(n_free)

    A_ub[n_free : 2 * n_free, :M_hi] = -W_free
    A_ub[n_free : 2 * n_free, M_hi : 2 * M_hi] = W_free
    A_ub[n_free : 2 * n_free, 2 * M_hi :] = -np.eye(n_free)

    fix_vec = (fixed_h[fixed_mask].astype(float) @ W_hi[fixed_mask, :].astype(float))
    A_ub[2 * n_free, :M_hi] = -fix_vec
    A_ub[2 * n_free, M_hi : 2 * M_hi] = fix_vec
    A_ub[2 * n_free, 2 * M_hi :] = 1.0
    b_ub[2 * n_free] = -1.0

    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
    assert res.success, f"Sparse LP failed: {res.message}"
    c_flt = res.x[:M_hi] - res.x[M_hi : 2 * M_hi]
    c_max = float(np.max(np.abs(c_flt)))
    c_norm = c_flt / c_max
    best = None
    for scale in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128, 256, 512, 1024):
        c_int = np.rint(c_norm * scale).astype(np.int64)
        Y = W_hi.astype(np.int64) @ c_int
        lhs = int(fixed_h[fixed_mask] @ Y[fixed_mask])
        rhs = int(np.abs(Y[free_idxs]).sum())
        if lhs > rhs:
            nz = [(list(high_subsets[i]), int(c_int[i])) for i in range(M_hi) if c_int[i] != 0]
            best = {
                "scale": scale,
                "nnz_c_hi": len(nz),
                "lhs_fixed": lhs,
                "rhs_free": rhs,
                "margin": lhs - rhs,
                "max_abs_c": max(abs(v) for _, v in nz),
                "c_hi_nz": nz,
            }
            break
    assert best is not None
    return best


def main() -> None:
    out_dir = Path("projects/degree-sensitivity/work/tier8-audit")
    out_dir.mkdir(parents=True, exist_ok=True)

    d12 = extract_d12_3x6_2x7_integer_duals()
    print("=== [1/2] D=12, w=(3^6, 2^7) Pure-Integer Cleared Duals ===")
    print(json.dumps(d12, indent=2))

    sp = find_sparse_orbit41_high_walsh()
    print("\n=== [2/2] Orbit #41 Sparse High-Walsh Certificate ===")
    print(f"nnz_c_hi={sp['nnz_c_hi']} (down from 382!), scale={sp['scale']}, "
          f"lhs={sp['lhs_fixed']} > rhs={sp['rhs_free']} (margin=+{sp['margin']}), max|c|={sp['max_abs_c']}")

    (out_dir / "tier8_lean_certs.json").write_text(
        json.dumps({"d12_3x6_2x7": d12, "orbit41_sparse_high_walsh": sp}, indent=2),
        encoding="utf-8",
        newline="\n",
    )
    print(f"Saved to {out_dir / 'tier8_lean_certs.json'}")


if __name__ == "__main__":
    main()
