#!/usr/bin/env python3
"""Tier-9 P0 Exact Attack on D=8 Remaining Base Profiles P1 and P2 on {0, 1}^8:
1. Assert-verified convex Walsh-slack LP check for P1 (R<=2) and P2 (R<=6).
2. Exact pure-integer unary-thermometer OPB export for P1 (R<=2) and P2 (R<=6)
   for RoundingSat + VeriPB 3.0.2 certification on MLDA!
   - For P1 (R<=2): z_m in {a-1, a, a+1, a+2}, r_m = 2*((1 - u0) + u2), sum ((1-u0)+u2) <= 1.
   - For P2 (R<=6): z_m in {a-2..a+3}, r_m = 2*(2(1-u0) + (1-u1) + u3 + 2 u4), sum <= 3.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier9-d8"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def slack_tangents(a: int, k_range: range = range(-6, 7)) -> list[tuple[int, int]]:
    """Exact supporting lines of r(z) = (z - a)(z - a - 1) on integers z.
    Secant through (k, r(k)) and (k+1, r(k+1)) has slope 2*(k - a),
    intercept -(k - a)*(k + a + 1), matching r(z) at z in {k, k+1} and <= r(z) for all integers z.
    """
    tangs: list[tuple[int, int]] = []
    for k in k_range:
        sl = 2 * (k - a)
        co = -(k - a) * (k + a + 1)
        for z in range(-8, 9):
            assert sl * z + co <= (z - a) * (z - a - 1), (a, k, z, sl, co)
        assert sl * k + co == (k - a) * (k - a - 1)
        assert sl * (k + 1) + co == (k + 1 - a) * (k - a)
        if sl != 0 or co != 0:
            tangs.append((sl, co))
    return tangs


def run_walsh_slack_lp(
    S_prof: list[int], a_by_deg: dict[int, int], z0: int, n_w7_ones: int
) -> dict[str, Any]:
    N = 256
    masks_le4 = [m for m in range(N) if m.bit_count() <= 4]
    nZ = len(masks_le4)
    nVar = N + 2 * nZ
    eq_rows, eq_rhs = [], []
    for A in range(N):
        if A.bit_count() >= 5:
            r = np.zeros(nVar)
            for x in range(N):
                r[x] = 1.0 if (A & x).bit_count() % 2 == 0 else -1.0
            eq_rows.append(r)
            eq_rhs.append(0.0)
    for j, m in enumerate(masks_le4):
        r = np.zeros(nVar)
        for x in range(N):
            r[x] = 2.0 if (m & x).bit_count() % 2 == 0 else -2.0
        r[N + j] = 32.0
        eq_rows.append(r)
        eq_rhs.append(256.0 if m == 0 else 0.0)
    for k in range(3, 7):
        r = np.zeros(nVar)
        for x in range(N):
            if x.bit_count() == k:
                r[x] = 1.0
        eq_rows.append(r)
        eq_rhs.append(float(S_prof[k]))

    ub_rows, ub_rhs = [], []
    for j, m in enumerate(masks_le4):
        c = m.bit_count()
        if c == 0:
            continue
        for sl, co in slack_tangents(a_by_deg[c]):
            row = np.zeros(nVar)
            row[N + j] = float(sl)
            row[N + nZ + j] = -1.0
            ub_rows.append(row)
            ub_rhs.append(float(-co))

    lb = np.concatenate([np.zeros(N), np.full(nZ, -8.0), np.zeros(nZ)])
    ub = np.concatenate([np.ones(N), np.full(nZ, 8.0), np.full(nZ, 16.0)])
    lb[0] = 0.0
    ub[0] = 0.0
    for x in range(N):
        w = x.bit_count()
        if w in (1, 2):
            lb[x] = 1.0
            ub[x] = 1.0
        elif w == 8:
            lb[x] = float(S_prof[8])
            ub[x] = float(S_prof[8])
    for i in range(8):
        v = 1.0 if i < n_w7_ones else 0.0
        lb[255 ^ (1 << i)] = v
        ub[255 ^ (1 << i)] = v
    lb[N] = float(z0)
    ub[N] = float(z0)

    c_r = np.zeros(nVar)
    c_r[N + nZ :] = 1.0
    res = linprog(
        c=c_r,
        A_ub=np.array(ub_rows),
        b_ub=np.array(ub_rhs),
        A_eq=np.array(eq_rows),
        b_eq=np.array(eq_rhs),
        bounds=list(zip(lb, ub)),
        method="highs",
    )
    return {
        "lp_feasible": bool(res.success),
        "lp_min_R": round(float(res.fun), 6) if res.success else None,
    }


def export_profile_opb(
    out_path: Path,
    S_prof: list[int],
    a_by_deg: dict[int, int],
    z0: int,
    R_budget: int,
    n_w7_ones: int,
) -> dict[str, Any]:
    """Export an exact pure-integer OPB file for an 8-var degree-4 Boolean profile with slack budget R_budget in {2, 6}."""
    assert R_budget in (2, 6)
    N = 256
    masks_le4 = [m for m in range(N) if m.bit_count() <= 4]  # 163
    # Variable numbering (1-based):
    #   f[x] = x + 1  (1..256)
    #   for each nonzero mask j in 1..162:
    #     if R_budget == 2: 3 thermometer bits u0, u1, u2 (z = (a-1) + u0 + u1 + u2)
    #     if R_budget == 6: 5 thermometer bits u0..u4     (z = (a-2) + u0 + u1 + u2 + u3 + u4)
    n_bits = 3 if R_budget == 2 else 5
    offset_a = 1 if R_budget == 2 else 2
    u_var: dict[int, list[int]] = {}
    nxt = N + 1
    for j, m in enumerate(masks_le4):
        if m == 0:
            continue
        u_var[j] = list(range(nxt, nxt + n_bits))
        nxt += n_bits
    n_vars = nxt - 1

    lines: list[str] = []

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        s = " ".join(f"{'+' if c >= 0 else ''}{c} x{v}" for c, v in terms if c != 0)
        lines.append(f"{s} >= {rhs} ;")

    def add_eq(terms: list[tuple[int, int]], rhs: int) -> None:
        s = " ".join(f"{'+' if c >= 0 else ''}{c} x{v}" for c, v in terms if c != 0)
        lines.append(f"{s} = {rhs} ;")

    # 1. Fixed f values at k=0, 1, 2, 7 (WLOG symmetry break), 8
    add_eq([(1, 1)], 0)
    for x in range(N):
        w = x.bit_count()
        if w in (1, 2):
            add_eq([(1, x + 1)], 1)
        elif w == 8:
            add_eq([(1, x + 1)], S_prof[8])
    for i in range(8):
        x = 255 ^ (1 << i)
        add_eq([(1, x + 1)], 1 if i < n_w7_ones else 0)

    # 2. Exact layer counts k = 3..6
    for k in range(3, 7):
        add_eq([(1, x + 1) for x in range(N) if x.bit_count() == k], S_prof[k])

    # 3. Degree <= 4: sum_x chi_A(x) f(x) = 0 for all |A| >= 5
    for A in range(N):
        if A.bit_count() >= 5:
            terms = [
                (1 if (A & x).bit_count() % 2 == 0 else -1, x + 1) for x in range(N)
            ]
            add_eq(terms, 0)

    # 4. z_0 fixed: 2 sum_x f(x) + 32 z_0 = 256 => sum_x f(x) = 128 - 16 z_0
    add_eq([(1, x + 1) for x in range(N)], 128 - 16 * z0)

    # 5. For each nonzero mask m with |m| <= 4:
    #    sum_x chi_m(x) f(x) + 16 * z_m = 0
    #    z_m = (a - offset_a) + sum_t u_t
    #    => sum_x chi_m(x) f(x) + 16 * sum_t u_t = -16 * (a - offset_a)
    for j, m in enumerate(masks_le4):
        if m == 0:
            continue
        a = a_by_deg[m.bit_count()]
        uv = u_var[j]
        # Thermometer monotonicity: u_0 >= u_1 >= ...
        for t in range(n_bits - 1):
            add_ge([(1, uv[t]), (-1, uv[t + 1])], 0)
        # Walsh identity
        terms = [(1 if (m & x).bit_count() % 2 == 0 else -1, x + 1) for x in range(N)]
        terms.extend([(16, v) for v in uv])
        add_eq(terms, -16 * (a - offset_a))

    # 6. Exact linear slack budget!
    #    Verify on all thermometer states before writing!
    if R_budget == 2:
        # r_m / 2 = (1 - u0) + u2 => sum_m ((1 - u0) + u2) <= 1
        # <=> sum_m (u0 - u2) >= n_nonzero - 1
        for u0, u1, u2 in [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]:
            z_off = -1 + u0 + u1 + u2
            assert 2 * ((1 - u0) + u2) == z_off * (z_off - 1)
        terms = []
        for j in u_var:
            uv = u_var[j]
            terms.append((1, uv[0]))
            terms.append((-1, uv[2]))
        add_ge(terms, len(u_var) - 1)
    else:
        # r_m / 2 = 2*(1 - u0) + (1 - u1) + u3 + 2*u4 <= 3
        # <=> sum_m (2*u0 + u1 - u3 - 2*u4) >= 3 * n_nonzero - 3
        for bits in [
            (0, 0, 0, 0, 0),
            (1, 0, 0, 0, 0),
            (1, 1, 0, 0, 0),
            (1, 1, 1, 0, 0),
            (1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1),
        ]:
            u0, u1, u2, u3, u4 = bits
            z_off = -2 + sum(bits)
            assert 2 * (2 * (1 - u0) + (1 - u1) + u3 + 2 * u4) == z_off * (z_off - 1)
        terms = []
        for j in u_var:
            uv = u_var[j]
            terms.extend([(2, uv[0]), (1, uv[1]), (-1, uv[3]), (-2, uv[4])])
        add_ge(terms, 3 * len(u_var) - 3)

    n_eq = sum(1 for ln in lines if " = " in ln)
    header = (
        f"* #variable= {n_vars} #constraint= {len(lines)} #equal= {n_eq} intsize= 32\n"
    )
    out_path.write_text(
        header + "\n".join(lines) + "\n", encoding="utf-8", newline="\n"
    )
    return {
        "path": str(out_path),
        "n_vars": n_vars,
        "n_constraints": len(lines),
        "R_budget": R_budget,
    }


def main() -> None:
    S_p1 = [0, 8, 28, 33, 13, 2, 6, 5, 1]
    a_p1 = {1: -2, 2: -1, 3: 0, 4: 0}
    S_p2 = [0, 8, 28, 34, 16, 4, 4, 2, 0]
    a_p2 = {1: -2, 2: -1, 3: 0, 4: 0}

    p1_lp = run_walsh_slack_lp(S_p1, a_p1, z0=2, n_w7_ones=5)
    p2_lp = run_walsh_slack_lp(S_p2, a_p2, z0=2, n_w7_ones=2)
    print("P1 Walsh-slack LP (verified tangents):", p1_lp)
    print("P2 Walsh-slack LP (verified tangents):", p2_lp)

    p1_opb = export_profile_opb(
        OUT_DIR / "p1_exact_r2.opb", S_p1, a_p1, z0=2, R_budget=2, n_w7_ones=5
    )
    p2_opb = export_profile_opb(
        OUT_DIR / "p2_exact_r6.opb", S_p2, a_p2, z0=2, R_budget=6, n_w7_ones=2
    )
    print("Exported OPB:", p1_opb, p2_opb)

    (OUT_DIR / "tier9_p1_p2_opb_meta.json").write_text(
        json.dumps(
            {"P1_lp": p1_lp, "P2_lp": p2_lp, "P1_opb": p1_opb, "P2_opb": p2_opb},
            indent=2,
        ),
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
