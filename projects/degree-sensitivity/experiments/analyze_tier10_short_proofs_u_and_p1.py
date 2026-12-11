"""
Fast (<10s) proof discovery for BOTH:
  1. U = (1, 8, 16, 9, 1, 10, 14, 5, 0) -- inspect HiGHS root cuts, 2-adic / mod-2 / subcube obstructions!
  2. P1 = (0, 8, 28, 33, 13, 2, 6, 5, 1) -- inspect WHY all 5 zero-slack S_5 x S_3 profiles fail z_int(+box_h)!
"""
from __future__ import annotations

import json
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "work" / "tier10-d8"


def inspect_u_fast():
    print("=== 1. FAST U OBSTRUCTION DIAGNOSTICS ===", flush=True)
    # Build Mobius rows for |T| >= 5
    mob_T = [T for k in range(5, 9) for T in combinations(range(8), k)]
    A_mob = np.zeros((len(mob_T), 256), dtype=float)
    for r, T in enumerate(mob_T):
        tmask = sum(1 << i for i in T)
        tlen = len(T)
        for x in range(256):
            if (x & ~tmask) == 0:
                A_mob[r, x] = -1.0 if ((tlen - x.bit_count()) % 2) else 1.0

    # U full fixed: w0=1, w1=1, w4=(1 at 0x0F, 0 else), w8=0
    w4_fixed = {x: (1 if x == 0x0F else 0) for x in range(256) if x.bit_count() == 4}
    w1_fixed = {1 << i: 1 for i in range(8)}

    # Check HiGHS verbose on u_exact_full to see EXACTLY what presolve/cuts refutes it!
    U_layers = [1, 8, 16, 9, 1, 10, 14, 5, 0]
    layer_rows = []
    layer_rhs = []
    for k in (2, 3, 5, 6, 7):
        row = np.zeros(256)
        for x in range(256):
            if x.bit_count() == k:
                row[x] = 1.0
        layer_rows.append(row)
        layer_rhs.append(float(U_layers[k]))

    A_full = np.vstack([A_mob, np.array(layer_rows)])
    b_full = np.concatenate([np.zeros(len(mob_T)), np.array(layer_rhs)])
    lb = np.zeros(256)
    ub = np.ones(256)
    for x, v in {0: 1, 255: 0, **w1_fixed, **w4_fixed}.items():
        lb[x] = v
        ub[x] = v

    print("\n--- HiGHS verbose on u_exact_full (presolve=off to see pure cuts!) ---", flush=True)
    res = milp(
        c=np.zeros(256),
        integrality=np.ones(256),
        bounds=Bounds(lb, ub),
        constraints=[LinearConstraint(A_full, b_full, b_full)],
        options={"disp": True, "presolve": False, "time_limit": 5.0},
    )
    print(f"u_exact_full (presolve=off): status={res.status} msg={res.message}", flush=True)

    # Check 4-variable / 5-variable / 6-variable / 7-variable subcube projections!
    # Wait: in U, f(x) is deg<=4 on {0,1}^8, so g(x) = 1 - f(x) has:
    #   g(0)=0, g(e_i)=0, g(w4)=1 except g(0x0F)=0, g(11111111)=1!
    # WAIT A SECOND! Check g restricted to the 6-subcube x_0=0, x_1=0 (fixing TWO bits of L to 0):
    # On that 6-subcube, L is NOT contained in it, so EVERY weight-4 point has g(x)=1,
    # g(0)=0, g(e_i)=0 for all 6 coordinates!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # DOES THERE EXIST A DEGREE <= 4 BOOLEAN FUNCTION g ON {0,1}^6 (OR {0,1}^7)
    # WITH g(0)=0, g(e_i)=0 (all weight 1), AND g(x)=1 FOR ALL WEIGHT 4?!
    for n in (5, 6, 7):
        N = 1 << n
        mob_n = [T for k in range(5, n + 1) for T in combinations(range(n), k)]
        An = np.zeros((len(mob_n), N), dtype=float)
        for r, T in enumerate(mob_n):
            tmask = sum(1 << i for i in T)
            tlen = len(T)
            for x in range(N):
                if (x & ~tmask) == 0:
                    An[r, x] = -1.0 if ((tlen - x.bit_count()) % 2) else 1.0
        lbn = np.zeros(N)
        ubn = np.ones(N)
        for x in range(N):
            w = x.bit_count()
            if w == 0 or w == 1:
                lbn[x] = ubn[x] = 0.0
            elif w == 4:
                lbn[x] = ubn[x] = 1.0
        res_n = milp(
            c=np.zeros(N),
            integrality=np.ones(N),
            bounds=Bounds(lbn, ubn),
            constraints=[LinearConstraint(An, np.zeros(len(mob_n)), np.zeros(len(mob_n)))],
            options={"time_limit": 5.0},
        )
        # Also WITHOUT g(0)=0!
        lbn2 = lbn.copy()
        ubn2 = ubn.copy()
        lbn2[0] = 0.0
        ubn2[0] = 1.0
        res_n2 = milp(
            c=np.zeros(N),
            integrality=np.ones(N),
            bounds=Bounds(lbn2, ubn2),
            constraints=[LinearConstraint(An, np.zeros(len(mob_n)), np.zeros(len(mob_n)))],
            options={"time_limit": 5.0},
        )
        # Also LP only!
        res_lp = linprog(np.zeros(N), A_eq=An, b_eq=np.zeros(len(mob_n)), bounds=list(zip(lbn, ubn)), method="highs")
        print(
            f"  Subcube n={n} (g(w1)=0, g(w4)=1): "
            f"with g(0)=0 -> {'FEAS' if res_n.success else 'INFEAS'} (status={res_n.status}) | "
            f"no g(0) -> {'FEAS' if res_n2.success else 'INFEAS'} (status={res_n2.status}) | "
            f"LP(with g(0)=0) -> {'FEAS' if res_lp.success else 'INFEAS'}",
            flush=True,
        )


def inspect_p1_fast():
    print("\n=== 2. FAST P1 ZERO-SLACK OBSTRUCTION DIAGNOSTICS ===", flush=True)
    data = json.loads((WORK / "tier10_u_opb_and_p1_zeroslack.json").read_text())
    profiles = data["p1_zero_slack"]["profiles"]

    # Remember for P1: S_0=0, S_1=8, S_2=28, S_7(L)=5, S_7(R)=0, S_8=1!
    # Wait: what is the 6-subcube or 7-subcube or 5-subcube obstruction of P1?
    # First check: for each of the 5 zero-slack profiles, what is the exact degree-4 2-adic / Walsh / subcube obstruction?
    # Let's check for EACH profile:
    # (a) Does ANY subset of 6 or 7 variables fail? No, first check in the z_T model:
    #     Which constraints are needed for z_int to be INFEAS?
    #     Try: ONLY fixed_h (no box_h on unfixed x) + z_T in {lo, hi} + block sums!
    subsets = []
    for k in range(5):
        for T in combinations(range(8), k):
            u = sum(1 for i in T if i < 5)
            v = len(T) - u
            subsets.append((T, u, v))
    n_T = len(subsets)

    chi = np.zeros((256, n_T), dtype=np.int64)
    for x in range(256):
        for j, (T, _, _) in enumerate(subsets):
            p = 0
            for i in T:
                p ^= (x >> i) & 1
            chi[x, j] = -1 if p else 1

    fixed_h = {}
    for x in range(256):
        w = x.bit_count()
        if w == 0:
            fixed_h[x] = 1
        elif w in (1, 2, 8):
            fixed_h[x] = -1
        elif w == 7:
            missing = (255 ^ x).bit_length() - 1
            fixed_h[x] = -1 if missing < 5 else 1

    for prof in profiles:
        idx = prof["profile_idx"]
        blocks = prof["blocks"]
        lb = np.array([min(blocks[f"{u},{v}"]["vals"]) for _, u, v in subsets], dtype=float)
        ub = np.array([max(blocks[f"{u},{v}"]["vals"]) for _, u, v in subsets], dtype=float)

        A_eq_rows = [chi[x].astype(float) for x in sorted(fixed_h)]
        b_eq_vals = [float(8 * fixed_h[x]) for x in sorted(fixed_h)]
        for key, b in sorted(blocks.items()):
            u, v = map(int, key.split(","))
            row = np.array([1.0 if (uu == u and vv == v) else 0.0 for _, uu, vv in subsets])
            A_eq_rows.append(row)
            b_eq_vals.append(float(b["A"]))

        res_eq_int = milp(
            c=np.zeros(n_T),
            integrality=np.ones(n_T),
            bounds=Bounds(lb, ub),
            constraints=[LinearConstraint(np.array(A_eq_rows), np.array(b_eq_vals), np.array(b_eq_vals))],
            options={"time_limit": 5.0},
        )
        # Also test ONLY the 2-adic parity equations sum_{j notin T} z_{T U {j}} == z_T (mod 2)
        # Wait: even simpler! Test ONLY even-degree Walsh equations!
        # Remember for every i in L: sum_{T ni i, |T| even} z_T = 4, sum_{T ni i, |T| odd} z_T = 4
        # For every r in R: sum_{T ni r, |T| even} z_T = 0, sum_{T ni r, |T| odd} z_T = 8
        # And for EVERY pair {a, b}: sum_{T >= {a, b}} z_T = 4!
        # Let's test if EVEN-DEGREE z_T alone or ODD-DEGREE z_T alone is ALREADY infeasible!
        even_idx = [j for j, (T, _, _) in enumerate(subsets) if len(T) % 2 == 0]

        # Even-only equations from fixed_h:
        # h(0) = 1, h(1^8) = -1 -> sum_even z_T = 0, sum_odd z_T = 8!
        # Wait: h(e_i) = -1, h(1^8 - e_i) = -1 (i in L) or +1 (r in R)
        # -> for i in L: sum_{T ni i, even} z_T = 4; for r in R: sum_{T ni r, even} z_T = 0!
        # -> for i in L: sum_{T ni i, odd} z_T = 4; for r in R: sum_{T ni r, odd} z_T = 8!
        # Let's check even_only feasibility and odd_only feasibility!
        ev_rows, ev_rhs = [], []
        # block sums for even blocks
        for key, b in sorted(blocks.items()):
            u, v = map(int, key.split(","))
            if (u + v) % 2 == 0:
                ev_rows.append([1.0 if (uu == u and vv == v) else 0.0 for j, (_, uu, vv) in enumerate(subsets) if j in even_idx])
                ev_rhs.append(float(b["A"]))
        for coord in range(8):
            ev_rows.append([1.0 if coord in subsets[j][0] else 0.0 for j in even_idx])
            ev_rhs.append(4.0 if coord < 5 else 0.0)
        res_ev = milp(
            c=np.zeros(len(even_idx)),
            integrality=np.ones(len(even_idx)),
            bounds=Bounds(lb[even_idx], ub[even_idx]),
            constraints=[LinearConstraint(np.array(ev_rows), np.array(ev_rhs), np.array(ev_rhs))],
            options={"time_limit": 5.0},
        )
        print(
            f"P1 Profile #{idx}: z_int(eq_only)={'FEAS' if res_eq_int.success else 'INFEAS'} (st={res_eq_int.status}) | "
            f"even_only={'FEAS' if res_ev.success else 'INFEAS'} (st={res_ev.status})",
            flush=True,
        )


if __name__ == "__main__":
    inspect_u_fast()
    inspect_p1_fast()
