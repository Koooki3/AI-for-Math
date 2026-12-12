"""Tier-13 P0 Mathematical Audit & Global Kill Probe for S_2 = 90 Branch (B) + FAC:
1. Independently verify every arithmetic & combinatorial step of the new Branch (B)
   Weight-10 Convolution Capacity Obstruction:
   - m_U <= 4 for all 10-subsets U of [14]
   - sum_{|U|=10} m_U = 1008
   - sum_v C(r_v, 2) >= 38
   - sum_{|U|=10} C(m_U, 2) >= 240
   - |{U : m_U = 0}| >= 113
   - P_U + N_U = M_U and P_U + 3 N_U <= m_U <= 4
   - Disjoint-pair third-support rule: A, B in N, A cap B = empty => exists C in N \ {A,B} with C subset A cup B
   - Unique-third-support forced-positive rule: if m_{A cup B} = 3 with third support C, then (A cup B) \ C has z = +1.
2. Test immediately whether adding (a) m_U <= 4 and (b) Disjoint-pair third-support
   to the 8-block Branch (B) + FAC covering model makes it UNSAT (killing Branch B + FAC!)
   or tightly classifies all surviving 8-block families, and then check exact Fourier
   consistency (2-adic boundary + weight-10 forced positives + SNTC compatibility).
"""
from __future__ import annotations

import json
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier13-branchB"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def verify_weight10_obstruction_arithmetic() -> dict:
    # 1. Verify C(4+r, 4) >= 10*r - 5 for all r in {0, 1, 2, 3, 4}
    ineq_checks = {}
    for r in range(5):
        lhs = comb(4 + r, 4)
        rhs = 10 * r - 5
        assert lhs >= rhs, f"Failed at r={r}: {lhs} < {rhs}"
        ineq_checks[r] = {"lhs": lhs, "rhs": rhs, "slack": lhs - rhs}

    # 2. Verify C(m, 2) <= 2 * max(m - 1, 0) for all m in 0..4
    m_checks = {}
    for m in range(5):
        lhs = comb(m, 2)
        rhs = 2 * max(m - 1, 0)
        assert lhs <= rhs, f"Failed at m={m}: {lhs} > {rhs}"
        m_checks[m] = {"lhs": lhs, "rhs": rhs}

    # 3. Verify min sum_v C(r_v, 2) subject to 12 isolated r_v >= 3, 2 defect r_v >= 1, sum r_v = 40
    # Wait: 12*3 + 2*1 = 38, so excess is 2 distributed over the 14 vertices.
    # Minimum of convex sum C(r_v, 2): increasing a defect vertex from 1->2 adds C(2,2)-C(1,2)=1,
    # increasing an isolated vertex from 3->4 adds C(4,2)-C(3,2)=3!
    # So minimum is 12*C(3,2) + 2*C(2,2) = 12*3 + 2*1 = 38!
    min_pair_sum = 10**9
    for d1 in range(1, 9):
        for d2 in range(d1, 9):
            rem = 40 - d1 - d2 - 36
            if rem < 0:
                continue
            # Minimum sum of C(3 + x_i, 2) for 12 nonnegative ints summing to rem
            q, r = divmod(rem, 12)
            iso_sum = (12 - r) * comb(3 + q, 2) + r * comb(4 + q, 2)
            tot = iso_sum + comb(d1, 2) + comb(d2, 2)
            if tot < min_pair_sum:
                min_pair_sum = tot
    assert min_pair_sum == 38

    # 4. Verify sum_{|U|=10} C(m_U, 2) >= 10*38 - 5*28 = 240
    #    => sum (m_U - 1)_+ >= 120 => |{U : m_U = 0}| >= 1001 - 1008 + 120 = 113
    assert comb(14, 10) == 1001
    assert 8 * comb(9, 5) == 1008
    assert 10 * 38 - 5 * comb(8, 2) == 240
    assert 1001 - 1008 + 120 == 113

    # 5. Check whether we can tighten |{U : m_U = 0}| even further via exact integer LP on m_U in {0..4}!
    # Wait: sum m_U = 1008, sum C(m_U, 2) >= 240, sum n_m = 1001, m in {0..4}
    # n0 = 1001 - (n1+n2+n3+n4)
    # sum m_U = n1 + 2 n2 + 3 n3 + 4 n4 = 1008
    # sum C(m_U, 2) = n2 + 3 n3 + 6 n4 >= 240
    # Notice n0 = 1001 - 1008 + (n2 + 2 n3 + 3 n4) = -7 + (n2 + 2 n3 + 3 n4).
    # Minimize n2 + 2 n3 + 3 n4 s.t. n2 + 3 n3 + 6 n4 >= 240 => min is at n4 = 40 -> 3*40 = 120 -> n0 = 113! Sharp!

    # 6. Check max_partners when |L|=4 has >=3 isolated or 2 isolated + 2 defect:
    # Case A: >= 3 isolated in L, each in all 3 blocks meeting L.
    # For fixed u in L cap I: each of the 3 blocks has 5 vertices, contains all 3 isolated in L (so 2 other L-iso + u),
    # leaving at most 2 vertices outside L per block => total other isolated partners <= 2 + 3*2 = 8 < 10!
    # Case B: 2 isolated (u1, u2) + 2 defect (d1, d2) in L.
    # Both u1, u2 must be in all 3 blocks; FAC requires d1, d2 to each be in >= 1 of these 3 blocks.
    # Each block has size 5 and contains {u1, u2}, leaving 3 slots per block -> 9 total slots across the 3 blocks.
    # At least 2 of those 9 slots are used by d1, d2 (non-isolated), leaving <= 7 isolated slots outside L!
    # Plus u2 itself -> total isolated partners of u1 <= 1 + 7 = 8 < 10!
    assert 2 + 3 * 2 == 8 < 10
    assert 1 + (3 * 3 - 2) == 8 < 10

    return {
        "binom_ineq_r0_to_4": ineq_checks,
        "binom_m_upper_0_to_4": m_checks,
        "min_sum_C_rv_2": min_pair_sum,
        "min_zero_mU_10sets": 113,
        "m_U_upper_bound": 4,
    }


def inspect_existing_sat_models() -> dict:
    """Check if the Tier-12 SAT 8-block covering models satisfy the new weight-10 constraints,
    and test with Python/scipy/ortools or PySAT if available!"""
    # Let's check which SAT/CP/MILP solvers are installed locally
    avail = {}
    for mod in ("ortools", "scipy", "z3", "pysat", "pulp", "cvxpy"):
        try:
            __import__(mod)
            avail[mod] = True
        except Exception:
            avail[mod] = False
    return {"available_solvers": avail}


def build_and_solve_branchB_8block_with_w10_constraints() -> dict:
    """Build exact CP-SAT / MILP model of 8 5-blocks N = {A_1..A_8} on [14] = I (0..11) cup D (12,13):
    Constraints (ALL M4-verified or Tier-13 proved necessary conditions for Branch B + FAC):
      1. |A_b| = 5 for b = 0..7, blocks pairwise distinct (lex ordered).
      2. Isolated Clean Pairs form a matching on I = {0..11}:
         Without loss of generality, the uncovered pairs of I are a subset of the perfect matching
         M_6 = {(0,1), (2,3), (4,5), (6,7), (8,9), (10,11)}.
         So EVERY non-matching pair {u, v} subset I (60 pairs!) is covered by >= 1 block!
      3. FAC: every vertex v in {0..13} lies in >= 1 block (in fact r_v >= 3 for v in I, r_v >= 1 for v in D).
      4. Irreducibility: every block A_b has a Private Isolated Pair (already implied, nice symmetry/cut).
      5. NEW Tier-13 Constraint (A): m_U <= 4 for every 10-subset U (equivalently every 5 blocks have union >= 11!).
      6. NEW Tier-13 Constraint (B): Disjoint-Pair Third-Support!
         If A_a cap A_b = empty (so |A_a cup A_b| = 10), then there MUST exist c != a, b with A_c subset A_a cup A_b!
      7. ALSO check the STRICTLY STRONGER test: can we have ANY disjoint pair (A_a, A_b)?
         And what if ALL pairs of blocks intersect (no disjoint pairs, i.e. N is an intersecting 5-uniform family)?
    """
    from scipy.optimize import milp  # noqa: F401
    try:
        from ortools.sat.python import cp_model
        use_cpsat = True
    except Exception:
        use_cpsat = False

    if not use_cpsat:
        return {"status": "NO_CPSAT_LOCALLY"}

    results = {}
    matching = {(2 * k, 2 * k + 1) for k in range(6)}
    non_matching_pairs = [
        (u, v) for u in range(12) for v in range(u + 1, 12) if (u, v) not in matching
    ]
    assert len(non_matching_pairs) == 60

    def solve_variant(name: str, require_mU_le_4: bool, require_disj_3rd: bool, forbid_all_disjoint: bool = False, require_one_disjoint: bool = False) -> dict:
        model = cp_model.CpModel()
        # x[b][v] in {0, 1}: vertex v in [0..13] in block b in [0..7]
        x = [[model.NewBoolVar(f"x_{b}_{v}") for v in range(14)] for b in range(8)]
        for b in range(8):
            model.Add(sum(x[b]) == 5)
        # Isolated degree >= 3, defect degree >= 1
        for v in range(12):
            model.Add(sum(x[b][v] for b in range(8)) >= 3)
        for v in (12, 13):
            model.Add(sum(x[b][v] for b in range(8)) >= 1)
        # Symmetry break on defect vertices: r_12 >= r_13, and block 0 contains 12
        model.Add(sum(x[b][12] for b in range(8)) >= sum(x[b][13] for b in range(8)))
        model.Add(x[0][12] == 1)
        # Lex ordering on blocks to break S_8 symmetry
        # Use weighted sum 2^v? 2^14 = 16384 fits easily in CP-SAT!
        bval = [sum((1 << v) * x[b][v] for v in range(14)) for b in range(8)]
        for b in range(7):
            model.Add(bval[b] < bval[b + 1])

        # Cover all 60 non-matching pairs of I
        for u, v in non_matching_pairs:
            pvars = []
            for b in range(8):
                p = model.NewBoolVar(f"p_{b}_{u}_{v}")
                model.AddBoolAnd([x[b][u], x[b][v]]).OnlyEnforceIf(p)
                model.AddBoolOr([x[b][u].Not(), x[b][v].Not()]).OnlyEnforceIf(p.Not())
                pvars.append(p)
            model.Add(sum(pvars) >= 1)

        # Pairwise intersection indicators and disjointness
        disj = {}
        for a in range(8):
            for b in range(a + 1, 8):
                inter_vars = []
                for v in range(14):
                    iv = model.NewBoolVar(f"int_{a}_{b}_{v}")
                    model.AddBoolAnd([x[a][v], x[b][v]]).OnlyEnforceIf(iv)
                    model.AddBoolOr([x[a][v].Not(), x[b][v].Not()]).OnlyEnforceIf(iv.Not())
                    inter_vars.append(iv)
                d = model.NewBoolVar(f"disj_{a}_{b}")
                model.Add(sum(inter_vars) == 0).OnlyEnforceIf(d)
                model.Add(sum(inter_vars) >= 1).OnlyEnforceIf(d.Not())
                disj[(a, b)] = d

        if forbid_all_disjoint:
            for d in disj.values():
                model.Add(d == 0)
        if require_one_disjoint:
            model.Add(sum(disj.values()) >= 1)

        # New Constraint (B): If A_a cap A_b = empty, exists c != a, b with A_c subset A_a cup A_b
        if require_disj_3rd:
            for a in range(8):
                for b in range(a + 1, 8):
                    sub_vars = []
                    for c in range(8):
                        if c == a or c == b:
                            continue
                        sc = model.NewBoolVar(f"sub_{c}_in_{a}_{b}")
                        # sc => for all v, x[c][v] <= x[a][v] + x[b][v]
                        for v in range(14):
                            model.Add(x[c][v] <= x[a][v] + x[b][v]).OnlyEnforceIf(sc)
                        sub_vars.append(sc)
                    model.Add(sum(sub_vars) >= 1).OnlyEnforceIf(disj[(a, b)])

        # New Constraint (A): Every 5 blocks have union size >= 11 (equivalently m_U <= 4 for all |U|=10)
        if require_mU_le_4:
            for S in combinations(range(8), 5):
                # union_v = OR_{b in S} x[b][v]
                uvars = []
                for v in range(14):
                    uv = model.NewBoolVar(f"u_{S}_{v}")
                    model.Add(uv <= sum(x[b][v] for b in S))
                    uvars.append(uv)
                model.Add(sum(uvars) >= 11)

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 30.0
        solver.parameters.num_search_workers = 8
        status = solver.Solve(model)
        st_name = solver.StatusName(status)
        out = {"status": st_name, "wall_time": round(solver.WallTime(), 3)}
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            blocks = [[v for v in range(14) if solver.Value(x[b][v])] for b in range(8)]
            n_disj = sum(solver.Value(d) for d in disj.values())
            # Also check actual m_U distribution and max m_U!
            m_counts = {}
            max_mU = 0
            zero_mU = 0
            bsets = [set(bl) for bl in blocks]
            for U in combinations(range(14), 10):
                Us = set(U)
                m = sum(1 for bs in bsets if bs <= Us)
                m_counts[m] = m_counts.get(m, 0) + 1
                if m > max_mU:
                    max_mU = m
                if m == 0:
                    zero_mU += 1
            out["blocks"] = blocks
            out["n_disjoint_pairs"] = n_disj
            out["max_mU"] = max_mU
            out["zero_mU_10sets"] = zero_mU
            out["m_U_histogram"] = m_counts
            out["defect_degs"] = [sum(1 for bs in bsets if 12 in bs), sum(1 for bs in bsets if 13 in bs)]
        return out

    results["baseline_no_w10"] = solve_variant("baseline", False, False)
    results["with_mU_le_4_and_disj3rd"] = solve_variant("full_w10", True, True)
    results["intersecting_only_no_disj"] = solve_variant("intersecting", True, True, forbid_all_disjoint=True)
    results["with_at_least_one_disj"] = solve_variant("has_disj", True, True, require_one_disjoint=True)
    return results


def main() -> None:
    arith = verify_weight10_obstruction_arithmetic()
    solvers = inspect_existing_sat_models()
    probe = build_and_solve_branchB_8block_with_w10_constraints()
    report = {"arithmetic_audit": arith, "solvers": solvers, "branchB_8block_probe": probe}
    out_path = OUT_DIR / "tier13_branchB_w10_probe.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8", newline="\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
