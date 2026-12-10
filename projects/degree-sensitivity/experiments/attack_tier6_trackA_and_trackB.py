"""Tier-6 Track A (4-Component Walsh Booleanity + Isolated-Vertex Derivative Symmetry)
and Track B (Coupled-Slice Weighted Granular Parseval on Remaining 4 Candidates + (3^5, 2^9)).
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def verify_4component_walsh_booleanity() -> dict:
    """Exhaustively verify the 16-truth-table 4-component decomposition
    h = A + chi_i B + chi_j C + chi_i chi_j D for (h00, h10, h01, h11) in {-1, 1}^4.
    """
    classes: dict[str, list[dict]] = {"|D|=1": [], "|D|=1/2": [], "D=0": []}
    all_identities_hold = True
    for h00, h10, h01, h11 in product([-1, 1], repeat=4):
        A = Fraction(h00 + h10 + h01 + h11, 4)
        B = Fraction(h00 - h10 + h01 - h11, 4)
        C = Fraction(h00 + h10 - h01 - h11, 4)
        D = Fraction(h00 - h10 - h01 + h11, 4)
        # Check exact quadratic identities:
        id1 = (A * A + B * B + C * C + D * D == 1)
        id2 = (A * B + C * D == 0)
        id3 = (A * C + B * D == 0)
        id4 = (A * D + B * C == 0)
        if not (id1 and id2 and id3 and id4):
            all_identities_hold = False
        chi_S = 1 - 2 * D
        row = {
            "h": [h00, h10, h01, h11],
            "A": str(A),
            "B": str(B),
            "C": str(C),
            "D": str(D),
            "chi_S": int(chi_S),
        }
        if abs(D) == 1:
            assert A == 0 and B == 0 and C == 0
            assert chi_S in (-1, 3)
            classes["|D|=1"].append(row)
        elif abs(D) == Fraction(1, 2):
            assert abs(A) == Fraction(1, 2) and abs(B) == Fraction(1, 2) and abs(C) == Fraction(1, 2)
            assert A * B * C == -D / 4
            assert chi_S in (0, 2)
            classes["|D|=1/2"].append(row)
        else:
            assert D == 0 and chi_S == 1
            nz = [v for v in (A, B, C) if v != 0]
            assert len(nz) == 1 and abs(nz[0]) == 1
            classes["D=0"].append(row)
    return {
        "total_truth_tables": 16,
        "all_quadratic_identities_hold": all_identities_hold,
        "counts": {k: len(v) for k, v in classes.items()},
        "classes": classes,
    }


def analyze_isolated_vertex_derivative_symmetrization() -> dict:
    """Analyze the degree-4 even derivative g_i(y) = (h(y,0) - h(y,1))/2 in {-1, 0, 1} on {0,1}^13
    for an isolated coordinate i (delta_i = 0) of a self-dual (14, 5) Boolean function.

    Properties:
    - g_i(y) in {-1, 0, 1}, g_i(1 - y) = g_i(y), deg(g_i) <= 4
    - g_i(0) = 1, g_i(e_k) = 0 for all k in [13]
    - Only even Walsh degrees 0, 2, 4 appear: 16 g_i(y) = p_i + sum_{|S|=2} q_{i,S} chi_S + sum_{|S|=4} r_{i,S} chi_S
      Wait: sum_{|S|=0} z_{i} = p_i, sum_{|S|=2} z_{i∪S} = U_i = -20 - 2 p_i, sum_{|S|=4} z_{i∪S} = V_i = 36 + p_i!
    - Therefore the symmetrized layer average G_k = E_{|y|=k}[g_i(y)] is COMPLETELY DETERMINED by p_i alone!!
    """
    results = {}
    for p_i in range(-2, 6):
        # 16 * G_k = p_i + U_i * K_2(k)/C(13,2) + V_i * K_4(k)/C(13,4)
        U_i = -20 - 2 * p_i
        V_i = 36 + p_i
        G = {}
        ok = True
        for k in range(14):
            def K(n, j, kk):
                return sum(((-1) ** r) * math.comb(kk, r) * math.comb(n - kk, j - r) for r in range(j + 1))

            val = Fraction(p_i, 16) + Fraction(U_i * K(13, 2, k), 16 * math.comb(13, 2)) + Fraction(
                V_i * K(13, 4, k), 16 * math.comb(13, 4)
            )
            # Layer sum S_k(g_i) = C(13, k) * G_k must be an INTEGER in [-C(13,k), C(13,k)]
            # and have the SAME PARITY as |supp(g_i) ∩ layer_k|!
            layer_sum = val * math.comb(13, k)
            G[k] = str(layer_sum)
            if layer_sum.denominator != 1 or abs(layer_sum) > math.comb(13, k):
                ok = False
        # Minimum L1 norm lower bound on |supp(g_i)| = sum_{k=0}^{13} |layer_sum_k|!
        # Wait: sum_{|y|=k} |g_i(y)| >= |sum_{|y|=k} g_i(y)| = |layer_sum_k|!
        # AND |supp(g_i)| = 32 * E_i = 32 * (54 + 6 * p_i + R_i)!!
        if ok:
            l1_lb = sum(abs(int(Fraction(G[k]))) for k in range(14))
            min_Ei_needed = Fraction(l1_lb, 32)
            base_Ei = 54 + 6 * p_i
            min_Ri_from_L1 = min_Ei_needed - base_Ei
            results[str(p_i)] = {
                "feasible_integrality_bounds": True,
                "layer_sums": G,
                "L1_support_lower_bound": l1_lb,
                "base_Ei_at_Ri_0": base_Ei,
                "implied_min_Ri": str(min_Ri_from_L1),
            }
        else:
            results[str(p_i)] = {"feasible_integrality_bounds": False, "layer_sums": G}
    return results


def kraw_sum(n: int, j: int, k: int) -> int:
    """sum_{|x|=k} chi_T(x) where |T|=j."""
    return sum(((-1) ** r) * math.comb(j, r) * math.comb(n - j, k - r) for r in range(min(j, k) + 1))


def test_coupled_slice_d5_2_1_11() -> dict:
    """Coupled-slice exact LP + granular Parseval for D=5, w=(2, 1^{11}):
    F(x_0, y) on {0,1} x {0,1}^{11}, F(0,0)=0, F(1,0)=1, F(0,e_i)=1.
    F_0(y) = F(0,y) has deg <= 5; F_1(y) = F(1,y) has deg <= 5;
    Delta(y) = F_1(y) - F_0(y) in {-1, 0, 1} has deg <= 3!
    Let a_k = sum_{|y|=k} F_0(y) in [0, C(11,k)], b_k = sum_{|y|=k} F_1(y) in [0, C(11,k)],
    d_k = b_k - a_k, and s_k = sum_{|y|=k} |Delta(y)| in [|d_k|, min(a_k+b_k, 2*C(11,k)-a_k-b_k)].
    Then:
    - F_0 satisfies 2^5-granular Parseval (scale 16 on h_0 = 1-2F_0): sum_{j=0}^5 L(A_j^(0), C(11,j)) <= 256
    - F_1 satisfies 2^5-granular Parseval (scale 16 on h_1 = 1-2F_1): sum_{j=0}^5 L(A_j^(1), C(11,j)) <= 256
    - Delta satisfies 2^3-granular Parseval (scale 8 on Delta):
      u_T = 8 * hat{Delta}(T) in Z, sum_{|T|<=3} u_T^2 = |supp(Delta)| / 32 = (sum_k s_k) / 32!
    - Also: |supp(Delta)| <= sum_k min(a_k + b_k, 2 C(11,k) - a_k - b_k)!
    Let's check exact integer enumeration of (a_k, b_k) first!
    """
    n = 11
    # Enumerate all integer Möbius profiles for F_0 (deg <= 5, a_0 = 0, a_1 = 11)
    # and Delta (deg <= 3, d_0 = 1)!
    # Wait: in Tier-3 we found (F_0, F_1) has a UNIQUE layer profile! Let's re-derive all feasible (a, b)!
    # First build LP for coupled (a, b, s) with tangent inequalities for F_0, F_1, AND Delta!
    # Variables:
    #   c0_2..c0_5 (4 vars for F_0 Mobius layer sums, c0_0=0, c0_1=11)
    #   cd_1..cd_3 (3 vars for Delta Mobius layer sums, cd_0=1)
    # Wait: only 7 integer variables! Let's check exact bounds on c0_2..c0_5 and cd_1..cd_3 via LP first!
    # Express a_k, b_k, d_k in terms of (c0_2, c0_3, c0_4, c0_5, cd_1, cd_2, cd_3):
    # a_k = 11*C(10, k-1) + sum_{j=2}^5 C(11-j, k-j) c0_j
    # d_k = C(11, k) + sum_{j=1}^3 C(11-j, k-j) cd_j
    # b_k = a_k + d_k
    # Constraints: 0 <= a_k <= C(11,k), 0 <= b_k <= C(11,k) for k = 0..11!
    A_ub = []
    b_ub = []
    for k in range(n + 1):
        Cnk = math.comb(n, k)
        # a_k
        row_a = [math.comb(n - j, k - j) if k >= j else 0 for j in range(2, 6)] + [0, 0, 0]
        const_a = 11 * (math.comb(10, k - 1) if k >= 1 else 0)
        # 0 <= a_k <= Cnk
        A_ub.append([-v for v in row_a])
        b_ub.append(const_a)
        A_ub.append(row_a)
        b_ub.append(Cnk - const_a)
        # d_k
        row_d = [0, 0, 0, 0] + [math.comb(n - j, k - j) if k >= j else 0 for j in range(1, 4)]
        const_d = Cnk
        row_b = [row_a[i] + row_d[i] for i in range(7)]
        const_b = const_a + const_d
        # 0 <= b_k <= Cnk
        A_ub.append([-v for v in row_b])
        b_ub.append(const_b)
        A_ub.append(row_b)
        b_ub.append(Cnk - const_b)

    A_ub_np = np.array(A_ub, dtype=float)
    b_ub_np = np.array(b_ub, dtype=float)
    bounds = []
    for idx in range(7):
        c_min = np.zeros(7)
        c_min[idx] = 1.0
        rmin = linprog(c_min, A_ub=A_ub_np, b_ub=b_ub_np, bounds=(None, None), method="highs")
        rmax = linprog(-c_min, A_ub=A_ub_np, b_ub=b_ub_np, bounds=(None, None), method="highs")
        bounds.append((math.ceil(rmin.fun - 1e-9), math.floor(-rmax.fun + 1e-9)))

    # Enumerate ALL integer tuples (c0_2..c0_5, cd_1..cd_3) satisfying 0 <= a_k, b_k <= C(11,k)!
    # Check F_0 profiles first (only 4 vars):
    f0_profs = []
    for c2 in range(bounds[0][0], bounds[0][1] + 1):
        for c3 in range(bounds[1][0], bounds[1][1] + 1):
            for c4 in range(bounds[2][0], bounds[2][1] + 1):
                for c5 in range(bounds[3][0], bounds[3][1] + 1):
                    a = [
                        11 * (math.comb(10, k - 1) if k >= 1 else 0)
                        + (math.comb(9, k - 2) if k >= 2 else 0) * c2
                        + (math.comb(8, k - 3) if k >= 3 else 0) * c3
                        + (math.comb(7, k - 4) if k >= 4 else 0) * c4
                        + (math.comb(6, k - 5) if k >= 5 else 0) * c5
                        for k in range(n + 1)
                    ]
                    if all(0 <= a[k] <= math.comb(n, k) for k in range(n + 1)):
                        f0_profs.append(((c2, c3, c4, c5), a))

    def psi_int(A: int, N: int) -> int:
        q, r = divmod(abs(A), N)
        return (N - r) * q * q + r * (q + 1) * (q + 1)

    def parseval_lb_deg5(a_vec: list[int]) -> tuple[int, list[int]]:
        # h = 1 - 2f, z_T = 16 hat{h}(T) in Z, sum z_T^2 = 256
        # A_j = (1 / 2^7) * sum_k (C(11,k) - 2 a_k) * K_j(k)
        # Wait: 2^11 = 2048; z_T = 16 * (1/2048) * sum_x h(x) chi_T(x) = (1/128) * sum_x h(x) chi_T(x)
        As = []
        tot = 0
        for j in range(6):
            num = sum((math.comb(n, k) - 2 * a_vec[k]) * kraw_sum(n, k, j) for k in range(n + 1))
            # Check exact divisibility by 128!
            assert num % 128 == 0
            Aj = num // 128
            As.append(Aj)
            tot += psi_int(Aj, math.comb(n, j))
        return tot, As

    def parseval_lb_delta(d_vec: list[int]) -> tuple[int, list[int]]:
        # Delta in {-1, 0, 1}, deg <= 3, u_T = 8 * hat{Delta}(T) = (1/256) * sum_x Delta(x) chi_T(x) in Z
        # Wait: sum_{|T|<=3} u_T^2 = (8^2 / 2^11) * |supp(Delta)| = |supp(Delta)| / 32!
        Us = []
        tot = 0
        for j in range(4):
            num = sum(d_vec[k] * kraw_sum(n, k, j) for k in range(n + 1))
            assert num % 256 == 0
            Uj = num // 256
            Us.append(Uj)
            tot += psi_int(Uj, math.comb(n, j))
        return tot, Us

    # Filter coupled pairs (F_0, Delta) with F_1 = F_0 + Delta!
    coupled_all = 0
    coupled_survivors = []
    for c0, a in f0_profs:
        e0, A0 = parseval_lb_deg5(a)
        for cd1 in range(bounds[4][0], bounds[4][1] + 1):
            for cd2 in range(bounds[5][0], bounds[5][1] + 1):
                for cd3 in range(bounds[6][0], bounds[6][1] + 1):
                    d = [
                        math.comb(n, k)
                        + (math.comb(10, k - 1) if k >= 1 else 0) * cd1
                        + (math.comb(9, k - 2) if k >= 2 else 0) * cd2
                        + (math.comb(8, k - 3) if k >= 3 else 0) * cd3
                        for k in range(n + 1)
                    ]
                    b = [a[k] + d[k] for k in range(n + 1)]
                    if not all(0 <= b[k] <= math.comb(n, k) for k in range(n + 1)):
                        continue
                    coupled_all += 1
                    e1, A1 = parseval_lb_deg5(b)
                    ed, Ud = parseval_lb_delta(d)
                    # Exact upper and lower bounds on |supp(Delta)|:
                    # On each layer k: |d_k| <= s_k <= min(a_k + b_k, 2*C(11,k) - a_k - b_k)
                    # AND s_k === d_k (mod 2)!
                    s_min = sum(abs(d[k]) for k in range(n + 1))
                    s_max = 0
                    for k in range(n + 1):
                        ub = min(a[k] + b[k], 2 * math.comb(n, k) - a[k] - b[k])
                        if (ub - d[k]) % 2 != 0:
                            ub -= 1
                        s_max += ub
                    # Also global Parseval on F (w=(2, 1^{11}), D=5, scale 16):
                    # z_{0,T} = (A_T^(0) + A_T^(1))/2? Wait:
                    # F(0,y) = F_0(y), F(1,y) = F_1(y) =>
                    # hat{h}(∅, T) = (hat{h_0}(T) + hat{h_1}(T))/2  (granularity 1/16 -> 16*hat in Z => A0+A1 even!)
                    # hat{h}({0}, T) = (hat{h_0}(T) - hat{h_1}(T))/2 = hat{Delta}(T) (granularity 1/8 -> 16*hat in 2Z!)
                    # Wait: sum z_{0,T}^2 + sum z_{1,T}^2 = 256!
                    # Notice:
                    #   z_{0,T} = (z_T^(0) + z_T^(1)) / 2  (in Z!)
                    #   z_{1,T} = (z_T^(0) - z_T^(1)) / 2 = 2 u_T  (in 2Z, |T| <= 3!)
                    # So: (1) For |T| in {4, 5}, z_T^(0) = z_T^(1)!! (already enforced by deg(Delta) <= 3!)
                    #     (2) sum_{|T|<=5} z_{0,T}^2 + 4 * sum_{|T|<=3} u_T^2 = 256!
                    #     (3) Let M_j = (A_j^(0) + A_j^(1)) / 2 = sum_{|T|=j} z_{0,T} in Z!
                    M_avg = []
                    parity_ok = True
                    avg_energy_lb = 0
                    for j in range(6):
                        if (A0[j] + A1[j]) % 2 != 0:
                            parity_ok = False
                            break
                        mj = (A0[j] + A1[j]) // 2
                        M_avg.append(mj)
                        avg_energy_lb += psi_int(mj, math.comb(n, j))
                    # Global granular Parseval bound: avg_energy_lb + 4 * ed <= 256!
                    # AND individual slice Parseval: e0 <= 256, e1 <= 256!
                    # AND support-vs-Parseval: 32 * ed <= s_max AND s_min <= 32 * (256 - avg_energy_lb) / 4 = 8 * (256 - avg_energy_lb)!
                    # WAIT A SECOND! LOOK AT THAT LAST INEQUALITY:
                    #   |supp(Delta)| = 32 * sum u_T^2!
                    #   And sum z_{0,T}^2 + 4 * sum u_T^2 = 256
                    #   => 4 * (|supp(Delta)| / 32) = 256 - sum z_{0,T}^2 <= 256 - avg_energy_lb
                    #   => |supp(Delta)| <= 8 * (256 - avg_energy_lb)!!
                    #   AND |supp(Delta)| >= s_min!!
                    supp_ub_from_parseval = 8 * (256 - avg_energy_lb)
                    survives = (
                        parity_ok
                        and e0 <= 256
                        and e1 <= 256
                        and avg_energy_lb + 4 * ed <= 256
                        and 32 * ed <= s_max
                        and s_min <= supp_ub_from_parseval
                    )
                    if survives:
                        coupled_survivors.append(
                            {
                                "c0": c0,
                                "cd": (cd1, cd2, cd3),
                                "a": a,
                                "b": b,
                                "d": d,
                                "e0": e0,
                                "e1": e1,
                                "ed": ed,
                                "avg_energy_lb": avg_energy_lb,
                                "total_granular_lb": avg_energy_lb + 4 * ed,
                                "s_min": s_min,
                                "s_max": s_max,
                                "supp_ub_from_parseval": supp_ub_from_parseval,
                                "A0": A0,
                                "A1": A1,
                                "Ud": Ud,
                                "M_avg": M_avg,
                            }
                        )
    return {
        "bounds": bounds,
        "f0_profiles_count": len(f0_profs),
        "coupled_integer_profiles_count": coupled_all,
        "coupled_survivors_count": len(coupled_survivors),
        "survivors": coupled_survivors,
    }


def main() -> None:
    out_dir = Path("projects/degree-sensitivity/work/tier6-audit")
    out_dir.mkdir(parents=True, exist_ok=True)

    print("=== [1] 4-Component Walsh Booleanity Classification ===")
    w4 = verify_4component_walsh_booleanity()
    print(f"  All 16 truth tables verified: {w4['all_quadratic_identities_hold']}, counts={w4['counts']}")

    print("\n=== [2] Isolated-Vertex Derivative Symmetrization (S2=90/91, delta_i=0) ===")
    iso = analyze_isolated_vertex_derivative_symmetrization()
    for p_i, info in iso.items():
        if info["feasible_integrality_bounds"]:
            print(
                f"  p_i={p_i}: L1_supp_lb={info['L1_support_lower_bound']}, "
                f"base_Ei={info['base_Ei_at_Ri_0']}, min_Ri>={info['implied_min_Ri']}"
            )
        else:
            print(f"  p_i={p_i}: INFEASIBLE (layer integrality/bounds violated!)")

    print("\n=== [3] Track B Coupled-Slice Exact Integer + Granular Parseval: D=5, w=(2, 1^11) ===")
    d5 = test_coupled_slice_d5_2_1_11()
    print(
        f"  F0 profiles={d5['f0_profiles_count']}, coupled profiles={d5['coupled_integer_profiles_count']}, "
        f"survivors={d5['coupled_survivors_count']}"
    )
    for s in d5["survivors"]:
        print(
            f"    SURVIVOR: c0={s['c0']} cd={s['cd']} | e0={s['e0']} e1={s['e1']} ed={s['ed']} "
            f"avgE={s['avg_energy_lb']} totGran={s['total_granular_lb']}/256 | "
            f"supp in [{s['s_min']}, min({s['s_max']}, {s['supp_ub_from_parseval']})]"
        )

    out_path = out_dir / "tier6_trackA_trackB_analysis.json"
    out_path.write_text(
        json.dumps({"walsh4": w4, "iso_deriv": iso, "trackB_d5": d5}, indent=2),
        encoding="utf-8",
    )
    print(f"\nSaved -> {out_path}")


if __name__ == "__main__":
    main()
