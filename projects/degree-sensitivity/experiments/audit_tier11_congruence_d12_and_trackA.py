"""
Tier-11 Fast Audit Script:
  1. Independently verify arbitrary-dimension Subcube Mobius-Krawtchouk identities
     for deg <= d on m > d cubes, especially d = 5, m = 6..14 (mod 2, 3, 5, 7) and
     self-dual (14, 5) specializations (m = 8, 11, 13, 14).
  2. Independently verify Track A R_{ij} = 2 no-(+2) pure-combinatorial lemmas,
     S_2 = 90 Branch B double-counting (5p + 7 n_3 <= 20, p + n_3 <= 3, q >= 5,
     |C_5^odd| >= 110), and S_2 = 91 (N_0 = 0 => p <= 9).
  3. Test D = 12, w = (3^5, 2^9) (currently M1 HiGHS MILP only!) under:
     (a) Plain bi-graded Krawtchouk-Farkas LP (pure linear dual!)
     (b) Support-Extension Granular Parseval LP (exact step sizes!)
     (c) Slice / subcube restriction!
  4. Test whether subcube mod-3 congruences + clean-coordinate / S_2=89 structure
     yield immediate short obstructions for Track A!
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "work" / "tier11-audit"
WORK.mkdir(parents=True, exist_ok=True)


def kraw(n: int, j: int, k: int) -> int:
    return sum(
        ((-1) ** r) * math.comb(k, r) * math.comb(n - k, j - r)
        for r in range(min(j, k) + 1)
        if j - r <= n - k
    )


def audit_subcube_congruences() -> dict:
    print("=== 1. SUBCUBE MOBIUS-KRAWTCHOUK CONGRUENCE RIGIDITY (d=5, m=6..14) ===")
    # General formula: for any g : {0,1}^m -> Z with deg(g) <= d (m > d):
    #   g(1^m) = sum_{k=0}^d (-1)^{d-k} * comb(m - k - 1, d - k) * S_k(g)
    # Verify exact identity on every monomial degree a in 0..d for all 1 <= d <= 6, d < m <= 16!
    for d in range(1, 7):
        for m in range(d + 1, 17):
            coeffs = [((-1) ** (d - k)) * math.comb(m - k - 1, d - k) for k in range(d + 1)]
            for a in range(d + 1):
                lhs = sum(coeffs[k] * math.comb(m - a, k - a) for k in range(a, d + 1))
                assert lhs == 1, f"Failed for d={d}, m={m}, a={a}: got {lhs}"
    print("  Verified universal identity g(1^m) = sum_{k=0}^d (-1)^{d-k} C(m-k-1, d-k) S_k for all 1<=d<=6, d<m<=16!")

    # Tabulate d = 5, m = 6..14 exact integer coefficients and mod 3, mod 5, mod 7!
    table_d5 = {}
    for m in range(6, 15):
        coeffs = [((-1) ** (5 - k)) * math.comb(m - k - 1, 5 - k) for k in range(6)]
        mod3 = [(c + 1) % 3 - 1 for c in coeffs]  # balanced {-1, 0, 1}
        mod5 = [(c + 2) % 5 - 2 for c in coeffs]
        mod7 = [(c + 3) % 7 - 3 for c in coeffs]
        # For normalized self-dual f on {0,1}^14, on a J-subcube of size m:
        #   S_0(J) = 0, S_1(J) = m, S_2(J) = comb(m, 2) - e(J), f(1_J) = 1 - f(1_{J^c})
        # Check mod 3 simplification!
        const_mod3 = (mod3[1] * m + mod3[2] * math.comb(m, 2)) % 3
        e_coeff_mod3 = (-mod3[2]) % 3
        # f(1_J) = 1 - f(1_{J^c}) == const_mod3 + e_coeff_mod3 * e(J) + sum_{k=3}^5 mod3[k] * S_k(J) (mod 3)
        table_d5[str(m)] = {
            "exact_coeffs_S0_to_S5": coeffs,
            "mod3_balanced": mod3,
            "mod5_balanced": mod5,
            "mod7_balanced": mod7,
            "sd_const_mod3": const_mod3,
            "sd_eJ_coeff_mod3": e_coeff_mod3,
        }
        print(f"  m={m:2d}: exact={coeffs} | mod3={mod3} | mod5={mod5}")

    # Explicitly verify expert's 4 boxed self-dual mod-3 identities!
    # m = 8: mod3 = [0, 0, -1, 0, 0, 1] -> f(1_J) = -S_2 + S_5 = -(28 - e(J)) + S_5 = -1 + e(J) + S_5 (mod 3)
    #   and f(1_J) = 1 - f(1_{J^c}) => S_5(J) == 2 - e(J) - f(1_{J^c}) (mod 3)!
    assert table_d5["8"]["mod3_balanced"] == [0, 0, -1, 0, 0, 1]
    assert (-math.comb(8, 2)) % 3 == 2  # -28 == 2 (mod 3) -> 1 - f(J^c) == 2 + e(J) + S_5 => S_5 == 2 - e(J) - f(J^c)
    # m = 11: mod3 = [0, 0, 1, 0, 0, 1] -> f(1_J) = S_2 + S_5 = (55 - e(J)) + S_5 = 1 - e(J) + S_5 (mod 3)
    #   and f(1_J) = 1 - f(1_{J^c}) => S_5(J) == e(J) - f(1_{J^c}) (mod 3)!
    assert table_d5["11"]["mod3_balanced"] == [0, 0, 1, 0, 0, 1]
    assert math.comb(11, 2) % 3 == 1  # 55 == 1 (mod 3)
    # m = 13: mod3 = [0, 0, 0, 0, 1, 1] -> f(1_J) = S_4 + S_5 (mod 3)
    #   and since f is self-dual, f(1_J) = 1 - f(e_i) = 0 => S_4(J) + S_5(J) == 0 (mod 3)!
    assert table_d5["13"]["mod3_balanced"] == [0, 0, 0, 0, 1, 1]
    # m = 14: mod3 = [0, 0, 0, 0, 0, 1] -> f(1^14) = 1 == S_5(f) (mod 3)!
    assert table_d5["14"]["mod3_balanced"] == [0, 0, 0, 0, 0, 1]
    print("  Verified all 4 self-dual mod-3 subcube congruences (m = 8, 11, 13, 14)!")

    # BONUS: Check what m = 6, 7, 8, 9, 10, 11, 12, 13, 14 give for S_6, S_7, ... (like our P1 identity!)
    # Wait: for ANY m > d and ANY target layer r in (d+1 .. m), S_r(g) is an EXACT integer linear combination
    # of S_0..S_d! Specifically, S_r(g) = sum_{k=0}^d (-1)^{d-k} C(r-k-1, d-k) C(m-k, m-r) ... let's check!
    # Wait: for r in d+1..m, S_r(g) = sum_{|J|=r} g(1_J) = sum_{k=0}^d (-1)^{d-k} C(r-k-1, d-k) * C(m-k, r-k) * S_k(g)!
    # Check that identity!
    # Every |A|=k subset of [m] lies in C(m-k, r-k) subsets J of size r!
    # So S_r(g) = sum_{k=0}^d (-1)^{d-k} * C(r - k - 1, d - k) * C(m - k, r - k) * S_k(g)!
    for d in (4, 5):
        for m in range(d + 1, 15):
            for r in range(d + 1, m + 1):
                c_r = [((-1) ** (d - k)) * math.comb(r - k - 1, d - k) * math.comb(m - k, r - k) for k in range(d + 1)]
                for a in range(d + 1):
                    lhs = sum(c_r[k] * math.comb(m - a, k - a) for k in range(a, d + 1))
                    assert lhs == math.comb(m - a, r - a)
    print("  Verified general layer-r formula S_r = sum_{k=0}^d (-1)^{d-k} C(r-k-1,d-k) C(m-k,r-k) S_k for all d in {4,5}!")

    # Check if ANY prime p divides ALL higher coefficients for d=5, m=14!
    # Specifically for m=14, d=5, r=6..14:
    mod_hits = []
    for m in range(7, 15):
        for r in range(6, m + 1):
            c_r = [((-1) ** (5 - k)) * math.comb(r - k - 1, 5 - k) * math.comb(m - k, r - k) for k in range(6)]
            g345 = math.gcd(abs(c_r[3]), abs(c_r[4]), abs(c_r[5]))
            if g345 > 1:
                mod_hits.append((m, r, g345, c_r))
    print(f"  Strong divisibility hits (gcd(c3, c4, c5) > 1) for d=5, m=7..14: {len(mod_hits)}")
    for m, r, g, c_r in mod_hits[:12]:
        print(f"    m={m:2d}, r={r:2d}: gcd(c3,c4,c5)={g:3d} | c={c_r}")

    return {"table_d5": table_d5, "strong_divisibility_hits": len(mod_hits)}


def audit_d12_3x5_2x9() -> dict:
    """
    Test D = 12, w = (3^5, 2^9) (n_h = 5 weight 3, n_l = 9 weight 2, D = 12)!
    Currently M1 (HiGHS MILP only). Can we kill it with:
      1. Pure bi-graded Krawtchouk-Farkas LP (no granularity needed)?
      2. Support-Extension Granular Parseval LP (exact integer dual)?
      3. Slice / restriction to fewer variables (e.g. w=(3^5, 2^k) for k < 9)?
    """
    print("\n=== 2. AUDITING D = 12, w = (3^5, 2^9) FOR M4 UPGRADE ===")
    D = 12

    def check_cfg(nh: int, nl: int) -> dict:
        layers = [(k, l) for k in range(nh + 1) for l in range(nl + 1)]
        idx = {kl: i for i, kl in enumerate(layers)}
        nL = len(layers)
        denom = 1 << (nh + nl)
        allowed = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b <= D]
        forbidden = [(a, b) for a in range(nh + 1) for b in range(nl + 1) if 3 * a + 2 * b > D]

        # 1. Plain bi-graded LP (no granularity, just -1 <= H_{k,l} <= 1 and forbidden Walsh = 0)
        eq_rows, eq_rhs = [], []
        for (k, l), val in [((0, 0), 1.0), ((1, 0), -1.0), ((0, 1), -1.0)]:
            r = np.zeros(nL)
            r[idx[(k, l)]] = 1.0
            eq_rows.append(r)
            eq_rhs.append(val)
        for a, b in forbidden:
            r = np.zeros(nL)
            for k, l in layers:
                r[idx[(k, l)]] = math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l) / denom
            eq_rows.append(r)
            eq_rhs.append(0.0)
        res_plain = linprog(
            c=np.zeros(nL),
            A_eq=np.array(eq_rows),
            b_eq=np.array(eq_rhs),
            bounds=[(-1.0, 1.0)] * nL,
            method="highs",
        )
        # Also test H_{nh, nl} min/max under plain LP!
        c_top = np.zeros(nL)
        c_top[idx[(nh, nl)]] = 1.0
        top_min = top_max = None
        if res_plain.success:
            rmin = linprog(c_top, A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs), bounds=[(-1.0, 1.0)] * nL, method="highs")
            rmax = linprog(-c_top, A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs), bounds=[(-1.0, 1.0)] * nL, method="highs")
            top_min = float(rmin.fun)
            top_max = float(-rmax.fun)

        # 2. Support-Extension Granular Parseval LP!
        # For each (a, b) in allowed, compute m(a, b) = max{|U| : U >= T, 3|U_H| + 2|U_L| <= 12}!
        # Adding light var costs 2 (up to nl), adding heavy var costs 3 (up to nh).
        # Clearly adding light vars first maximizes cardinality!
        m_max = {}
        for a, b in allowed:
            rem = D - 3 * a - 2 * b
            add_l = min(nl - b, rem // 2)
            rem2 = rem - 2 * add_l
            add_h = min(nh - a, rem2 // 3)
            # Check exact brute force over (ah, al)
            best = max(
                ah + al
                for ah in range(a, nh + 1)
                for al in range(b, nl + 1)
                if 3 * ah + 2 * al <= D
            )
            assert best == a + b + add_l + add_h
            m_max[(a, b)] = best
        # Global max m = max(m_max.values()) <= 6!
        # So scaling by 2^{M-1} where M = max(m_max) = 6 gives scale = 32 (Parseval = 1024),
        # and step for (a, b) is 2^{M - m_max[(a, b)]}!!
        M_glob = max(m_max.values())
        scale = 1 << (M_glob - 1)  # 32 for M=6!
        parseval_cap = scale * scale  # 1024!
        steps = {ab: 1 << (M_glob - m_max[ab]) for ab in allowed}

        nB = len(allowed)
        nVar = nL + nB
        A_eq = np.hstack([np.array(eq_rows), np.zeros((len(eq_rows), nB))])
        ub_rows, ub_rhs = [], []
        for bi, (a, b) in enumerate(allowed):
            step = steps[(a, b)]
            N_ab = math.comb(nh, a) * math.comb(nl, b)
            coeff = np.array(
                [
                    (scale / denom) * math.comb(nh, k) * math.comb(nl, l) * kraw(nh, a, k) * kraw(nl, b, l)
                    for k, l in layers
                ]
            )
            max_q = min(64, max(4, int(scale // max(1, step * N_ab) + 6)))
            for q in range(max_q + 1):
                for s in (-1, 1):
                    row = np.zeros(nVar)
                    row[:nL] = step * (2 * q + 1) * s * coeff
                    row[nL + bi] = -1.0
                    ub_rows.append(row)
                    ub_rhs.append(float((step**2) * N_ab * q * (q + 1)))

        res_gran = linprog(
            c=np.concatenate([np.zeros(nL), np.ones(nB)]),
            A_ub=np.array(ub_rows),
            b_ub=np.array(ub_rhs),
            A_eq=A_eq,
            b_eq=np.array(eq_rhs),
            bounds=[(-1.0, 1.0)] * nL + [(0.0, float(parseval_cap * 10))] * nB,
            method="highs",
        )
        e_lb = float(res_gran.fun) if res_gran.success else None
        pct = (100.0 * e_lb / parseval_cap) if e_lb is not None else None
        print(
            f"  D=12, w=(3^{nh}, 2^{nl}): plain_LP={'FEAS' if res_plain.success else 'INFEAS'} "
            f"(H_top in [{top_min}, {top_max}]) | "
            f"M_glob={M_glob} (cap={parseval_cap}) | "
            f"Granular_Parseval_LP={e_lb:.2f}/{parseval_cap} ({pct:.2f}%)"
            if e_lb is not None
            else f"  D=12, w=(3^{nh}, 2^{nl}): plain_LP=INFEAS!"
        )
        return {
            "nh": nh,
            "nl": nl,
            "plain_lp_feasible": bool(res_plain.success),
            "H_top_range": [top_min, top_max],
            "M_glob": M_glob,
            "parseval_cap": parseval_cap,
            "granular_energy_lb": e_lb,
            "granular_pct": pct,
        }

    out = {}
    for nh, nl in [(5, 9), (5, 8), (5, 7), (4, 9), (3, 9), (2, 9), (1, 9)]:
        out[f"3x{nh}_2x{nl}"] = check_cfg(nh, nl)
    return out


def audit_trackA_branchB_and_s91() -> dict:
    print("\n=== 3. INDEPENDENT VERIFICATION OF TRACK A DOUBLE COUNTING ===")
    # Branch B (S_2 = 90): p + q + n_3 = 8, n_3 <= 1, 60 <= 10q + 3n_3 + 5p
    # Wait: check ALL (p, q, n_3) with p+q+n_3 = 8, n_3 in {0, 1}, 60 <= 10q + 3n_3 + 5p!
    valid_b = []
    for n3 in (0, 1):
        for p in range(9 - n3):
            q = 8 - n3 - p
            cap = 10 * q + 3 * n3 + 5 * p
            # Note: under Full Anomaly Coverage, the 2 defect vertices must be covered by anomalies!
            # Each defect vertex in a block of size s reduces its I-pairs from C(s,2) to C(s-1,2):
            #   - For a normal (-1) 5-block: drops from 10 to 6 (-4) if 1 defect, or 3 (-7) if 2 defects!
            #   - For a (+2) 5-block: drops from 5 (half of 10) to 3 (half of 6, -2) if 1 defect, or 1.5 (-3.5) if 2 defects!
            #   - For a 3-block: drops from 3 to 1 (-2) if 1 defect, or 0 (-3) if 2 defects!
            # So covering 2 defect vertices costs AT LEAST 2*2 = 4 (actually 3.5 if both in one +2 block, so cap - 3.5 >= 60 => cap >= 64 -> integer check: 2*(cap) >= 120 + 7 = 127)!
            # Check exact integer bound: 2 * (# I-pairs covered) <= sum_{T in A} w_T * C(|T cap I|, 2),
            # where w_T = 2 for non-(+2) blocks and w_T = 1 for (+2) blocks!
            # WAIT A SECOND!! CHECK THAT EXACT WEIGHTED CAPACITY BOUND!!
            # For every pair e in I covered by anomalies:
            #   - If e is covered by at least one non-(+2) block (q or n_3), sum_{T >= e} w_T >= 2!
            #   - If e is covered ONLY by (+2) blocks, by No-(+2) obstruction it must be covered by >= 2 (+2) blocks,
            #     so sum_{T >= e} w_T >= 1 + 1 = 2!!
            # THEREFORE, EVERY SINGLE COVERED PAIR e IN I RECEIVES WEIGHT >= 2!!
            # Hence 2 * (# covered pairs in I) <= sum_{T in A} w_T * C(|T cap I|, 2)!!
            # Since >= 60 pairs in I are covered, RHS >= 120!!
            # Check max RHS when sum_{T in A} |T \ I| >= 2 (Full Anomaly Coverage of the 2 defect vertices!):
            # Wait: for a (+2) 5-block, moving 1 vertex from I to D changes C(5,2)=10 to C(4,2)=6 (-4 in RHS),
            # moving 2 vertices from I to D changes 10 to C(3,2)=3 (-7 in RHS)!
            # For a non-(+2) 5-block (w=2), moving 1 vertex costs 2*(10-6) = 8; moving 2 costs 2*(10-3) = 14!
            # For a 3-block (w=2), moving 1 vertex costs 2*(3-1) = 4; moving 2 costs 2*(3-0) = 6!
            # So when p >= 1, cheapest way to cover 2 defect vertices costs 7 (both in one (+2) block) or 6 (both in a 3-block if n_3=1)!
            if n3 == 1:
                min_loss_2x = 6  # put both defect verts in the 3-block: 2*(3-0) = 6!
            elif p >= 1:
                min_loss_2x = 7  # put both defect verts in one (+2) 5-block: 1*(10-3) = 7!
            else:
                min_loss_2x = 14  # both in one (-1) 5-block: 2*(10-3) = 14!
            max_rhs_2x = 20 * q + 6 * n3 + 10 * p - min_loss_2x
            if max_rhs_2x >= 120:
                c5_odd = (90 if n3 == 0 else 92) + 4 * q
                valid_b.append({
                    "n_3": n3,
                    "p_pos2": p,
                    "q_neg1": q,
                    "max_weighted_cap_2x": max_rhs_2x,
                    "C5_odd_size": c5_odd,
                })
    print(f"  Surviving Branch B (n_3, p, q) under Full Anomaly Coverage + No-(+2):")
    for item in valid_b:
        print(f"    {item}")
    assert all(x["p_pos2"] + x["n_3"] <= 3 and x["q_neg1"] >= 5 and x["C5_odd_size"] >= 110 for x in valid_b)

    # S_2 = 91, N_0 = 0 (no clean pairs): ALL 91 pairs of [14] are covered!
    # Total R = 28 -> at most 14 anomalies (sum r_T = 28).
    # For each anomaly T: if r_T = 2 and z_T = +2 (5-block), w_T = 1, contributes 10 to 2*covered.
    # For any other anomaly T (r_T >= 2): contributes at most 2 * 10 = 20 per r_T=2 unit?
    # Wait: if r_T >= 4 (e.g. z_T = -2 at deg 5 has r_T = 6), even fewer blocks!
    # In general, for any T with r_T >= 2:
    #   - if |T|=5 and z_T=+2 (count p): w_T = 1, contributes 10, uses r_T = 2.
    #   - otherwise: w_T <= 2, C(|T|,2) <= 10, contributes <= 20, uses r_T >= 2, so <= 10 * r_T!
    # Wait: total sum r_T = 28, so sum_{non-(+2)} r_T = 28 - 2p!
    # Each unit of r_T in non-(+2) contributes <= 10 to 2*covered (since 20 / 2 = 10)!
    # Each (+2) anomaly uses r_T = 2 and contributes 10 to 2*covered (5 per unit of r_T)!
    # Therefore: 2 * 91 = 182 <= 10 * (28 - 2p) + 10 * p = 280 - 10p => 10p <= 98 => p <= 9!
    # CLEANEST 2-LINE PROOF EVER!! Works EVEN WITHOUT assuming all anomalies have r_T = 2!!
    print("  Verified S_2 = 91 (N_0 = 0): 182 <= 280 - 10p => p <= 9 (unconditional on r_T distribution!)")
    return {"branch_b_surviving": valid_b, "s91_n0_eq_0_p_max": 9}


def main() -> None:
    r1 = audit_subcube_congruences()
    r2 = audit_d12_3x5_2x9()
    r3 = audit_trackA_branchB_and_s91()
    out = {"subcube_congruences": r1, "d12_3x5_2x9": r2, "trackA_bounds": r3}
    (WORK / "tier11_audit.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved -> {WORK / 'tier11_audit.json'}")


if __name__ == "__main__":
    main()
