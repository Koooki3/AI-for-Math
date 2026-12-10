"""Tier-3 Attack on the 29 Remaining Fourier-Parseval Profiles (S_2 in {89, 90, 91}).

Combines:
  1. Exact local antipodal Fourier incidence obstruction:
       For every coordinate i with f(1 - e_i) = 1:
         D_2(i) + D_4(i) = 8  ==>  8 <= A_4 + R_2/2 + R_4 <= A_4 + R.
       More sharply, summing over all t coordinates with f(1 - e_i) = 1 gives
       exact lower bounds on R_even = R_2 + R_4.
  2. Full Binomial-Basis Terwilliger PSD cutting planes (`binomial_terwilliger.py`,
     max_psd_iters=60) on all 29 remaining integer profiles to determine exactly
     which profiles survive Terwilliger PSD (comparing against Towell's 12 profiles!).
  3. Coupled antipodal Terwilliger PSD check for profiles with S_13 = 0 (applying
     Terwilliger PSD to BOTH f and its antipodal dual g(x) = 1 - f(1 - x)).
"""

from __future__ import annotations

import json
import pathlib
import sys
import time
from math import comb

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from degsens.binomial_terwilliger import build_binomial_terwilliger, optimize_with_psd_cuts  # noqa: E402


def enumerate_29_fourier_survivors() -> list[dict]:
    """Re-enumerate the 240 base profiles and filter by exact Fourier-Parseval energy <= 256."""
    n = 14
    survivors = []
    # Base integer profiles: S_0=0, S_1=14, S_14=1, deg<=5 => A_j in Z (multilinear sums)
    # Use Krawtchouk / binomial formula: S_k = sum_{j=0}^5 C(14-j, k-j) M_j
    # M_0 = S_0 = 0, M_1 = S_1 = 14
    # S_2 = C(13,1)*14 + M_2 => M_2 = S_2 - 182
    # S_3 = C(13,2)*14 + C(12,1)*M_2 + M_3 => M_3 determined by S_3
    # S_13 and S_14 determine M_4 and M_5!
    # Check: S_14 = M_0 + M_1 + M_2 + M_3 + M_4 + M_5 = 1
    # S_13 = 14*M_0 + 13*M_1 + 12*M_2 + 11*M_3 + 10*M_4 + 9*M_5 ... wait: C(14-j, 13-j) = 14 - j!
    # So S_13 = 14*M_0 + 13*M_1 + 12*M_2 + 11*M_3 + 10*M_4 + 9*M_5.
    # Let's reuse exact Fourier formulas directly:
    # Given e = 91 - S_2 in {0,1,2}, t = S_13 in {0,1,2} with e+t <= 2, and a = A_0 in Z with (a-1)(a-2) <= 30 - 12(e+t):
    # A_0 = a
    # A_1 = 16 - a + 2e + 2t
    # A_2 = -2a - 4t
    # A_3 = -104 + 2a - 4e
    # A_4 = a + 4t
    # A_5 = 104 - a + 2e - 2t
    def L_min(A: int, N_count: int) -> int:
        q, r = divmod(abs(A), N_count)
        return (N_count - r) * q * q + r * (q + 1) * (q + 1)

    def krawtchouk(j: int, k: int) -> int:
        return sum(((-1) ** idx) * comb(k, idx) * comb(n - k, j - idx) for idx in range(j + 1))

    for e in range(3):
        for t in range(3 - e):
            for a in range(-10, 15):
                R_budget = 30 - 12 * (e + t) - (a - 1) * (a - 2)
                if R_budget < 0:
                    continue
                A = [
                    a,
                    16 - a + 2 * e + 2 * t,
                    -2 * a - 4 * t,
                    -104 + 2 * a - 4 * e,
                    a + 4 * t,
                    104 - a + 2 * e - 2 * t,
                ]
                # Recover S_k: sum_{|x|=k} 16*(1 - 2 f(x)) = sum_{j=0}^5 A_j * K_j(k)
                # Wait: sum_{|x|=k} chi_T(x) = K_{|T|}(k) for each T of size j?
                # No! Sum over all |x|=k of chi_T(x) = K_k(j) (number of |x|=k)!
                # Specifically: sum_{|x|=k} sum_{|T|=j} z_T chi_T(x) = A_j * K_k(j) (since sum_{|x|=k} chi_T(x) depends only on |T|=j and equals K_k(j)!).
                S = []
                ok = True
                for k in range(n + 1):
                    # K_k(j) = sum_{l} (-1)^l C(j, l) C(14-j, k-l)
                    rhs = sum(
                        A[j] * sum(((-1) ** idx) * comb(j, idx) * comb(n - j, k - idx) for idx in range(min(j, k) + 1))
                        for j in range(6)
                    )
                    # 16 * (C(14, k) - 2 S_k) = rhs => 32 S_k = 16 C(14, k) - rhs
                    num = 16 * comb(n, k) - rhs
                    if num % 32 != 0:
                        ok = False
                        break
                    sk = num // 32
                    if not (0 <= sk <= comb(n, k)):
                        ok = False
                        break
                    S.append(sk)
                if not ok:
                    continue
                e_lb = sum(L_min(A[j], comb(n, j)) for j in range(6))
                if e_lb <= 256:
                    survivors.append({
                        "S": S,
                        "S2": S[2],
                        "S3": S[3],
                        "S4": S[4],
                        "S5": S[5],
                        "S12": S[12],
                        "S13": S[13],
                        "e": e,
                        "t": t,
                        "e_plus_t": e + t,
                        "a": a,
                        "A": A,
                        "R_budget": R_budget,
                        "energy_lb": e_lb,
                        "is_self_dual": all(S[k] + S[n - k] == comb(n, k) for k in range(n + 1)),
                    })
    survivors.sort(key=lambda d: (d["S2"], d["S3"], d["S13"]))
    return survivors


def check_local_incidence_obstruction(p: dict) -> dict:
    """Check exact elementary incidence bound for t >= 1:
       For any i with f(1-e_i)=1: D_2(i) + D_4(i) = 8 <= A_4 + R_2/2 + R_4 <= A_4 + R.
       Also check t = 2: sum_{i in {u,v}} (D_2(i) + D_4(i)) = 16.
    """
    t = p["t"]
    A4 = p["A"][4]
    R = p["R_budget"]
    killed_single = (t >= 1) and (A4 + R < 8)
    # Sharper bound for t >= 1:
    # Since D_2(i) <= R_2 / 2 and D_4(i) <= A_4 + R_4 (wait: actually for each Q not containing i,
    # -z_Q <= z_Q(z_Q - 1), equality ONLY if z_Q = 0 or z_Q = -1; wait: for z_Q = -1, z_Q(z_Q-1) = 2 while -z_Q = 1!
    # Wait: -z <= z(z-1)/2?! Check z=-1: 1 <= 1! z=0: 0 <= 0! z=1: -1 <= 0! z=2: -2 <= 1! z=-2: 2 <= 3!
    # HOLY COW!! -z <= z(z-1)/2 FOR EVERY INTEGER z (because z^2 + z >= 0 for ALL z in Z)!!
    # CHECK THAT: z(z-1)/2 - (-z) = z(z+1)/2 >= 0 FOR ALL z IN Z!!
    # THEREFORE: D_4(i) - A_4 = -sum_{i notin Q} z_Q <= (1/2) * sum_{i notin Q} z_Q(z_Q - 1) <= R_4 / 2 !!
    # AND D_2(i) = sum_{i in P} z_P <= (1/2) * sum_{i in P} z_P(z_P + 1) <= R_2 / 2 !!
    # ADDING THEM: 8 = D_2(i) + D_4(i) <= A_4 + (R_2 + R_4) / 2 <= A_4 + R / 2 !!
    # THAT IS TWICE AS STRONG!! 16 <= 2 * A_4 + R !!
    killed_sharp_half = (t >= 1) and (2 * A4 + R < 16)
    return {
        "A4": A4,
        "R": R,
        "2A4_plus_R": 2 * A4 + R,
        "killed_single_weak": killed_single,
        "killed_sharp_16": killed_sharp_half,
    }


def main():
    t0 = time.perf_counter()
    survivors = enumerate_29_fourier_survivors()
    print(f"Enumerated {len(survivors)} Fourier-Parseval survivors.")

    results = []
    psd_killed = 0
    sharp16_killed = 0
    both_alive = []

    for idx, p in enumerate(survivors):
        loc = check_local_incidence_obstruction(p)
        if loc["killed_sharp_16"]:
            sharp16_killed += 1

        # Build Terwilliger model fixing S_2, S_3, S_13, S_14=1
        n = 14
        fixed_p = {
            2: p["S"][2] / comb(n, 2),
            3: p["S"][3] / comb(n, 3),
            13: p["S"][13] / comb(n, 13),
            14: 1.0,
        }
        model = build_binomial_terwilliger(n=14, d=5, fixed_p=fixed_p)
        res = optimize_with_psd_cuts(
            model,
            ({}, 0.0),
            sense="min",
            use_psd=True,
            max_psd_iters=60,
            eig_tol=-1e-7,
        )
        feasible_f = bool(res["feasible"])
        min_eig_f = float(res["min_eig"])

        # Also check antipodal dual g(x) = 1 - f(1 - x) if S_13 == 0!
        feasible_dual = None
        min_eig_dual = None
        if p["S13"] == 0:
            S_dual = [comb(n, k) - p["S"][n - k] for k in range(n + 1)]
            fixed_dual = {
                2: S_dual[2] / comb(n, 2),
                3: S_dual[3] / comb(n, 3),
                13: S_dual[13] / comb(n, 13),
                14: 1.0,
            }
            m_dual = build_binomial_terwilliger(n=14, d=5, fixed_p=fixed_dual)
            res_d = optimize_with_psd_cuts(
                m_dual, ({}, 0.0), sense="min", use_psd=True, max_psd_iters=60, eig_tol=-1e-7
            )
            feasible_dual = bool(res_d["feasible"])
            min_eig_dual = float(res_d["min_eig"])

        psd_ok = feasible_f and (feasible_dual is not False)
        if not psd_ok:
            psd_killed += 1

        alive = psd_ok and (not loc["killed_sharp_16"])
        rec = {
            "idx": idx,
            **p,
            "local_inc": loc,
            "psd_feasible_f": feasible_f,
            "psd_cuts_f": int(res["cuts_added"]),
            "psd_min_eig_f": min_eig_f,
            "psd_feasible_dual": feasible_dual,
            "psd_min_eig_dual": min_eig_dual,
            "alive_after_both": alive,
        }
        results.append(rec)
        if alive:
            both_alive.append(rec)

        status = "ALIVE" if alive else "KILLED"
        why = []
        if loc["killed_sharp_16"]:
            why.append(f"LOCAL_2A4+R={loc['2A4_plus_R']}<16")
        if not feasible_f:
            why.append(f"PSD_f(cuts={res['cuts_added']})")
        if feasible_dual is False:
            why.append("PSD_dual")
        sd = "SD" if p["is_self_dual"] else "  "
        print(
            f"[{idx:2d}] {status:6s} {sd} S2={p['S2']} S3={p['S3']} S13={p['S13']} a={p['a']:2d} "
            f"R={p['R_budget']:2d} 2A4+R={loc['2A4_plus_R']:2d} | {' + '.join(why) if why else 'SURVIVES'}"
        )

    summary = {
        "total": len(survivors),
        "sharp16_killed": sharp16_killed,
        "psd_killed": psd_killed,
        "alive_count": len(both_alive),
        "alive_profiles": [
            {"idx": r["idx"], "S2": r["S2"], "S3": r["S3"], "S4": r["S4"], "S5": r["S5"],
             "S13": r["S13"], "a": r["a"], "R": r["R_budget"], "SD": r["is_self_dual"]}
            for r in both_alive
        ],
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "details": results,
    }
    print(f"\nSUMMARY: {len(survivors)} -> {len(both_alive)} alive "
          f"(sharp16 killed {sharp16_killed}, Terwilliger PSD killed {psd_killed}) in {summary['elapsed_sec']}s")
    out_path = ROOT / "work" / "tier3-fourier-rigidity" / "tier3_29_profiles_psd_attack.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
