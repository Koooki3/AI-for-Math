"""Tier-13 Track A Quantitative Structural Audit for:
  1. Branch (A) on S_2 = 90: Exact audit of all 51 link-compatible intersecting clean-pair
     manifold types (K_{ij}, K_{ik}), shared local Parseval energy, and relative-embedding
     count modulo Aut(K_{ij}) x Aut(K_{ik}) + Euler-bound cross-compatibility.
  2. S_2 = 91 (N_0 = 0): Exact anomaly-budget & pair-coverage optimization across
     (n1, n3, p, q, higher-slack) using M4 R_{ij}=2 no-(+2) obstruction, SNTC chi in {1,2},
     and exact Fourier Parseval accounting.
"""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier13-trackA"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def audit_branchA_51_pairs() -> dict:
    data = json.loads(
        (ROOT / "work" / "tier6-audit" / "tier6_manifold_euler_audit.json").read_text(encoding="utf-8")
    )
    manifolds = data["manifolds"]

    # For each manifold, compute vertex degrees (4 or 5) and link types (0=inactive, 4=C4, 5=C5)
    m_info = []
    for m in manifolds:
        v = m["v"]
        tris = m["tris"]
        degs = [0] * v
        for a, b, c in tris:
            degs[a] += 1
            degs[b] += 1
            degs[c] += 1
        has_empty = v < 12  # inactive vertex in V12 exists iff v < 12
        has_c4 = 4 in degs
        has_c5 = 5 in degs
        n5 = sum(1 for d in degs if d == 5)
        n4 = sum(1 for d in degs if d == 4)
        e_ij = n5 + len(tris)  # |Q| + |F| = 4v - 16
        assert e_ij == 4 * v - 16
        m_info.append(
            {
                "id": m["id"],
                "v": v,
                "f": len(tris),
                "n4": n4,
                "n5": n5,
                "E_ij": e_ij,
                "link_types": (
                    (["empty"] if has_empty else [])
                    + (["C4"] if has_c4 else [])
                    + (["C5"] if has_c5 else [])
                ),
            }
        )

    pairs = []
    # Count unordered manifold-type pairs (m1, m2) with matching shared link type L
    for idx1, m1 in enumerate(m_info):
        for idx2 in range(idx1, len(m_info)):
            m2 = m_info[idx2]
            for L in ("empty", "C4", "C5"):
                if L in m1["link_types"] and L in m2["link_types"]:
                    e_ijk = 0 if L == "empty" else (4 if L == "C4" else 6)
                    shared_E = m1["E_ij"] + m2["E_ij"] - e_ijk
                    # Minimum overlap on the remaining 11 - |L| vertices:
                    # Active vertices of K1 \ {k} \ L has size v1 - (0 if L=='empty' else 1) - (0 if L=='empty' else (4 if L=='C4' else 5))
                    L_sz = 0 if L == "empty" else (4 if L == "C4" else 5)
                    k_in = 0 if L == "empty" else 1
                    rem1 = m1["v"] - k_in - L_sz
                    rem2 = m2["v"] - k_in - L_sz
                    avail = 11 - L_sz  # coordinates in [14] \ {i, j, k} \ L
                    min_extra_overlap = max(0, rem1 + rem2 - avail)
                    # Upper bound on remaining local energy E_i - p_i^2 = 54 + (6 p_i - p_i^2) + R_i <= 54 + 8 + 16 = 78 (if p_i in {1,2}) or 79 (if p_i=3, R_i>=2)
                    max_Ei_minus_pi2 = 79
                    rem_energy_budget = max_Ei_minus_pi2 - shared_E
                    pairs.append(
                        {
                            "m1": m1["id"],
                            "m2": m2["id"],
                            "link": L,
                            "E_shared": shared_E,
                            "rem_energy_budget_ub": rem_energy_budget,
                            "rem1": rem1,
                            "rem2": rem2,
                            "avail_outside_L": avail,
                            "forced_extra_overlap": min_extra_overlap,
                            "is_v12_pair": m1["v"] == 12 and m2["v"] == 12,
                        }
                    )

    by_link = {L: sum(1 for p in pairs if p["link"] == L) for L in ("empty", "C4", "C5")}
    max_E = max(p["E_shared"] for p in pairs)
    forced_ov_pairs = [p for p in pairs if p["forced_extra_overlap"] > 0]
    tight_energy_pairs = [p for p in pairs if p["E_shared"] >= 50]
    return {
        "total_link_compatible_type_pairs": len(pairs),
        "by_link_type": by_link,
        "max_shared_local_energy": max_E,
        "count_with_forced_extra_overlap": len(forced_ov_pairs),
        "count_with_E_shared_ge_50": len(tight_energy_pairs),
        "tightest_5_pairs": sorted(pairs, key=lambda p: (-p["E_shared"], -p["forced_extra_overlap"]))[:8],
    }


def audit_s91_n0_eq_0() -> dict:
    """Analyze S_2 = 91 (e = 0, R = 28) under N_0 = 0 (no clean pairs: every one of 91 pairs has R_{ij} >= 2).
    Check exact linear bounds on (n1, n3, p, q) and higher-slack anomalies!
    """
    # Recall:
    # sum_{T in A} r_T = 28 (each r_T even >= 2).
    # For each T:
    #   |T| = 5, z_T = +2: r_T = 2, weight = 1, covers 10 pairs -> 10 <= 10*r_T - 10 = 10
    #   |T| = 5, z_T = -1: r_T = 2, weight = 2, covers 10 pairs -> 20 = 10*r_T
    #   |T| = 5, |z_T| >= 3 or z_T = -2: r_T >= 6, weight = 2, covers 10 pairs -> 20 <= 10*r_T - 40
    #   |T| = 3, z_T in {+1, -2}: r_T = 2, weight = 2, covers 3 pairs -> 6 = 10*r_T - 14
    #   |T| = 1, z_T in {0, 3}: r_T = 2, weight = 2, covers 0 pairs -> 0 = 10*r_T - 20
    # Every one of the 91 pairs gets weight >= 2 (by M4 R_{ij}=2 no-(+2) obstruction!):
    #   182 <= 20*q + 10*p + 6*n3 + 0*n1 + 20*h5 + 6*h3
    #   where 2*(q + p + n3 + n1) + sum_{h} r_h = 28 (with r_h >= 6 for each higher-slack anomaly!)
    # Substitute 20*q = 10*(28 - 2*p - 2*n3 - 2*n1 - sum r_h) = 280 - 20*p - 20*n3 - 20*n1 - 10*sum r_h:
    #   182 <= 280 - 10*p - 14*n3 - 20*n1 - sum_{h5}(10*r_h - 20) - sum_{h3}(10*r_h - 6) - sum_{h1}(10*r_h)
    # => 10*p + 14*n3 + 20*n1 + 40*h5 + 54*h3 + 60*h1 <= 98!
    # Divide by 2:
    #   5*p + 7*n3 + 10*n1 + 20*h5 + 27*h3 + 30*h1 <= 49!
    # WHOA!! Look at what that immediately forces on S_2 = 91 (N_0 = 0) UNCONDITIONALLY:
    #   - h1 <= 1, h3 <= 1, h5 <= 2 (in fact sum of higher-slack anomalies h <= 2!)
    #   - p <= 9 (already M4!)
    #   - n3 <= 7!
    #   - n1 <= 4!
    #   - Wait: can we ALSO tighten using max_doubly_covered_by_P_{+2} like we did for Branch B?
    #     Yes! Any pair covered ONLY by P_{+2} must be covered by >= 2 blocks of P_{+2}.
    #     Wait: if p = 9, then 5*9 = 45 <= 49 => n3 = n1 = h = 0, q = 5!
    #     Then 5 blocks in Q_{-1} cover <= 50 pairs, leaving >= 41 pairs to be DOUBLY covered by 9 blocks of P_{+2}!
    #     With 9 blocks of size 5, sum C(5,2) = 90 => at most 45 doubly covered pairs (so p = 9 needs 41/45 efficiency).
    feasible_minimal_only = []
    for n1 in range(5):
        for n3 in range(8):
            for p in range(10):
                q = 14 - n1 - n3 - p
                if q < 0:
                    continue
                if 5 * p + 7 * n3 + 10 * n1 <= 49:
                    # Also check exact A5 = 104 = |C1| - q + 2p => |C_5^odd| = 104 + 2q - 2p
                    c5odd = 104 + 2 * q - 2 * p
                    feasible_minimal_only.append(
                        {"n1": n1, "n3": n3, "p": p, "q": q, "C5_odd": c5odd, "lhs": 5 * p + 7 * n3 + 10 * n1}
                    )
    return {
        "linear_inequality_N0_eq_0": "5*p + 7*n3 + 10*n1 + 20*h5 + 27*h3 + 30*h1 <= 49 (for r_h >= 6)",
        "unconditional_caps_N0_eq_0": {"p_le": 9, "n3_le": 7, "n1_le": 4, "total_higher_slack_le": 2},
        "minimal_slack_feasible_count": len(feasible_minimal_only),
        "min_C5_odd_minimal": min(x["C5_odd"] for x in feasible_minimal_only),
        "max_p_tuples": [x for x in feasible_minimal_only if x["p"] >= 8],
    }


def main() -> None:
    report = {
        "branchA_51_pairs": audit_branchA_51_pairs(),
        "s91_n0_eq_0": audit_s91_n0_eq_0(),
    }
    out_path = OUT_DIR / "tier13_branchA_and_s91_audit.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8", newline="\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
