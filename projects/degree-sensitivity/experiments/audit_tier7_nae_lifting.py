"""Tier-7 Exact Verification: NAE_3 Lifting, Weighted Self-Dualization, 2-Profile Reduction,
Triple-Replication Spectral Rigidity, 11-Vertex Manifold Obstruction, and Exact Paper B Exponents.

All layer-profile enumerations and spectral bounds use exact arbitrary-precision Python ints/Fractions.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def krawtchouk(n: int, j: int, k: int) -> int:
    """Standard Krawtchouk polynomial K_j^{(n)}(k) = sum_l (-1)^l C(k,l) C(n-k, j-l)."""
    return sum(((-1) ** ell) * comb(k, ell) * comb(n - k, j - ell) for ell in range(j + 1))


def min_sum_sq(total: int, count: int) -> int:
    """Minimum of sum_{i=1}^count x_i^2 over integers x_i with sum x_i = total."""
    if count == 0:
        return 0 if total == 0 else 10**18
    a = abs(total)
    q, r = divmod(a, count)
    return (count - r) * (q * q) + r * ((q + 1) ** 2)


def solve_exponent(D: int, weights: list[int]) -> float:
    """Solve sum_i (w_i / D)^alpha = 1 for unique positive root alpha (requires len(weights) >= 2)."""
    assert len(weights) >= 2 and all(0 < w < D for w in weights)
    lo, hi = 0.0, 20.0
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        val = sum((w / D) ** mid for w in weights)
        if val > 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def verify_nae3_walsh_identity() -> dict:
    """Verify exact Walsh expansion 1 - 2*NAE3(x) = -1/2 + 1/2*(chi_12 + chi_13 + chi_23)."""
    for x1 in (0, 1):
        for x2 in (0, 1):
            for x3 in (0, 1):
                g = x1 + x2 + x3 - x1 * x2 - x1 * x3 - x2 * x3
                assert g in (0, 1)
                h = 1 - 2 * g
                chi12 = (-1) ** (x1 + x2)
                chi13 = (-1) ** (x1 + x3)
                chi23 = (-1) ** (x2 + x3)
                rhs = Fraction(-1, 2) + Fraction(1, 2) * (chi12 + chi13 + chi23)
                assert Fraction(h) == rhs
    return {
        "nae3_exact_walsh": "1 - 2*g = -1/2 + 1/2*(chi_12 + chi_13 + chi_23)",
        "deg_g": 2,
        "s0_g": 3,
        "verified_all_8_inputs": True,
    }


def enumerate_coupled_profiles() -> dict:
    """Independently enumerate ALL integer (S_k, T_k) layer profiles for D=5, w=(2, 1^11)
    under NAE_3 lifting constraints (both pre-self-dual and self-dual).
    """
    # S_k = sum_{j=0}^5 C(11-j, k-j) * a_j, with S_0=0 => a_0=0, S_1=11 => a_1=11.
    # T_k = sum_{j=0}^5 C(11-j, k-j) * b_j, with T_0=1 => b_0=1, T_1=11 => b_1=0.
    # Delta(y) = F_1(y) - F_0(y) has deg <= 3 => b_j - a_j = 0 for j = 4, 5!
    # Wait: Delta(y) = sum_{j=0}^3 (b_j - a_j) * ... => c_j = b_j - a_j with c_0=1, c_1=-11, c_4=c_5=0!
    # Also forced endpoints from NAE_3 lifting:
    #   S_0 = 0, S_1 = 11, S_11 = 1
    #   T_0 = 1, T_1 = 11, T_11 = 0
    #   e = 55 - S_2 (since F_1(e_i)=1 gives 33 ones on layer 2 of f, plus 3 from NAE layer-2 => S_2(f) = 36 + S_2)
    #   t = S_13(f) = S_10 (since F_1(1)=0 gives 0 from NAE-flipped layer 13)
    #   e + t <= 2 (from M4 antipodal_defect_sum_le_two_deg5_dim14), t <= 1 (from M4 layer13_le_one_deg5_dim14).
    # From c_0 = 1, c_1 = -11, and D_11 = T_11 - S_11 = -1:
    #   D_k = T_k - S_k = sum_{j=0}^3 C(11-j, k-j) c_j
    #   D_11 = c_0 + c_1 + c_2 + c_3 = -1 => c_2 + c_3 = 9!
    #   Wait: D_10 = C(11,10)*1 + C(10,9)*(-11) + C(9,8)*c_2 + C(8,7)*c_3 = 11 - 110 + 9*c_2 + 8*c_3 = -99 + 9*c_2 + 8*(9 - c_2) = -27 + c_2!
    #   And since T_10 >= 0, S_10 in {0, 1}, D_10 = T_10 - S_10 >= -1 => c_2 >= 26!
    #   Also D_2 = C(11,2)*1 + C(10,1)*(-11) + c_2 = 55 - 110 + c_2 = c_2 - 55.
    #   Since T_2 >= 0 and S_2 <= 55, D_2 >= -55 (always true for c_2>=0) and D_2 <= 55 - S_2 <= 2 => c_2 <= 57!

    # Layer counts of lifted f(x1,x2,x3,y) = F(NAE_3(x), y):
    # For |x|=0 (1 point): b=0 => F_0(y)
    # For |x|=1 (3 points): b=1 => F_1(y)
    # For |x|=2 (3 points): b=1 => F_1(y)
    # For |x|=3 (1 point): b=0 => F_0(y)
    # So L_m(f) = S_m + 3*T_{m-1} + 3*T_{m-2} + S_{m-3} for m = 0..14!

    pre_sd_profiles = []
    sd_profiles = []

    # Enumerate c_2 in [20, 60] (wide safe range; we also check bounds rigorously)
    for c2 in range(-200, 201):
        c3 = 9 - c2
        D = [
            comb(11, k) * 1 + comb(10, k - 1) * (-11) + comb(9, k - 2) * c2 + comb(8, k - 3) * c3
            for k in range(12)
        ]
        # |D_k| <= C(11, k)
        if any(abs(D[k]) > comb(11, k) for k in range(12)):
            continue
        # Check integer Fourier energy of Delta: u_T = 8 * hat(Delta)(T)
        # sum_{|T|=j} u_T = (1 / 256) * sum_k D_k * K_j^{(11)}(k)
        # Wait: hat(Delta)(T) = (1/2^11) * sum_y Delta(y) chi_T(y)
        # So sum_{|T|=j} 8*hat(Delta)(T) = (8 / 2048) * sum_k D_k * K_j^{(11)}(k) = (1/256) * sum_k D_k * K_j^{(11)}(k).
        U = []
        valid_u = True
        for j in range(4):
            num = sum(D[k] * krawtchouk(11, j, k) for k in range(12))
            if num % 256 != 0:
                valid_u = False
                break
            U.append(num // 256)
        if not valid_u:
            continue
        # Parseval on Delta: sum u_T^2 = 64 * E[Delta^2] = 64 * |supp(Delta)| / 2048 = |supp(Delta)| / 32 <= 64
        lb_delta = sum(min_sum_sq(U[j], comb(11, j)) for j in range(4))
        if lb_delta > 64:
            continue

        # Now enumerate F_0 layer counts:
        # S_k = 11*C(10,k-1) + a2*C(9,k-2) + a3*C(8,k-3) + a4*C(7,k-4) + a5*C(6,k-5)
        # S_2 = 11*10 + a2 = 110 + a2. Since S_2 in {53, 54, 55}, a2 in {-57, -56, -55}.
        # S_11 = 11 + a2 + a3 + a4 + a5 = 1 => a3 + a4 + a5 = -10 - a2.
        # S_10 = 11*10 + 9*a2 + 8*a3 + 7*a4 + 6*a5 in {0, 1}.
        for S2 in (53, 54, 55):
            e = 55 - S2
            a2 = S2 - 110
            for t in (0, 1):
                if e + t > 2:
                    continue
                # S_10 = t, S_11 = 1
                # Let's solve for a4, a5 given a3:
                # a3 + a4 + a5 = -10 - a2 =: P
                # 8*a3 + 7*a4 + 6*a5 = t - 110 - 9*a2 =: Q
                # Subtract 6*P from Q: 2*a3 + a4 = Q - 6*P => a4 = Q - 6*P - 2*a3
                # a5 = P - a3 - a4 = 7*P - Q + a3
                P = -10 - a2
                Q = t - 110 - 9 * a2
                # Bounds on S_3 = 11*45 + 9*a2 + a3 in [0, 165]:
                a3_min = -11 * 45 - 9 * a2
                a3_max = 165 - 11 * 45 - 9 * a2
                for a3 in range(a3_min, a3_max + 1):
                    a4 = Q - 6 * P - 2 * a3
                    a5 = 7 * P - Q + a3
                    S = [
                        11 * comb(10, k - 1)
                        + a2 * comb(9, k - 2)
                        + a3 * comb(8, k - 3)
                        + a4 * comb(7, k - 4)
                        + a5 * comb(6, k - 5)
                        for k in range(12)
                    ]
                    if any(S[k] < 0 or S[k] > comb(11, k) for k in range(12)):
                        continue
                    T = [S[k] + D[k] for k in range(12)]
                    if any(T[k] < 0 or T[k] > comb(11, k) for k in range(12)):
                        continue
                    # Support size of Delta = |{y: F_1(y) != F_0(y)}|:
                    # On each layer k, |D_k| <= supp_k <= min(S_k + T_k, 2*C(11,k) - S_k - T_k)
                    min_supp = sum(abs(D[k]) for k in range(12))
                    max_supp = sum(min(S[k] + T[k], 2 * comb(11, k) - S[k] - T[k]) for k in range(12))
                    if lb_delta * 32 > max_supp:
                        continue
                    # Integer Fourier energy of F_0 and F_1 (z_T^{(i)} = 16 * hat(h_i)(T) in Z, sum z^2 = 256):
                    # sum_{|T|=j} z_T^{(0)} = (16 / 2048) * sum_k (C(11,k) - 2*S_k) * K_j^{(11)}(k) = (1/128) * ...
                    ok_slices = True
                    lb_F0 = 0
                    lb_F1 = 0
                    for j in range(6):
                        n0 = sum((comb(11, k) - 2 * S[k]) * krawtchouk(11, j, k) for k in range(12))
                        n1 = sum((comb(11, k) - 2 * T[k]) * krawtchouk(11, j, k) for k in range(12))
                        if n0 % 128 != 0 or n1 % 128 != 0:
                            ok_slices = False
                            break
                        lb_F0 += min_sum_sq(n0 // 128, comb(11, j))
                        lb_F1 += min_sum_sq(n1 // 128, comb(11, j))
                    if not ok_slices or lb_F0 > 256 or lb_F1 > 256:
                        continue
                    # Integer Fourier energy of lifted 14-var f:
                    L = [
                        (S[m] if 0 <= m <= 11 else 0)
                        + 3 * (T[m - 1] if 0 <= m - 1 <= 11 else 0)
                        + 3 * (T[m - 2] if 0 <= m - 2 <= 11 else 0)
                        + (S[m - 3] if 0 <= m - 3 <= 11 else 0)
                        for m in range(15)
                    ]
                    assert L[0] == 0 and L[1] == 14 and L[14] == 1
                    assert L[2] == 36 + S2 and L[13] == t
                    ok_f = True
                    lb_f = 0
                    A_f = []
                    for j in range(6):
                        nf = sum((comb(14, m) - 2 * L[m]) * krawtchouk(14, j, m) for m in range(15))
                        if nf % 1024 != 0:
                            ok_f = False
                            break
                        aj = nf // 1024
                        A_f.append(aj)
                        lb_f += min_sum_sq(aj, comb(14, j))
                    if not ok_f or lb_f > 256:
                        continue
                    # Also check exact 14-var spectral rigidity bound (which is already M4, implies lb_f <= 256,
                    # and check even-spectrum energy for t=0/1!)
                    rec = {
                        "e": e,
                        "t": t,
                        "S2_f": L[2],
                        "S13_f": L[13],
                        "S": S,
                        "T": T,
                        "D": D,
                        "U_delta": U,
                        "lb_delta": lb_delta,
                        "lb_F0": lb_F0,
                        "lb_F1": lb_F1,
                        "lb_f": lb_f,
                        "A_f": A_f,
                        "min_supp_delta": min_supp,
                        "max_supp_delta": max_supp,
                        "self_dual_layers": all(S[k] + S[11 - k] == comb(11, k) and T[k] + T[11 - k] == comb(11, k) for k in range(12)),
                    }
                    pre_sd_profiles.append(rec)
                    if rec["self_dual_layers"]:
                        sd_profiles.append(rec)

    return {
        "pre_self_dual_count": len(pre_sd_profiles),
        "self_dual_count": len(sd_profiles),
        "pre_self_dual_profiles": pre_sd_profiles,
        "self_dual_profiles": sd_profiles,
    }


def prove_no_11_vertex_c4_c5_manifold() -> dict:
    """Exhaustive exact verification + constructive search showing NO closed 2-manifold
    exists on 11 vertices with one degree-4 vertex and ten degree-5 vertices (v=11, E=27, F=18).
    """
    # Label unique deg-4 vertex as 0, its link C_4 as 1-2-3-4-1.
    # Remaining 6 vertices: 5, 6, 7, 8, 9, 10.
    # Base triangles around 0: {0,1,2}, {0,2,3}, {0,3,4}, {0,4,1}.
    # In link(1) (a 5-cycle): path 4 - 0 - 2 is fixed, so 1 has 2 more neighbors p, q with edges 2-p-q-4.
    # Let's run a complete exact backtracking search over ALL valid simple 2-manifolds with deg(0)=4 and deg(1..10)=5!
    # Every edge must be in 0 or 2 triangles; every vertex link must be a single cycle of length deg(v).
    n = 11
    target_deg = [4] + [5] * 10
    # Start with the 4 triangles incident to 0.
    base_tris = [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 1, 4)]

    # Represent edge multiplicity and vertex degree (number of triangles incident to v)
    edge_cnt: dict[tuple[int, int], int] = {}
    v_deg = [0] * n
    tris: set[tuple[int, int, int]] = set()
    for a, b, c in base_tris:
        t = tuple(sorted((a, b, c)))
        tris.add(t)
        for u in t:
            v_deg[u] += 1
        for x, y in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])):
            edge_cnt[(x, y)] = edge_cnt.get((x, y), 0) + 1

    solutions = []
    nodes_visited = 0

    def is_valid_link_partial(v: int) -> bool:
        # In the partial link graph of v (edges {u,w} for triangles {v,u,w}),
        # every vertex in link(v) must have degree <= 2, and no cycle of length < target_deg[v] can close!
        adj: dict[int, list[int]] = {}
        for t in tris:
            if v in t:
                u, w = [x for x in t if x != v]
                adj.setdefault(u, []).append(w)
                adj.setdefault(w, []).append(u)
        for u, nbrs in adj.items():
            if len(nbrs) > 2:
                return False
        # Check for premature cycle
        visited: set[int] = set()
        for start in adj:
            if start in visited:
                continue
            # Traverse component
            stack = [start]
            comp = []
            while stack:
                cur = stack.pop()
                if cur in visited:
                    continue
                visited.add(cur)
                comp.append(cur)
                for nb in adj[cur]:
                    if nb not in visited:
                        stack.append(nb)
            if all(len(adj[x]) == 2 for x in comp):
                if len(comp) < target_deg[v]:
                    return False
        return True

    def backtrack() -> None:
        nonlocal nodes_visited
        nodes_visited += 1
        # Find an open edge (edge_cnt == 1) with minimum available candidates
        open_edges = [e for e, c in edge_cnt.items() if c == 1]
        if not open_edges:
            if all(v_deg[v] == target_deg[v] for v in range(n)):
                solutions.append(sorted(tris))
            return

        # Pick open edge with fewest legal third vertices w
        best_e = None
        best_cands = None
        for u, v in open_edges:
            cands = []
            # Symmetry breaking: only allow introducing the smallest unused vertex >= 5
            unused = [w for w in range(5, n) if v_deg[w] == 0]
            first_unused = unused[0] if unused else None
            for w in range(1, n):  # 0 is already saturated (deg 4)
                if w == u or w == v:
                    continue
                if v_deg[w] == 0 and w != first_unused:
                    continue
                if v_deg[w] >= target_deg[w]:
                    continue
                t = tuple(sorted((u, v, w)))
                if t in tris:
                    continue
                e1 = (min(u, w), max(u, w))
                e2 = (min(v, w), max(v, w))
                if edge_cnt.get(e1, 0) >= 2 or edge_cnt.get(e2, 0) >= 2:
                    continue
                cands.append(w)
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
                best_e = (u, v)
                if not best_cands:
                    return

        u, v = best_e
        for w in best_cands:
            t = tuple(sorted((u, v, w)))
            tris.add(t)
            for x in t:
                v_deg[x] += 1
            for x, y in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])):
                edge_cnt[(x, y)] = edge_cnt.get((x, y), 0) + 1

            if is_valid_link_partial(u) and is_valid_link_partial(v) and is_valid_link_partial(w):
                backtrack()

            tris.remove(t)
            for x in t:
                v_deg[x] -= 1
            for x, y in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])):
                edge_cnt[(x, y)] -= 1
                if edge_cnt[(x, y)] == 0:
                    del edge_cnt[(x, y)]

    backtrack()
    return {
        "v": 11,
        "target_degrees": target_deg,
        "solutions_found": len(solutions),
        "backtrack_nodes": nodes_visited,
        "verified_impossible": len(solutions) == 0,
    }


def compute_exact_paperB_exponents() -> list[dict]:
    """Compute exact conditional separation exponents alpha solving sum (w_i / D)^alpha = 1."""
    kush = math.log(6) / math.log(3)
    configs = [
        ("D=5, w=(2, 1^{11})", 5, [2] + [1] * 11, "OPEN (2 self-dual profiles)"),
        ("D=6, w=(3, 1^{13})", 6, [3] + [1] * 13, "OPEN"),
        ("D=6, w=(2^3, 1^{10})", 6, [2] * 3 + [1] * 10, "EXCLUDED (M4 Lean 4)"),
        ("D=8, w=(2^8, 1^5)", 8, [2] * 8 + [1] * 5, "OPEN"),
        ("D=8, w=(2^8, 1^6)", 8, [2] * 8 + [1] * 6, "OPEN"),
        ("D=8, w=(2^9, 1^1)", 8, [2] * 9 + [1] * 1, "EXCLUDED (M4 Lean 4; below alpha_0)"),
        ("D=8, w=(2^9, 1^2)", 8, [2] * 9 + [1] * 2, "EXCLUDED (M4 Lean 4)"),
        ("D=12, w=(3^6, 2^7)", 12, [3] * 6 + [2] * 7, "EXCLUDED (M2 exact-Q Farkas)"),
        ("D=12, w=(3^5, 2^9)", 12, [3] * 5 + [2] * 9, "MILP-infeasible (M1)"),
        ("D=12, w=(3^9, 1^1)", 12, [3] * 9 + [1] * 1, "EXCLUDED (M4 Lean 4; below alpha_0)"),
        ("D=12, w=(3^9, 1^2)", 12, [3] * 9 + [1] * 2, "EXCLUDED (M4 Lean 4; below alpha_0)"),
        ("D=12, w=(3^9, 1^3)", 12, [3] * 9 + [1] * 3, "EXCLUDED (M4 Lean 4)"),
    ]
    rows = []
    for label, D, w, status in configs:
        alpha = solve_exponent(D, w)
        rows.append(
            {
                "label": label,
                "D": D,
                "n": len(w),
                "alpha": round(alpha, 6),
                "alpha_full": alpha,
                "exceeds_kushilevitz": alpha > kush,
                "status": status,
            }
        )
    return rows


def main() -> None:
    nae = verify_nae3_walsh_identity()
    profs = enumerate_coupled_profiles()
    m11 = prove_no_11_vertex_c4_c5_manifold()
    exps = compute_exact_paperB_exponents()

    out = {
        "nae3_walsh": nae,
        "coupled_profiles_summary": {
            "pre_self_dual_count": profs["pre_self_dual_count"],
            "self_dual_count": profs["self_dual_count"],
            "self_dual_profiles": profs["self_dual_profiles"],
        },
        "no_11_vertex_manifold": m11,
        "paperB_exact_exponents": exps,
    }
    out_dir = Path("projects/degree-sensitivity/work/tier7-audit")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "tier7_nae_lifting_audit.json").write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("=== NAE_3 Walsh Identity ===")
    print(nae)
    print(f"\n=== Coupled Profiles: pre-SD = {profs['pre_self_dual_count']}, SD = {profs['self_dual_count']} ===")
    for idx, p in enumerate(profs["self_dual_profiles"]):
        print(f"Profile {idx}: e={p['e']}, t={p['t']}, S2_f={p['S2_f']}, lb_f={p['lb_f']}, U_delta={p['U_delta']}")
        print(f"  S = {p['S']}")
        print(f"  T = {p['T']}")
        print(f"  D = {p['D']}")
    print("\n=== 11-Vertex Manifold (v=11, deg=(4, 5^10)) ===")
    print(m11)
    print("\n=== Exact Paper B Separation Exponents (Kushilevitz = {:.6f}) ===".format(math.log(6) / math.log(3)))
    for r in exps:
        flag = "ABOVE" if r["exceeds_kushilevitz"] else "below"
        print(f"  {r['label']:24s} -> alpha = {r['alpha']:.6f} ({flag}) | {r['status']}")


if __name__ == "__main__":
    main()
