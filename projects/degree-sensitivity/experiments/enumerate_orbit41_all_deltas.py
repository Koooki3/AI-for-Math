"""Exhaustively enumerate ALL valid Delta functions in the sole surviving orbit:
  Orbit #41: u1 = [-2, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1], t1 = (0, 1, 3), t2 = (0, 2, 3)
up to isomorphism (stabilizer S_2({1,2}) x S_7({4..10})), AND verify exact integer-Walsh Farkas
refutation of F_0 lifting for EVERY SINGLE ONE!
"""

from __future__ import annotations

import itertools
import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

import attack_tier7_profileA_R4_and_R6_lift as a7
import classify_tier7_delta_profileB_and_A as c7
import solve_tier7_R6_sole_survivor as s7


N = 11
TRIPLES = c7.TRIPLES
TRIPLE_IDX = c7.TRIPLE_IDX
PAIRS = c7.PAIRS
PAIR_IDX = c7.PAIR_IDX


def canonical_orbit41_pos_tris(pos_tris: list[tuple[int, int, int]]) -> tuple[tuple[int, int, int], ...]:
    """Exact canonical form of the 20 (+1) triples under the full stabilizer S_2({1,2}) x S_7({4..10})!
    Size of stabilizer is only 2 * 7! = 10,080 — fast exact canonicalization!
    """
    best = None
    # Pre-split into vertex masks for speed? 10,080 * 20 = 200k ops -> < 0.05s!
    for swap12 in (False, True):
        m1, m2 = (2, 1) if swap12 else (1, 2)
        # First narrow permutations of {4..10} by vertex degree profile on (0, m1, m2, 3)!
        # Actually, compute a vertex color for each v in 4..10: tuple of which of {0, m1, m2, 3} it shares a pos_tri with!
        # Wait: even simpler, 7! = 5040 is tiny! Just partition 4..10 by (deg in pos_tris, nbrs in {0, m1, m2, 3})!
        pos_set = set(pos_tris)
        # Compute signature for each v in 4..10:
        # (does {0,m1,v}, {0,m2,v}, {0,3,v}, {m1,m2,v}, {m1,3,v}, {m2,3,v} appear in pos_set,
        #  count of pos_tris containing {0,v}, {m1,v}, {m2,v}, {3,v})
        base_pairs = [(0, m1), (0, m2), (0, 3), (m1, m2), (m1, 3), (m2, 3)]
        buckets: dict[tuple, list[int]] = {}
        for v in range(4, 11):
            sig = tuple(tuple(sorted((a, b, v))) in pos_set for a, b in base_pairs) + tuple(
                sum(1 for t in pos_tris if x in t and v in t) for x in (0, m1, m2, 3)
            )
            buckets.setdefault(sig, []).append(v)
        sorted_sigs = sorted(buckets.keys())
        # Iterate only over permutations preserving bucket order!
        bucket_lists = [list(itertools.permutations(buckets[sg])) for sg in sorted_sigs]
        for prod in itertools.product(*bucket_lists):
            perm_4_10 = [v for grp in prod for v in grp]
            # Map perm_4_10[idx] -> 4 + idx
            mp = {0: 0, m1: 1, m2: 2, 3: 3}
            for idx, v in enumerate(perm_4_10):
                mp[v] = 4 + idx
            mapped = tuple(sorted(tuple(sorted((mp[a], mp[b], mp[c]))) for a, b, c in pos_tris))
            if best is None or mapped < best:
                best = mapped
    assert best is not None
    return best


def main() -> None:
    t1, t2 = (0, 1, 3), (0, 2, 3)
    idx1, idx2 = TRIPLE_IDX[t1], TRIPLE_IDX[t2]
    u1_fixed = [-2, 0, 0] + [-1] * 8
    u1_arr = np.array(u1_fixed, dtype=int)

    #Wait: look at the 20 (+1) triangles! Let's check what edges touch 0, 1, 2, 3!
    # In particular, by S_7({4..10}) symmetry, let's check what the degree of (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3) can be,
    # OR simply enumerate ALL valid Delta in Orbit #41 by adding a stronger symmetry-breaking constraint OR enumerating ALL solutions
    # with isomorphism-orbit cutting!
    # Wait: how many labeled solutions can exist? If Aut has size ~4-16, 10080 / 8 = 1260 labeled solutions — too many to cut one-by-one!
    # INSTEAD: break S_7({4..10}) symmetry cleanly!
    # Look at vertex 1 (u_1 = 0, d_3(1) = 4, one (-1) triangle (0,1,3) -> FIVE (+1) triangles containing 1!).
    # Wait: look at pair (0, 1): sum_{c} u_{0,1,c} = 2*dp(0,1) in {0, 2}, and u_{0,1,3} = -1,
    # so the number of (+1) triangles containing {0, 1} is 2*dp(0,1) + 1 in {1, 3}!
    # Let's break symmetry progressively on the neighbors of (0,1) and (0,2) and (0,3) in {4..10}!!
    # Let's first inspect the EXACT structure of the sample Orbit #41 solution!
    d = json.loads(Path("projects/degree-sensitivity/work/tier7-delta/R6_sole_survivor_orbits.json").read_text(encoding="utf-8"))
    s0 = d["survivors"][0]
    pos0 = [tuple(t) for t, v in s0["u3_nonzero"] if v == 1]
    print("=== Sample Orbit #41 Solution Structure ===")
    for p in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
        c_list = [x for t in pos0 if p[0] in t and p[1] in t for x in t if x not in p]
        print(f"  pos_tris containing {p}: third verts = {sorted(c_list)}")

    # Even cleaner: enumerate ALL possible (d01, d02, d03, d12, d13, d23) pair-degree tuples on {0,1,2,3}
    # AND for each, break S_7({4..10}) symmetry by lexicographically ordering the 7 vertices' incidence bitmasks
    # on {0,1,2,3} pairs — NO! We can add exact lex-order symmetry breaking on {4..10} directly in MILP!
    # Let's add lex ordering on {4,5,6,7,8,9,10}:
    # Define an integer weight for each v in 4..10 based on the 6 triangles {a,b,v} with a<b in {0,1,2,3}:
    #   score(v) = 32*z_{0,1,v} + 16*z_{0,2,v} + 8*z_{0,3,v} + 4*z_{1,2,v} + 2*z_{1,3,v} + 1*z_{2,3,v}
    # Requiring score(4) >= score(5) >= score(6) >= score(7) >= score(8) >= score(9) >= score(10)
    # is 100% LOSSLESS under S_7({4..10})!
    # AND requiring deg(0,1) >= deg(0,2) (or score_1 >= score_2) breaks S_2({1,2})!
    free_triples = [k for k in range(len(TRIPLES)) if k != idx1 and k != idx2]
    ft_map = {k: pos for pos, k in enumerate(free_triples)}
    n_z = len(free_triples)
    n_dp = len(PAIRS)
    n_w3 = len(TRIPLES)
    n_base = n_z + n_dp + n_w3

    rows: list[tuple[dict[int, float], float, float]] = []
    rows.append(({pos: 1.0 for pos in range(n_z)}, 20.0, 20.0))
    for i in range(N):
        rhs = 4 - u1_fixed[i] + (1 if i in t1 else 0) + (1 if i in t2 else 0)
        rows.append(({ft_map[k]: 1.0 for k in free_triples if i in TRIPLES[k]}, float(rhs), float(rhs)))
    for p_i, (a, b) in enumerate(PAIRS):
        rhs = (1 if (a in t1 and b in t1) else 0) + (1 if (a in t2 and b in t2) else 0)
        r = {n_z + p_i: -2.0}
        for k in free_triples:
            if a in TRIPLES[k] and b in TRIPLES[k]:
                r[ft_map[k]] = 1.0
        rows.append((r, float(rhs), float(rhs)))
    for k, (a, b, c) in enumerate(TRIPLES):
        r = {
            n_z + PAIR_IDX[(a, b)]: 1.0,
            n_z + PAIR_IDX[(a, c)]: 1.0,
            n_z + PAIR_IDX[(b, c)]: 1.0,
            n_z + n_dp + k: -1.0,
        }
        if k == idx1 or k == idx2:
            rows.append((r, 1.0, 1.0))
        else:
            r[ft_map[k]] = -1.0
            rows.append((r, 2.0, 2.0))
    rows.append(({n_z + n_dp + k: 1.0 for k in range(n_w3)}, -105.0, -105.0))

    # Lossless S_2({1,2}) breaking: dp(0,1) >= dp(0,2)
    rows.append(({n_z + PAIR_IDX[(0, 1)]: 1.0, n_z + PAIR_IDX[(0, 2)]: -1.0}, 0.0, np.inf))

    # Lossless S_7({4..10}) lex breaking via score(v) = 32*z_{0,1,v} + 16*z_{0,2,v} + 8*z_{0,3,v} + 4*z_{1,2,v} + 2*z_{1,3,v} + z_{2,3,v}
    base_pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    wts = [32.0, 16.0, 8.0, 4.0, 2.0, 1.0]
    for v in range(4, 10):
        r: dict[int, float] = {}
        for bp, w in zip(base_pairs, wts):
            k1 = TRIPLE_IDX[tuple(sorted((bp[0], bp[1], v)))]
            k2 = TRIPLE_IDX[tuple(sorted((bp[0], bp[1], v + 1)))]
            r[ft_map[k1]] = r.get(ft_map[k1], 0.0) + w
            r[ft_map[k2]] = r.get(ft_map[k2], 0.0) - w
        rows.append((r, 0.0, np.inf))

    lb = np.zeros(n_base, dtype=float)
    ub = np.ones(n_base, dtype=float)
    lb[n_z + n_dp :] = -1.0

    W5, _ = a7.build_odd_deg5_walsh_matrix()
    added_y: list[int] = []
    added_y_set: set[int] = set()
    labeled_cuts: list[list[int]] = []  # indices of the 20 (+1) free triples in each excluded solution
    iso_classes: dict[tuple, dict] = {}
    t0 = time.time()

    while True:
        n_vars = n_base + len(added_y)
        cur_lb = np.concatenate([lb, -np.ones(len(added_y))])
        cur_ub = np.concatenate([ub, np.ones(len(added_y))])
        n_rows = len(rows) + len(added_y) + len(labeled_cuts)
        A = lil_matrix((n_rows, n_vars), dtype=float)
        r_lo = np.empty(n_rows, dtype=float)
        r_hi = np.empty(n_rows, dtype=float)
        rp = 0
        for rdict, lo_v, hi_v in rows:
            for col, val in rdict.items():
                A[rp, col] = val
            r_lo[rp] = lo_v
            r_hi[rp] = hi_v
            rp += 1
        for y_pos, y_idx in enumerate(added_y):
            w_row = c7.W_MAT[y_idx]
            const_val = int(np.dot(w_row[:N], u1_arr)) - int(w_row[N + idx1]) - int(w_row[N + idx2])
            for pos, k in enumerate(free_triples):
                A[rp, pos] = float(w_row[N + k])
            A[rp, n_base + y_pos] = -8.0
            r_lo[rp] = float(-const_val)
            r_hi[rp] = float(-const_val)
            rp += 1
        for cut_pos_list in labeled_cuts:
            for pos in cut_pos_list:
                A[rp, pos] = 1.0
            r_lo[rp] = -np.inf
            r_hi[rp] = 19.0
            rp += 1

        res = milp(
            c=np.zeros(n_vars),
            integrality=np.ones(n_vars, dtype=int),
            bounds=Bounds(cur_lb, cur_ub),
            constraints=LinearConstraint(A.tocsc(), r_lo, r_hi),
            options={"disp": False, "time_limit": 60.0},
        )
        if not res.success:
            st = "EXHAUSTED" if res.status == 2 else f"STATUS_{res.status}"
            print(f"\nSearch finished: {st} | total labeled found={len(labeled_cuts)} | iso_classes={len(iso_classes)} | elapsed={time.time()-t0:.2f}s")
            break

        x = np.rint(res.x).astype(int)
        u3 = np.zeros(len(TRIPLES), dtype=int)
        u3[idx1] = -1
        u3[idx2] = -1
        pos_positions = []
        pos_tris = []
        for pos, k in enumerate(free_triples):
            if x[pos] == 1:
                u3[k] = 1
                pos_positions.append(pos)
                pos_tris.append(TRIPLES[k])
        ok, n_bad, vals = c7.check_delta_full(u1_arr, u3)
        if ok:
            labeled_cuts.append(pos_positions)
            canon = canonical_orbit41_pos_tris(pos_tris)
            if canon not in iso_classes:
                u3_nz = [(list(TRIPLES[k]), int(u3[k])) for k in range(len(TRIPLES)) if u3[k] != 0]
                farkas = s7.exact_farkas_certificate_for_delta(u1_fixed, u3_nz, W5)
                iso_classes[canon] = {
                    "class_id": len(iso_classes),
                    "u1": u1_fixed,
                    "u3_nonzero": u3_nz,
                    "farkas": farkas,
                }
                print(f"  NEW ISO CLASS #{len(iso_classes)-1} (labeled #{len(labeled_cuts)}): Farkas={farkas}")
            else:
                if len(labeled_cuts) % 10 == 0:
                    print(f"    (labeled #{len(labeled_cuts)} duplicate of existing {len(iso_classes)} iso classes)")
            if len(labeled_cuts) >= 200:
                print("  Hit 200 labeled cap — add finer lex breaking if needed!")
                break
        else:
            bad_idxs = np.where((vals != -8) & (vals != 0) & (vals != 8))[0]
            dist = np.minimum(np.abs(vals[bad_idxs]), np.minimum(np.abs(vals[bad_idxs] - 8), np.abs(vals[bad_idxs] + 8)))
            order = bad_idxs[np.argsort(-dist)]
            added_now = 0
            for y_idx in order:
                yi = int(y_idx)
                if yi not in added_y_set:
                    added_y_set.add(yi)
                    added_y.append(yi)
                    added_now += 1
                    if added_now >= 24:
                        break
            if added_now == 0:
                raise RuntimeError("No new violated y!")

    out_path = Path("projects/degree-sensitivity/work/tier7-delta/orbit41_complete_iso_classes.json")
    out_path.write_text(
        json.dumps(
            {
                "labeled_found": len(labeled_cuts),
                "iso_class_count": len(iso_classes),
                "all_farkas_certified": all(v["farkas"].get("certified", False) for v in iso_classes.values()),
                "classes": list(iso_classes.values()),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"Saved to {out_path}")


if __name__ == "__main__":
    main()
