"""Generate exact pseudo-Boolean (.opb) instances for ALL 6 exhaustive subcases of Profile B
(R_Delta = 2, E_Delta = 30, both d_3(e*) <= 2 and d_3(e*) = 4) and an MLDA RoundingSat + VeriPB 3.0.2
certification runner.

Every constraint is a direct, exact encoding of the Tier-7 Delta incidence + weight-<=3 3-valued
Booleanity identities:
  - u_i in {-2, -1, 0, 1}, u_t in {-1, 0, 1, 2} (one-hot binary indicators)
  - U_1 = -10, U_3 = 18
  - Vertex incidence: u_i + sum_{t ni i} u_t = 4  (for all i in [11])
  - Pair incidence:   sum_{t supseteq p} u_t - 2 * dp[p] = 0  (for all 55 pairs p)
  - Weight-3 exactness: dp(ab) + dp(ac) + dp(bc) - u_{abc} - (w3_pos[t] - w3_neg[t]) = 2,
                        w3_pos[t] + w3_neg[t] <= 1  (encoding Delta(e_a+e_b+e_c) in {-1, 0, 1})
  - Weight-3 layer sum: sum_t (w3_pos[t] - w3_neg[t]) = -105
  - Subcase slack & symmetry breaking (exhaustively partitioning all R_Delta = 2 cases:
    deg1_neg2 [u_i=-2, u_t in {0,1}], deg3_pos2 [u_i in {-1,0}, one u_t=+2],
    deg3_neg1 [u_i in {-1,0}, one u_t=-1]; note u_i=+1 is algebraically impossible since
    1 + sum_{j!=i} u_j >= 1 - 10 = -9 > -10!).
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path


N = 11
TRIPLES = list(itertools.combinations(range(N), 3))
PAIRS = list(itertools.combinations(range(N), 2))
PAIR_IDX = {p: idx for idx, p in enumerate(PAIRS)}

U1_VALS = [-2, -1, 0, 1]
U3_VALS = [-1, 0, 1, 2]


def fmt_pb_terms(terms: list[tuple[int, int]]) -> str:
    """Format list of (coeff, var_id_1based) into OPB LHS string."""
    parts = []
    for c, v in terms:
        if c == 0:
            continue
        sign = "+" if c > 0 else "-"
        parts.append(f"{sign}{abs(c)} x{v}")
    return " ".join(parts) if parts else "+0 x1"


def build_opb_for_subcase(allow_deg4_edge: bool, subcase: str) -> tuple[str, dict]:
    """Return (opb_text, metadata) for a single R_Delta = 2 subcase."""
    # 1-based variable numbering:
    # x1[i, vi]: 1 .. N*4
    # x3[t, vi]: N*4 + 1 .. N*4 + 165*4
    # dp[p]:     ... + 1 .. + 55  (binary in {0,1}; when allow_deg4_edge, dp[0] is fixed constant 2!)
    # w3p[t], w3n[t]: ... + 1 .. + 330
    def v_x1(i: int, vi: int) -> int:
        return 1 + i * 4 + vi

    base_x3 = 1 + N * 4
    def v_x3(t: int, vi: int) -> int:
        return base_x3 + t * 4 + vi

    base_dp = base_x3 + len(TRIPLES) * 4
    def v_dp(p: int) -> int:
        return base_dp + p

    base_w3 = base_dp + len(PAIRS)
    def v_w3p(t: int) -> int:
        return base_w3 + 2 * t

    def v_w3n(t: int) -> int:
        return base_w3 + 2 * t + 1

    n_vars = base_w3 + 2 * len(TRIPLES) - 1
    lines: list[str] = []

    def add_eq(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{fmt_pb_terms(terms)} = {rhs} ;")

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        lines.append(f"{fmt_pb_terms(terms)} >= {rhs} ;")

    # 1. One-hot indicators
    for i in range(N):
        add_eq([(1, v_x1(i, vi)) for vi in range(4)], 1)
    for t in range(len(TRIPLES)):
        add_eq([(1, v_x3(t, vi)) for vi in range(4)], 1)

    # 2. U_1 = -10, U_3 = 18
    add_eq([(v, v_x1(i, vi)) for i in range(N) for vi, v in enumerate(U1_VALS) if v != 0], -10)
    add_eq([(v, v_x3(t, vi)) for t in range(len(TRIPLES)) for vi, v in enumerate(U3_VALS) if v != 0], 18)

    # 3. Exact slack R_Delta = 2
    slack_terms = []
    for i in range(N):
        for vi, v in enumerate(U1_VALS):
            sl = v * (v + 1)
            if sl != 0:
                slack_terms.append((sl, v_x1(i, vi)))
    for t in range(len(TRIPLES)):
        for vi, v in enumerate(U3_VALS):
            sl = v * (v - 1)
            if sl != 0:
                slack_terms.append((sl, v_x3(t, vi)))
    add_eq(slack_terms, 2)

    # 4. Vertex incidence: u_i + sum_{t ni i} u_t = 4
    for i in range(N):
        terms = [(v, v_x1(i, vi)) for vi, v in enumerate(U1_VALS) if v != 0]
        for t_i, tri in enumerate(TRIPLES):
            if i in tri:
                for vi, v in enumerate(U3_VALS):
                    if v != 0:
                        terms.append((v, v_x3(t_i, vi)))
        add_eq(terms, 4)

    # 5. Pair incidence: sum_{t supseteq p} u_t - 2*dp[p] = 0
    # Note: if allow_deg4_edge and p_i == 0, we fix dp[0] = 2 (constant RHS = 4, and constrain binary v_dp(0) = 1).
    for p_i, (a, b) in enumerate(PAIRS):
        terms = []
        for t_i, tri in enumerate(TRIPLES):
            if a in tri and b in tri:
                for vi, v in enumerate(U3_VALS):
                    if v != 0:
                        terms.append((v, v_x3(t_i, vi)))
        if allow_deg4_edge and p_i == 0:
            add_eq(terms, 4)
            add_eq([(1, v_dp(0))], 1)
        else:
            terms.append((-2, v_dp(p_i)))
            add_eq(terms, 0)

    # 6. Weight-3 exactness: dp(ab) + dp(ac) + dp(bc) - u_{abc} - w3p[t] + w3n[t] = 2
    #    and w3p[t] + w3n[t] <= 1 (i.e. -w3p[t] - w3n[t] >= -1)
    for t_i, (a, b, c) in enumerate(TRIPLES):
        p_ab = PAIR_IDX[(a, b)]
        p_ac = PAIR_IDX[(a, c)]
        p_bc = PAIR_IDX[(b, c)]
        rhs = 2
        terms = []
        for p_idx in (p_ab, p_ac, p_bc):
            if allow_deg4_edge and p_idx == 0:
                rhs -= 2
            else:
                terms.append((1, v_dp(p_idx)))
        for vi, v in enumerate(U3_VALS):
            if v != 0:
                terms.append((-v, v_x3(t_i, vi)))
        terms.append((-1, v_w3p(t_i)))
        terms.append((1, v_w3n(t_i)))
        add_eq(terms, rhs)
        add_ge([(-1, v_w3p(t_i)), (-1, v_w3n(t_i))], -1)

    # 7. Exact weight-3 layer sum D_3 = -105
    add_eq([(1, v_w3p(t_i)) for t_i in range(len(TRIPLES))] + [(-1, v_w3n(t_i)) for t_i in range(len(TRIPLES))], -105)

    # 8. Subcase partition & symmetry breaking (exhaustive!)
    if subcase == "deg1_neg2":
        # All u_t in {0, 1}, exactly one u_i = -2
        add_eq([(1, v_x3(t, U3_VALS.index(-1))) for t in range(len(TRIPLES))] +
               [(1, v_x3(t, U3_VALS.index(2))) for t in range(len(TRIPLES))], 0)
        add_eq([(1, v_x1(i, U1_VALS.index(1))) for i in range(N)], 0)
        if not allow_deg4_edge:
            add_eq([(1, v_x1(0, U1_VALS.index(-2)))], 1)
    elif subcase == "deg3_pos2":
        add_eq([(1, v_x1(i, U1_VALS.index(-2))) for i in range(N)] +
               [(1, v_x1(i, U1_VALS.index(1))) for i in range(N)], 0)
        add_eq([(1, v_x3(t, U3_VALS.index(-1))) for t in range(len(TRIPLES))], 0)
        add_eq([(1, v_x3(t, U3_VALS.index(2))) for t in range(len(TRIPLES))], 1)
        if not allow_deg4_edge:
            add_eq([(1, v_x3(0, U3_VALS.index(2)))], 1)
    elif subcase == "deg3_neg1":
        add_eq([(1, v_x1(i, U1_VALS.index(-2))) for i in range(N)] +
               [(1, v_x1(i, U1_VALS.index(1))) for i in range(N)], 0)
        add_eq([(1, v_x3(t, U3_VALS.index(2))) for t in range(len(TRIPLES))], 0)
        add_eq([(1, v_x3(t, U3_VALS.index(-1))) for t in range(len(TRIPLES))], 1)
        if not allow_deg4_edge:
            add_eq([(1, v_x3(0, U3_VALS.index(-1)))], 1)
    else:
        raise ValueError(subcase)

    neq = sum(1 for ln in lines if " = " in ln)
    header = f"* #variable= {n_vars} #constraint= {len(lines)} #equal= {neq} intsize= 32\n"
    return header + "\n".join(lines) + "\n", {"n_vars": n_vars, "n_constraints": len(lines)}


def main() -> None:
    out_dir = Path("projects/degree-sensitivity/work/tier7-pb")
    out_dir.mkdir(parents=True, exist_ok=True)
    manifest = []
    for allow_deg4 in (False, True):
        tag = "deg4_e01" if allow_deg4 else "all_deg_le2"
        for sub in ("deg1_neg2", "deg3_pos2", "deg3_neg1"):
            name = f"profileB_R2_{tag}_{sub}"
            opb_txt, meta = build_opb_for_subcase(allow_deg4, sub)
            p = out_dir / f"{name}.opb"
            p.write_text(opb_txt, encoding="utf-8")
            manifest.append({"name": name, "allow_deg4": allow_deg4, "subcase": sub, **meta})
            print(f"Wrote {p.name}: vars={meta['n_vars']}, constraints={meta['n_constraints']}")

    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")

    # Write MLDA runner script
    runner = """#!/usr/bin/env bash
set -euo pipefail
LOCAL_DIR="/mnt/d/AI for Math/projects/degree-sensitivity/work/tier7-pb"
REMOTE_DIR="~/zihao/projects/ai-for-math/projects/degree-sensitivity/work/tier7-pb"

ssh mlda "mkdir -p $REMOTE_DIR"
scp "$LOCAL_DIR"/*.opb "mlda:$REMOTE_DIR/"

ssh mlda 'bash -s' <<'EOF'
set -euo pipefail
cd ~/zihao/projects/ai-for-math/projects/degree-sensitivity/work/tier7-pb
RSAT=$(command -v roundingsat || echo "$HOME/zihao/bin/roundingsat")
VPB=$(command -v veripb || echo "$HOME/zihao/venvs/pb/bin/veripb")
echo "Using RSAT=$RSAT VPB=$VPB"
passed=0
for f in profileB_R2_*.opb; do
  base="${f%.opb}"
  echo "=== Solving & certifying $base ==="
  "$RSAT" --proof-log="$base" "$f" | tail -n 5
  "$VPB" --check "$f" "${base}.pbp"
  passed=$((passed + 1))
done
echo "TIER7_PROFILEB_VERIPB_ALL_${passed}_PASSED"
EOF
scp "mlda:$REMOTE_DIR/*.pbp" "$LOCAL_DIR/"
"""
    (out_dir / "run_mlda_profileB_veripb.sh").write_text(runner, encoding="utf-8")
    print("Wrote run_mlda_profileB_veripb.sh")


if __name__ == "__main__":
    main()
