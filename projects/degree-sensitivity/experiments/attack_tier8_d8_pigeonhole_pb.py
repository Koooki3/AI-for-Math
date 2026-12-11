#!/usr/bin/env python3
"""Tier-8 Track B Master Attack: Exact Pigeonhole PB/SAT Reduction of D=8, w=(2^8, 1^5).

From our exact rational bi-graded Farkas duals (orth_err = 0):
  1. S_2(F_0) = sum_{|x|=2} F(x, 0) >= 26  (out of 28)
  2. S_{1,1}(F) = sum_{i=1}^8 sum_{j=1}^5 F(e_i, e_j) >= 34  (out of 40)

By exact pigeonhole over the 5 light coordinates, ANY valid D=8, w=(2^8, 1^5) Boolean function
MUST restrict to:
  - k=1: (2^8, 1^1) [512 vars]  with S_2(F_0) >= 26 and S_{1,1} >= 7   (at most 1 zero in 8)
  - k=2: (2^8, 1^2) [1024 vars] with S_2(F_0) >= 26 and S_{1,1} >= 14  (at most 2 zeros in 16)
  - k=3: (2^8, 1^3) [2048 vars] with S_2(F_0) >= 26 and S_{1,1} >= 21  (at most 3 zeros in 24)
  - k=4: (2^8, 1^4) [4096 vars] with S_2(F_0) >= 26 and S_{1,1} >= 28  (at most 4 zeros in 32)
  - k=5: (2^8, 1^5) [8192 vars] with S_2(F_0) >= 26 and S_{1,1} >= 34  (at most 6 zeros in 40)

Furthermore, we check unrestricted (2^8, 1^k) for k = 1, 2, 3, 4, 5 to locate the EXACT
existence/obstruction threshold, and run RoundingSat (with optional VeriPB proof logging if UNSAT!).
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "work" / "tier8-d8"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def write_d8_opb(
    nh: int,
    nl: int,
    opb_path: Path,
    min_s2_f0: int = 0,
    min_s11: int = 0,
    even_light: bool = False,
) -> dict[str, int]:
    """Generate exact minimal-subcube OPB for deg_{(2^nh, 1^nl)}(F) <= 8, normalized origin-sensitive."""
    # Variable index: 1-based! idx(x, y) = (y << nh) + x + 1, x in 0..2^nh-1, y in 0..2^nl-1
    n_vars = 1 << (nh + nl)

    def vid(x: int, y: int) -> int:
        return (y << nh) + x + 1

    lines: list[str] = []

    def add_eq(terms: list[tuple[int, int]], rhs: int) -> None:
        # Both >= rhs and <= rhs (in OPB: = rhs is supported directly by RoundingSat!)
        s = " ".join(f"{'+' if c >= 0 else ''}{c} x{v}" for c, v in terms)
        lines.append(f"{s} = {rhs} ;")

    def add_ge(terms: list[tuple[int, int]], rhs: int) -> None:
        s = " ".join(f"{'+' if c >= 0 else ''}{c} x{v}" for c, v in terms)
        lines.append(f"{s} >= {rhs} ;")

    # 1. Normalization & origin sensitivity
    add_eq([(1, vid(0, 0))], 0)
    for i in range(nh):
        add_eq([(1, vid(1 << i, 0))], 1)
    for j in range(nl):
        add_eq([(1, vid(0, 1 << j))], 1)

    # 2. Optional Light-Evenization F(x, ~y) = F(x, y)
    if even_light:
        ymask = (1 << nl) - 1
        for y in range(1 << nl):
            yb = ymask ^ y
            if y < yb:
                for x in range(1 << nh):
                    add_eq([(1, vid(x, y)), (-1, vid(x, yb))], 0)

    # 3. Forced lower bounds from exact rational duals + pigeonhole
    if min_s2_f0 > 0:
        terms_s2 = [(1, vid((1 << a) | (1 << b), 0)) for a in range(nh) for b in range(a + 1, nh)]
        add_ge(terms_s2, min_s2_f0)
    if min_s11 > 0:
        terms_s11 = [(1, vid(1 << i, 1 << j)) for i in range(nh) for j in range(nl)]
        add_ge(terms_s11, min_s11)

    # 4. Minimal forbidden subcube equations (exact equivalence to deg_{(2^nh, 1^nl)}(F) <= 8!)
    # Helper to emit Delta_{A, B} F(x0, y0) = 0
    def add_subcube_zero(A_bits: tuple[int, ...], B_bits: tuple[int, ...], x0: int, y0: int) -> None:
        terms: list[tuple[int, int]] = []
        na, nb = len(A_bits), len(B_bits)
        for ma in range(1 << na):
            xa = x0
            pa = 0
            for idx_a, bit_a in enumerate(A_bits):
                if (ma >> idx_a) & 1:
                    xa |= 1 << bit_a
                    pa += 1
            for mb in range(1 << nb):
                yb = y0
                pb = 0
                for idx_b, bit_b in enumerate(B_bits):
                    if (mb >> idx_b) & 1:
                        yb |= 1 << bit_b
                        pb += 1
                sign = 1 if (pa + pb) % 2 == 0 else -1
                terms.append((sign, vid(xa, yb)))
        add_eq(terms, 0)

    # Note: To avoid redundant equations (generating exact basis of forbidden monomials without
    # blowing up constraint count!), it suffices to emit Delta_{A, B} F(0, 0) = 0 for ALL (A, B)
    # with 2|A| + |B| > 8, OR minimal subcubes at ALL base points (which are MUCH shorter: len 32!).
    # Wait: for nl <= 3, minimal subcubes at ALL base points is ONLY ~500-1344 eqs of len 32!
    # For nl <= 5, emit minimal subcubes ONLY at base points where needed:
    # Actually:
    #   (5, 0) at all x0 in {0,1}^{nh-5} and all y in {0,1}^{nl} -> 56 * 8 * 2^nl eqs (for nl=1: 896; nl=2: 1792)
    # Wait: do we need ALL x0 in {0,1}^{nh-5}?
    # For deg_x(F_y) <= 4 on 8 vars, there are C(8,5)+C(8,6)+C(8,7)+C(8,8) = 56+28+8+1 = 93 forbidden monomials!
    # Wait: 56 * 8 = 448 short eqs of length 32 vs 93 eqs of length 32..256 — 448 short eqs of len 32 is TINY and
    # gives way stronger unit propagation in RoundingSat!
    # Let's count carefully for each (a, b) minimal family:
    #   (5, 0): 56 choices of A (len 5), 8 base points x0, 2^nl choices of y -> 448 * 2^nl eqs of len 32
    #   (4, 1): 70 choices of A (len 4), 16 base points x0, nl choices of b, 2^{nl-1} base y0 -> 1120 * nl * 2^{nl-1}
    # For nl = 1: 896 + 1120 = 2016 eqs (len 32) — TINY!
    # For nl = 2: 1792 + 4480 = 6272 eqs (len 32) — VERY FAST!
    # Wait: for nl >= 3, we can use ONLY x0 = 0 on larger subcubes OR all minimal base points for nl <= 2!
    # Wait: if we ONLY use x0 = 0 for ALL (A, B) with 2|A| + |B| > 8, wait: that's the exact Möbius condition
    # c_{A, B} = 0 for all 2|A| + |B| > 8! Let's check:
    #   (A, B) at (x0=0, y0=0) has 1 eq per forbidden monomial!
    #   Wait: for minimal (5,0) we want short len-32 eqs, so:
    #   - Emit ALL minimal (5,0) at ALL (x0, y0) when nl <= 2 (super short len 32!)
    #   - Also emit ALL minimal (4,1) at ALL (x0, y0) when nl <= 2 (super short len 32!)
    #   - For nl >= 3: emit ALL minimal (5,0) at x0 with |x0|<=1 and ALL y, PLUS all exact Möbius c_{A,B}=0!
    #   Wait: simpler & 100% EXACT for ALL nl <= 3: emit ALL minimal subcubes!
    #   Check nl=3: (5,0) = 3584, (4,1) = 13440, (3,3) = 56*32 = 1792 -> total 18,816 eqs (still small for RoundingSat!).
    #   Even smarter: for (5, 0) on 8 vars, you DON'T need all 8 x0's for every A! Every 6-, 7-, 8-monomial
    #   is ALREADY generated by just the 93 forbidden monomials on 8 vars!
    #   Specifically, if we emit:
    #     For each A of size 5 (56) and each y: Delta_{A, 0}(0, y) = 0 (len 32)
    #     For each A of size 6 (28) and each y: Delta_{A_5, 0}(e_6, y) = 0 (len 32!! Wait: Delta_{A_6}(0) = Delta_{A_5}(e_6) - Delta_{A_5}(0) = 0!!)
    #     For each A of size 7 (8) and each y: Delta_{A_5, 0}(e_6+e_7, y) = 0 (len 32!!)
    #     For each A of size 8 (1) and each y: Delta_{A_5, 0}(e_6+e_7+e_8, y) = 0 (len 32!!)
    #   OH!! GENIUS!! Every single one of the 93 forbidden monomials on 8 vars corresponds to ONE UNIQUE
    #   length-32 subcube equation `Delta_{first 5 bits of A}(rest of A, y) = 0`!!
    #   Verify that! By induction on |A| >= 5:
    #     Delta_A(0) = sum_{S subset rest(A)} (-1)^{|rest|-|S|} Delta_{first5(A)}(S).
    #     If Delta_{first5(A)}(S) = 0 for ALL S (which corresponds to A' = first5(A) U S having |A'| >= 5!),
    #     then Delta_A(0) = 0 iff ALL 93 equations Delta_{first5(A)}(rest(A)) = 0 hold!!
    #   AND THE SAME WORKS FOR EVERY FORBIDDEN (A, B) WITH 2|A| + |B| > 8!!
    #     Take ANY forbidden (A, B) with 2|A| + |B| > 8:
    #       - If |A| >= 5: pick first 5 bits of A as A_min, rest of A as x0, B as y0 -> length-32 eq!
    #       - Else if |A| == 4 and |B| >= 1: pick A as A_min (4 bits), first bit of B as B_min (1 bit),
    #         x0 = 0, rest of B as y0 -> length-32 eq!
    #       - Else if |A| == 3 and |B| >= 3: pick A (3 bits), first 3 bits of B (3 bits), x0 = 0, rest of B as y0 -> length-64 eq!
    #       - Else if |A| == 2 and |B| >= 5: pick A (2 bits), B (5 bits), x0 = 0, y0 = 0 -> length-128 eq!
    #   WAIT A SECOND!! Check if that triangular system is 100% EQUIVALENT to c_{A, B} = 0 for all 2|A| + |B| > 8!
    #   YES!! Because each equation introduces the UNIQUE highest-weight point (A, B) with coefficient +1,
    #   and only uses subsets of (A, B) — wait: for (A, B) = (first5 U restA, B), the subcube is
    #   {(S U restA, B) : S subset first5}, whose ONLY point at (A, B) is S = first5!
    #   And EVERY subset (A', B') in that subcube has A' = S U restA, B' = B!
    #   Wait: does Delta_{first5}(restA, B) = 0 for all (A, B) with |A|>=5 imply Delta_{A,B}(0,0)=0 for all |A|>=5?
    #   CHECK! Fix y = B: on slice F(·, B), Delta_{first5(A)}(restA, B) = 0 for ALL |A| >= 5!
    #   By induction on |A| >= 5, for fixed y = B, F(·, B) has degree <= 4!!
    #   Wait: if F(·, y) has degree <= 4 for ALL y, then ALL c_{A, B} with |A| >= 5 are ZERO!
    #   Next, for |A| = 4 and |B| >= 1: fix A (size 4), define g_A(y) := Delta_A F(0, y)!
    #   Since deg_x(F(·, y)) <= 4, g_A(y) is the coefficient of x^A in F(·, y)!
    #   Condition "c_{A, B} = 0 for all |B| >= 1" means g_A(y) is CONSTANT in y!
    #   That holds iff for every B with |B| >= 1, g_A(B) - g_A(B \ {first(B)}) = 0,
    #   which is LITERALLY Delta_{A, {first(B)}} F(0, B \ {first(B)}) = 0 (length 32)!!
    #   Next, for |A| = 3 and |B| >= 3: fix A (size 3), g_A(y) := Delta_A F(0, y) has deg_y(g_A) <= 2,
    #   which holds iff for every B with |B| >= 3, Delta_{first3(B)} g_A(rest(B)) = 0,
    #   which is LITERALLY Delta_{A, first3(B)} F(0, rest(B)) = 0 (length 64)!!
    #   Next, for |A| = 2 and |B| >= 5: fix A (size 2), g_A(y) := Delta_A F(0, y) has deg_y(g_A) <= 4,
    #   which holds iff for every B with |B| >= 5, Delta_{first5(B)} g_A(rest(B)) = 0 (length 128)!!
    #   BOOM!! ZERO REDUNDANCY, EXACT BASIS, MINIMUM POSSIBLE EQUATION LENGTH (32/64/128)!!

    n_eqs_deg = 0
    for A in range(1 << nh):
        wa = A.bit_count()
        if wa >= 5:
            bits_A = [i for i in range(nh) if (A >> i) & 1]
            A_min = tuple(bits_A[:5])
            x0 = sum(1 << i for i in bits_A[5:])
            for y in range(1 << nl):
                add_subcube_zero(A_min, (), x0, y)
                n_eqs_deg += 1
        elif wa == 4:
            A_min = tuple(i for i in range(nh) if (A >> i) & 1)
            for B in range(1, 1 << nl):
                bits_B = [j for j in range(nl) if (B >> j) & 1]
                B_min = (bits_B[0],)
                y0 = sum(1 << j for j in bits_B[1:])
                add_subcube_zero(A_min, B_min, 0, y0)
                n_eqs_deg += 1
        elif wa == 3:
            A_min = tuple(i for i in range(nh) if (A >> i) & 1)
            for B in range(1 << nl):
                if B.bit_count() >= 3:
                    bits_B = [j for j in range(nl) if (B >> j) & 1]
                    B_min = tuple(bits_B[:3])
                    y0 = sum(1 << j for j in bits_B[3:])
                    add_subcube_zero(A_min, B_min, 0, y0)
                    n_eqs_deg += 1
        elif wa == 2:
            A_min = tuple(i for i in range(nh) if (A >> i) & 1)
            for B in range(1 << nl):
                if B.bit_count() >= 5:
                    bits_B = [j for j in range(nl) if (B >> j) & 1]
                    B_min = tuple(bits_B[:5])
                    y0 = sum(1 << j for j in bits_B[5:])
                    add_subcube_zero(A_min, B_min, 0, y0)
                    n_eqs_deg += 1

    header = f"* #variable= {n_vars} #constraint= {len(lines)}\n"
    opb_path.write_text(header + "\n".join(lines) + "\n", encoding="utf-8")
    return {"n_vars": n_vars, "n_constraints": len(lines), "n_deg_eqs": n_eqs_deg}


def verify_witness_exact(nh: int, nl: int, vals: list[int], min_s2: int, min_s11: int) -> dict[str, Any]:
    """Verify a SAT truth table in exact integer arithmetic (FWHT + weighted degree + sensitivity)."""
    N = 1 << (nh + nl)
    assert len(vals) == N and all(v in (0, 1) for v in vals)
    assert vals[0] == 0
    for i in range(nh):
        assert vals[1 << i] == 1
    for j in range(nl):
        assert vals[1 << (nh + j)] == 1
    s2 = sum(vals[(1 << a) | (1 << b)] for a in range(nh) for b in range(a + 1, nh))
    s11 = sum(vals[(1 << i) | (1 << (nh + j))] for i in range(nh) for j in range(nl))
    assert s2 >= min_s2 and s11 >= min_s11
    # Exact FWHT over Python arbitrary-precision ints
    w = list(vals)
    h = 1
    while h < N:
        for i in range(0, N, 2 * h):
            for k in range(h):
                a, b = w[i + k], w[i + k + h]
                w[i + k] = a + b
                w[i + k + h] = a - b
        h *= 2
    max_wdeg = 0
    for mask in range(N):
        if w[mask] != 0:
            wa = (mask & ((1 << nh) - 1)).bit_count()
            wb = (mask >> nh).bit_count()
            wd = 2 * wa + wb
            if wd > max_wdeg:
                max_wdeg = wd
    assert max_wdeg <= 8, f"Witness violated weighted degree: {max_wdeg}"
    return {"verified": True, "max_wdeg": max_wdeg, "s2_f0": s2, "s11": s11}


def run_roundingsat(opb_path: Path, timeout_s: int = 60, log_proof: Path | None = None) -> dict[str, Any]:
    rs_bin = os.environ.get("ROUNDINGSAT_BIN", os.path.expanduser("~/zihao/tools/roundingsat/build/roundingsat"))
    cmd = [rs_bin, str(opb_path), "--print-sol=1"]
    if log_proof is not None:
        cmd.append(f"--proof-log={log_proof}")
    env = os.environ.copy()
    pb_lib = os.path.expanduser("~/zihao/envs/pb/lib")
    env["LD_LIBRARY_PATH"] = f"{pb_lib}:{env.get('LD_LIBRARY_PATH', '')}"
    t0 = time.time()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, env=env)
        elapsed = round(time.time() - t0, 2)
        out = proc.stdout
        status = "UNKNOWN"
        sol_vals = None
        for line in out.splitlines():
            if line.startswith("s "):
                status = line[2:].strip()
            elif line.startswith("v "):
                toks = line[2:].strip().split()
                sol_vals = [0 if tok.startswith("-") else 1 for tok in toks]
        return {"status": status, "elapsed_s": elapsed, "sol": sol_vals, "returncode": proc.returncode}
    except subprocess.TimeoutExpired:
        return {"status": "TIMEOUT", "elapsed_s": float(timeout_s), "sol": None, "returncode": -1}


def main() -> None:
    timeout_s = int(sys.argv[1]) if len(sys.argv) > 1 else 45
    cases = [
        # (name, nh, nl, min_s2_f0, min_s11, even_light, timeout)
        ("k1_unrestricted", 8, 1, 0, 0, False, 30),
        ("k1_pigeonhole_s2ge26_s11ge7", 8, 1, 26, 7, False, 30),
        ("k1_strict_s2ge26_s11eq8", 8, 1, 26, 8, False, 30),
        ("k2_unrestricted", 8, 2, 0, 0, False, timeout_s),
        ("k2_pigeonhole_s2ge26_s11ge14", 8, 2, 26, 14, False, timeout_s),
        ("k3_pigeonhole_s2ge26_s11ge21", 8, 3, 26, 21, False, timeout_s),
        ("k5_even_light_s2ge26_s11ge34", 8, 5, 26, 34, True, timeout_s),
    ]
    results: list[dict[str, Any]] = []
    for name, nh, nl, ms2, ms11, evl, to in cases:
        opb = OUT_DIR / f"d8_{name}.opb"
        meta = write_d8_opb(nh, nl, opb, min_s2_f0=ms2, min_s11=ms11, even_light=evl)
        print(f"Running {name} (nh={nh}, nl={nl}, vars={meta['n_vars']}, eqs={meta['n_constraints']}, to={to}s)...", flush=True)
        r = run_roundingsat(opb, timeout_s=to)
        rec: dict[str, Any] = {"name": name, "nh": nh, "nl": nl, "min_s2_f0": ms2, "min_s11": ms11, "even_light": evl, **meta, "status": r["status"], "elapsed_s": r["elapsed_s"]}
        if r["status"] == "SATISFIABLE" and r["sol"] is not None:
            vcheck = verify_witness_exact(nh, nl, r["sol"], ms2, ms11)
            rec["witness_check"] = vcheck
            # Save witness if k >= 2
            if nl >= 2:
                (OUT_DIR / f"witness_{name}.json").write_text(json.dumps({"meta": rec, "truth_table": r["sol"]}), encoding="utf-8")
        print(f"  -> {rec['status']} in {rec['elapsed_s']}s" + (f" (verified! s2={rec['witness_check']['s2_f0']}, s11={rec['witness_check']['s11']})" if "witness_check" in rec else ""), flush=True)
        results.append(rec)

    out_json = OUT_DIR / "tier8_d8_pigeonhole_pb.json"
    out_json.write_text(json.dumps({"results": results}, indent=2), encoding="utf-8")
    print(f"Saved {out_json}")


if __name__ == "__main__":
    main()
