"""Exact zero-floating-point mathematical certificate verification for MRI.

All theorem-level claims must pass exact integer or rational (fractions.Fraction)
verification here before being accepted as L1_EXACT_ARITHMETIC_CERTIFIED.
"""
from __future__ import annotations

import hashlib
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 JSON serialization for SHA-256 certificate hashing."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_obj(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def mobius_transform_int(truth_table: list[int], n: int) -> list[int]:
    """Exact integer Mobius transform on {0,1}^n.

    Given truth_table[mask] = f(mask) for mask in 0..(2^n - 1), returns integer
    coefficients c[mask] of the unique multilinear polynomial:
        f(x) = sum_{S subseteq [n]} c[S] * prod_{i in S} x_i.
    Uses pure Python arbitrary-precision integers (zero floating-point error).
    """
    expected = 1 << n
    if len(truth_table) != expected:
        raise ValueError(f"truth_table length {len(truth_table)} != 2^{n} ({expected})")
    coeffs = [int(v) for v in truth_table]
    for bit in range(n):
        step = 1 << bit
        stride = step << 1
        for base in range(0, expected, stride):
            for offset in range(step):
                coeffs[base + offset + step] -= coeffs[base + offset]
    return coeffs


def inverse_mobius_int(coeffs: list[int], n: int) -> list[int]:
    """Evaluate multilinear polynomial coefficients back to truth table over Z."""
    expected = 1 << n
    if len(coeffs) != expected:
        raise ValueError(f"coeffs length {len(coeffs)} != 2^{n} ({expected})")
    vals = [int(v) for v in coeffs]
    for bit in range(n):
        step = 1 << bit
        stride = step << 1
        for base in range(0, expected, stride):
            for offset in range(step):
                vals[base + offset + step] += vals[base + offset]
    return vals


@dataclass(frozen=True)
class BooleanWitnessVerdict:
    valid: bool
    reason: str
    n: int
    degree: int
    sensitivity_origin: int
    max_sensitivity: int
    nonzero_monomials: int
    exponent: float
    beats_kushilevitz: bool
    cert_sha256: str


def kushilevitz_rational_bracket_cert(s: int, d: int, max_den: int = 10000) -> tuple[int, int] | None:
    """Find a pure-integer rational bracket (p, q) proving log(6)/log(3) < p/q < log(s)/log(d).

    Equivalently (in exact arbitrary-precision natural-number arithmetic, zero floats):
        6^q < 3^p   AND   d^p < s^q.

    Example: for (s=14, d=5), returns (18, 11) since 6^11 < 3^18 and 5^18 < 14^11.
    Returns None if s/d does not beat Kushilevitz (or no denominator <= max_den suffices).
    """
    if d <= 1 or s <= d:
        return None
    # Check exact power tie: s = 6^k, d = 3^k -> cannot beat Kushilevitz
    d_rem, s_rem = d, s
    while d_rem % 3 == 0 and s_rem % 6 == 0:
        d_rem //= 3
        s_rem //= 6
    if d_rem == 1 and s_rem == 1:
        return None

    alpha_k = math.log(6.0) / math.log(3.0)
    alpha_t = math.log(float(s)) / math.log(float(d))
    if alpha_t <= alpha_k - 1e-12:
        return None

    for q in range(1, max_den + 1):
        p_lo = int(math.floor(q * alpha_k)) + 1
        p_hi = int(math.ceil(q * alpha_t)) - 1
        for p in range(max(1, p_lo - 1), p_hi + 2):
            if (6**q) < (3**p) and (d**p) < (s**q):
                return (p, q)
    return None


def verify_kushilevitz_bracket_int(s: int, d: int, p: int, q: int) -> bool:
    """Pure natural-number kernel-compatible verifier for log(6)/log(3) < p/q < log(s)/log(d)."""
    return d >= 2 and s >= 2 and p >= 1 and q >= 1 and (6**q) < (3**p) and (d**p) < (s**q)


def beats_kushilevitz_exact(s: int, d: int) -> bool:
    """Exact integer test for log(s)/log(d) > log(6)/log(3) (for d >= 2, s >= 1).

    First attempts a pure-integer rational bracket (p, q) with 6^q < 3^p and d^p < s^q;
    falls back to 80-digit guarded Decimal only if denominator > 10000 or for certifying False.
    """
    if d <= 1 or s <= d:
        return False
    # Check exact power tie: s = 6^k, d = 3^k
    d_rem, s_rem = d, s
    while d_rem % 3 == 0 and s_rem % 6 == 0:
        d_rem //= 3
        s_rem //= 6
    if d_rem == 1 and s_rem == 1:
        return False
    bracket = kushilevitz_rational_bracket_cert(s, d, max_den=2000)
    if bracket is not None:
        p, q = bracket
        assert verify_kushilevitz_bracket_int(s, d, p, q)
        return True
    from decimal import Decimal, getcontext

    getcontext().prec = 80
    lhs = Decimal(s).ln() * Decimal(3).ln()
    rhs = Decimal(d).ln() * Decimal(6).ln()
    # Guard band of 1e-60 eliminates any rounding ambiguity
    if abs(lhs - rhs) < Decimal("1e-60"):
        raise ArithmeticError(f"Ambiguous boundary for s={s}, d={d}")
    return bool(lhs > rhs)


@dataclass(frozen=True)
class WeightedOuterVerdict:
    valid: bool
    reason: str
    m: int
    weights: tuple[int, ...]
    weighted_degree: int
    unweighted_degree: int
    sensitivity_origin: int
    max_sensitivity: int
    nonzero_monomials: int
    cert_sha256: str


def verify_weighted_outer_witness(
    truth_table: list[int],
    weights: list[int] | tuple[int, ...],
    claimed_max_wdeg: int | None = None,
) -> WeightedOuterVerdict:
    """Exact zero-float verifier for an m-bit weighted-degree outer Boolean function F."""
    m = len(weights)
    w_tuple = tuple(int(w) for w in weights)
    if any(w <= 0 for w in w_tuple):
        return WeightedOuterVerdict(
            valid=False,
            reason="all weights must be positive integers",
            m=m,
            weights=w_tuple,
            weighted_degree=-1,
            unweighted_degree=-1,
            sensitivity_origin=-1,
            max_sensitivity=-1,
            nonzero_monomials=-1,
            cert_sha256="",
        )
    expected = 1 << m
    if len(truth_table) != expected:
        return WeightedOuterVerdict(
            valid=False,
            reason=f"length mismatch: {len(truth_table)} != {expected}",
            m=m,
            weights=w_tuple,
            weighted_degree=-1,
            unweighted_degree=-1,
            sensitivity_origin=-1,
            max_sensitivity=-1,
            nonzero_monomials=-1,
            cert_sha256="",
        )
    for idx, val in enumerate(truth_table):
        if not isinstance(val, int) or isinstance(val, bool) or val not in (0, 1):
            return WeightedOuterVerdict(
                valid=False,
                reason=f"non-Boolean entry at mask {idx}: {val!r}",
                m=m,
                weights=w_tuple,
                weighted_degree=-1,
                unweighted_degree=-1,
                sensitivity_origin=-1,
                max_sensitivity=-1,
                nonzero_monomials=-1,
                cert_sha256="",
            )

    coeffs = mobius_transform_int(truth_table, m)
    if inverse_mobius_int(coeffs, m) != truth_table:
        raise RuntimeError("Internal Mobius round-trip failure")

    # Precompute weighted degree of every mask in O(2^m)
    mask_w = [0] * expected
    for bit in range(m):
        wb = w_tuple[bit]
        step = 1 << bit
        for mask in range(step):
            mask_w[mask | step] = mask_w[mask] + wb

    wdeg = 0
    udeg = 0
    nonzero = 0
    for mask, c in enumerate(coeffs):
        if c != 0:
            nonzero += 1
            if mask_w[mask] > wdeg:
                wdeg = mask_w[mask]
            bc = mask.bit_count()
            if bc > udeg:
                udeg = bc

    f0 = truth_table[0]
    s_origin = sum(1 for i in range(m) if truth_table[1 << i] != f0)
    max_s = 0
    for x in range(expected):
        fx = truth_table[x]
        sx = 0
        for i in range(m):
            if truth_table[x ^ (1 << i)] != fx:
                sx += 1
        if sx > max_s:
            max_s = sx

    digest = sha256_obj({"m": m, "weights": list(w_tuple), "truth_table": truth_table})
    if claimed_max_wdeg is not None and wdeg > claimed_max_wdeg:
        return WeightedOuterVerdict(
            valid=False,
            reason=f"weighted degree {wdeg} exceeds claimed bound {claimed_max_wdeg}",
            m=m,
            weights=w_tuple,
            weighted_degree=wdeg,
            unweighted_degree=udeg,
            sensitivity_origin=s_origin,
            max_sensitivity=max_s,
            nonzero_monomials=nonzero,
            cert_sha256=digest,
        )
    return WeightedOuterVerdict(
        valid=True,
        reason="EXACT_INTEGER_WEIGHTED_VERIFIED",
        m=m,
        weights=w_tuple,
        weighted_degree=wdeg,
        unweighted_degree=udeg,
        sensitivity_origin=s_origin,
        max_sensitivity=max_s,
        nonzero_monomials=nonzero,
        cert_sha256=digest,
    )


def verify_boolean_witness(truth_table: list[int], n: int, claimed_max_degree: int | None = None) -> BooleanWitnessVerdict:
    """Independent exact verifier for a Boolean function witness f: {0,1}^n -> {0,1}."""
    expected = 1 << n
    if len(truth_table) != expected:
        return BooleanWitnessVerdict(
            valid=False,
            reason=f"length mismatch: {len(truth_table)} != {expected}",
            n=n,
            degree=-1,
            sensitivity_origin=-1,
            max_sensitivity=-1,
            nonzero_monomials=-1,
            exponent=0.0,
            beats_kushilevitz=False,
            cert_sha256="",
        )
    for idx, val in enumerate(truth_table):
        if not isinstance(val, int) or isinstance(val, bool) or val not in (0, 1):
            return BooleanWitnessVerdict(
                valid=False,
                reason=f"non-Boolean entry at mask {idx}: {val!r}",
                n=n,
                degree=-1,
                sensitivity_origin=-1,
                max_sensitivity=-1,
                nonzero_monomials=-1,
                exponent=0.0,
                beats_kushilevitz=False,
                cert_sha256="",
            )

    coeffs = mobius_transform_int(truth_table, n)
    # Round-trip sanity check
    reconstructed = inverse_mobius_int(coeffs, n)
    if reconstructed != truth_table:
        raise RuntimeError("Internal Mobius round-trip failure")

    degree = 0
    nonzero = 0
    for mask, c in enumerate(coeffs):
        if c != 0:
            nonzero += 1
            w = mask.bit_count()
            if w > degree:
                degree = w

    f0 = truth_table[0]
    s_origin = sum(1 for i in range(n) if truth_table[1 << i] != f0)
    max_s = 0
    for x in range(expected):
        fx = truth_table[x]
        sx = 0
        for i in range(n):
            if truth_table[x ^ (1 << i)] != fx:
                sx += 1
        if sx > max_s:
            max_s = sx

    if claimed_max_degree is not None and degree > claimed_max_degree:
        return BooleanWitnessVerdict(
            valid=False,
            reason=f"degree {degree} exceeds claimed bound {claimed_max_degree}",
            n=n,
            degree=degree,
            sensitivity_origin=s_origin,
            max_sensitivity=max_s,
            nonzero_monomials=nonzero,
            exponent=(math.log(max_s) / math.log(degree)) if degree >= 2 and max_s >= 1 else 0.0,
            beats_kushilevitz=False,
            cert_sha256=sha256_obj({"n": n, "truth_table": truth_table}),
        )

    exp = (math.log(max_s) / math.log(degree)) if degree >= 2 and max_s >= 1 else 0.0
    beats = beats_kushilevitz_exact(max_s, degree)
    return BooleanWitnessVerdict(
        valid=True,
        reason="EXACT_INTEGER_VERIFIED",
        n=n,
        degree=degree,
        sensitivity_origin=s_origin,
        max_sensitivity=max_s,
        nonzero_monomials=nonzero,
        exponent=exp,
        beats_kushilevitz=beats,
        cert_sha256=sha256_obj({"n": n, "truth_table": truth_table}),
    )


@dataclass(frozen=True)
class ExactDualLPVerdict:
    valid: bool
    reason: str
    proven_upper_bound: Fraction
    max_violation: Fraction
    cert_sha256: str


def verify_exact_linear_dual_infeasibility(
    a_eq: list[list[Fraction]],
    b_eq: list[Fraction],
    a_ub: list[list[Fraction]],
    b_ub: list[Fraction],
    y_eq: list[Fraction],
    y_ub: list[Fraction],
    var_lb: list[Fraction] | None = None,
    var_ub: list[Fraction] | None = None,
) -> tuple[bool, str, Fraction]:
    """Independent exact Farkas infeasibility verifier over Q (fractions.Fraction).

    System:
        A_eq x = b_eq
        A_ub x <= b_ub
        var_lb <= x <= var_ub

    Farkas certificate (y_eq, y_ub >= 0) proves NO x satisfies the system if:
        Let c = y_eq^T A_eq + y_ub^T A_ub.
        Then for every feasible x:
            sum_j min(c_j * var_lb_j, c_j * var_ub_j) <= c^T x <= y_eq^T b_eq + y_ub^T b_ub.
        If rhs = y_eq^T b_eq + y_ub^T b_ub < lhs_min = sum_j min(c_j * lb_j, c_j * ub_j),
        the system is STRICTLY INFEASIBLE (gap = lhs_min - rhs > 0)!
    """
    if len(y_eq) != len(a_eq) or len(b_eq) != len(a_eq):
        return False, "dimension mismatch in equality constraints", Fraction(0)
    if len(y_ub) != len(a_ub) or len(b_ub) != len(a_ub):
        return False, "dimension mismatch in inequality constraints", Fraction(0)
    for idx, val in enumerate(y_ub):
        if val < 0:
            return False, f"y_ub[{idx}] = {val} < 0", Fraction(0)

    num_vars = len(a_eq[0]) if a_eq else (len(a_ub[0]) if a_ub else 0)
    c = [Fraction(0)] * num_vars
    for y, row in zip(y_eq, a_eq, strict=True):
        if y == 0:
            continue
        for j, aij in enumerate(row):
            if aij != 0:
                c[j] += y * aij
    for y, row in zip(y_ub, a_ub, strict=True):
        if y == 0:
            continue
        for j, aij in enumerate(row):
            if aij != 0:
                c[j] += y * aij

    rhs = sum((y * b for y, b in zip(y_eq, b_eq, strict=True)), Fraction(0)) + sum(
        (y * b for y, b in zip(y_ub, b_ub, strict=True)), Fraction(0)
    )

    lhs_min = Fraction(0)
    for j, cj in enumerate(c):
        lb = var_lb[j] if var_lb is not None else None
        ub = var_ub[j] if var_ub is not None else None
        if cj > 0:
            if lb is None:
                return False, f"unbounded below variable {j} with positive reduced cost {cj}", Fraction(0)
            lhs_min += cj * lb
        elif cj < 0:
            if ub is None:
                return False, f"unbounded above variable {j} with negative reduced cost {cj}", Fraction(0)
            lhs_min += cj * ub

    gap = lhs_min - rhs
    if gap > 0:
        return True, f"EXACT_FARKAS_INFEASIBLE (strict gap = {gap})", gap
    return False, f"not strictly infeasible (lhs_min - rhs = {gap} <= 0)", gap
