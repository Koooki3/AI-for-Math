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


def beats_kushilevitz_exact(s: int, d: int) -> bool:
    """Exact integer test for log(s)/log(d) > log(6)/log(3) (for d >= 2, s >= 1).

    Inequality: log(s)/log(d) > log(6)/log(3) = 1 + log(2)/log(3)
    Equivalently: s / d > d^(log_3 2), i.e. (s / d)^(log 3) > d^(log 2).
    We verify via strict rational/integer bracket around log(6)/log(3) and exact check:
    Since s and d are integers, we check high-precision Decimal with explicit error bound,
    plus exact integer equality check (s = 6^k, d = 3^k => exact tie => False).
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
    from decimal import Decimal, getcontext

    getcontext().prec = 80
    lhs = Decimal(s).ln() * Decimal(3).ln()
    rhs = Decimal(d).ln() * Decimal(6).ln()
    # Guard band of 1e-60 eliminates any rounding ambiguity
    if abs(lhs - rhs) < Decimal("1e-60"):
        raise ArithmeticError(f"Ambiguous boundary for s={s}, d={d}")
    return bool(lhs > rhs)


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
