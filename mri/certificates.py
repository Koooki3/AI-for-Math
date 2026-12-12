"""Exact zero-floating-point mathematical certificate verification for MRI.

All theorem-level claims must pass exact integer or rational (fractions.Fraction)
verification here before being accepted as M2_EXACT_CERTIFIED.
"""
from __future__ import annotations

import hashlib
import json
import math
import operator
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from itertools import compress
from typing import Any

_BIT_TRANS = b"01" + b"\x00" * 254


def _reject_nonfinite_keys(obj: Any) -> None:
    """Reject NaN/Inf float dict keys that json.dumps(allow_nan=False) might stringify."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, float) and not math.isfinite(k):
                raise ValueError("Out of range float dict key is not JSON compliant")
            if isinstance(v, (dict, list, tuple)):
                _reject_nonfinite_keys(v)
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            if isinstance(item, (dict, list, tuple)):
                _reject_nonfinite_keys(item)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 JSON serialization for SHA-256 certificate hashing (rejects NaN/Inf)."""
    _reject_nonfinite_keys(obj)
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def sha256_obj(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _validate_nonneg_int(n: Any, name: str = "n") -> int:
    if type(n) is not int:
        if not _is_strict_int(n):
            raise TypeError(f"{name} must be a strict int, got {type(n).__name__}")
        n = int(n)
    if n < 0:
        raise ValueError(f"{name} must be non-negative, got {n}")
    return n


def _validate_strict_int_seq(seq: list[int], n: int, name: str) -> list[int]:
    n = _validate_nonneg_int(n, "n")
    expected = 1 << n
    if len(seq) != expected:
        raise ValueError(f"{name} length {len(seq)} != 2^{n} ({expected})")
    if set(map(type, seq)) == {int}:
        return list(seq)
    out: list[int] = []
    for idx, val in enumerate(seq):
        if not _is_strict_int(val):
            raise TypeError(f"{name}[{idx}] must be a strict int, got {type(val).__name__}")
        out.append(int(val))
    return out


def _mobius_butterfly(values: list[int], n: int, op: Callable[[int, int], int]) -> list[int]:
    """Exact in-place integer Mobius / inverse-Mobius butterfly using C-level slice map."""
    expected = 1 << n
    start_bit = 0
    if n >= 3:
        c0 = values[0::8]
        c1 = list(map(op, values[1::8], c0))
        c2 = values[2::8]
        c3 = list(map(op, values[3::8], c2))
        c2 = list(map(op, c2, c0))
        c3 = list(map(op, c3, c1))
        c4 = values[4::8]
        c5 = list(map(op, values[5::8], c4))
        c6 = values[6::8]
        c7 = list(map(op, values[7::8], c6))
        c6 = list(map(op, c6, c4))
        c7 = list(map(op, c7, c5))
        c4 = list(map(op, c4, c0))
        c5 = list(map(op, c5, c1))
        c6 = list(map(op, c6, c2))
        c7 = list(map(op, c7, c3))
        values[1::8] = c1
        values[2::8] = c2
        values[3::8] = c3
        values[4::8] = c4
        values[5::8] = c5
        values[6::8] = c6
        values[7::8] = c7
        start_bit = 3
    for bit in range(start_bit, n):
        step = 1 << bit
        stride = step << 1
        if step < (expected >> (bit + 1)):
            for offset in range(step):
                hi = offset + step
                values[hi::stride] = map(op, values[hi::stride], values[offset::stride])
        else:
            for base in range(0, expected, stride):
                mid = base + step
                values[mid : base + stride] = map(op, values[mid : base + stride], values[base:mid])
    return values


def mobius_transform_int(truth_table: list[int], n: int) -> list[int]:
    """Exact integer Mobius transform on {0,1}^n.

    Given truth_table[mask] = f(mask) for mask in 0..(2^n - 1), returns integer
    coefficients c[mask] of the unique multilinear polynomial:
        f(x) = sum_{S subseteq [n]} c[S] * prod_{i in S} x_i.
    Uses pure Python arbitrary-precision integers (zero floating-point error).
    """
    coeffs = _validate_strict_int_seq(truth_table, n, "truth_table")
    return _mobius_butterfly(coeffs, n, operator.sub)


def inverse_mobius_int(coeffs: list[int], n: int) -> list[int]:
    """Evaluate multilinear polynomial coefficients back to truth table over Z."""
    vals = _validate_strict_int_seq(coeffs, n, "coeffs")
    return _mobius_butterfly(vals, n, operator.add)


def _max_sensitivity_bitpacked(truth_table: list[int], n: int) -> int:
    """Compute exact max_{x in {0,1}^n} s(f, x) using pure stdlib arbitrary-precision int bit-planes."""
    if n == 0:
        return 0
    expected = 1 << n
    f_bits = int(bytes(truth_table).translate(_BIT_TRANS)[::-1], 2)
    all_ones = (1 << expected) - 1
    mask = (1 << (expected >> 1)) - 1
    planes: list[int] = []
    for i in range(n - 1, -1, -1):
        step = 1 << i
        low_diff = (f_bits ^ (f_bits >> step)) & mask
        carry = low_diff | (low_diff << step)
        k = 0
        while carry:
            if k == len(planes):
                planes.append(carry)
                break
            plane = planes[k]
            planes[k] = plane ^ carry
            carry = plane & carry
            k += 1
        if i > 0:
            mask = (mask ^ (mask << (step >> 1))) & all_ones
    active = all_ones
    max_s = 0
    for k in range(len(planes) - 1, -1, -1):
        cand = active & planes[k]
        if cand:
            active = cand
            max_s |= 1 << k
    return max_s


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
    if not _is_strict_int(s) or not _is_strict_int(d) or d <= 1 or s <= d:
        return None
    d_rem, s_rem = int(d), int(s)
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
    if not all(_is_strict_int(v) for v in (s, d, p, q)):
        return False
    return d >= 2 and s >= 2 and p >= 1 and q >= 1 and (6**q) < (3**p) and (d**p) < (s**q)


def beats_kushilevitz_exact(s: int, d: int) -> bool:
    """Exact integer test for log(s)/log(d) > log(6)/log(3) (for d >= 2, s >= 1).

    First attempts a pure-integer rational bracket (p, q) with 6^q < 3^p and d^p < s^q;
    falls back to 80-digit guarded Decimal only if denominator > 2000 or for certifying False.
    """
    if not _is_strict_int(s) or not _is_strict_int(d) or d <= 1 or s <= d:
        return False
    d_rem, s_rem = int(d), int(s)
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
    w_list: list[int] = []
    for idx, w in enumerate(weights):
        if not _is_strict_int(w) or w <= 0:
            return WeightedOuterVerdict(
                valid=False,
                reason=f"all weights must be positive strict integers (invalid at index {idx}: {w!r})",
                m=m,
                weights=(),
                weighted_degree=-1,
                unweighted_degree=-1,
                sensitivity_origin=-1,
                max_sensitivity=-1,
                nonzero_monomials=-1,
                cert_sha256="",
            )
        w_list.append(int(w))
    w_tuple = tuple(w_list)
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
    if not (set(map(type, truth_table)) == {int} and set(truth_table) <= {0, 1}):
        for idx, val in enumerate(truth_table):
            if not _is_strict_int(val) or val not in (0, 1):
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
        tt = [int(v) for v in truth_table]
    else:
        tt = list(truth_table)

    coeffs = _mobius_butterfly(list(tt), m, operator.sub)
    if _mobius_butterfly(list(coeffs), m, operator.add) != tt:
        raise RuntimeError("Internal Mobius round-trip failure")

    mask_w = [0] * expected
    for bit in range(m):
        wb = w_tuple[bit]
        step = 1 << bit
        for mask in range(step):
            mask_w[mask | step] = mask_w[mask] + wb

    nonzero = expected - coeffs.count(0)
    wdeg = 0
    udeg = 0
    if nonzero:
        for mask in compress(range(expected), coeffs):
            if mask_w[mask] > wdeg:
                wdeg = mask_w[mask]
            bc = mask.bit_count()
            if bc > udeg:
                udeg = bc

    f0 = tt[0]
    s_origin = sum(1 for i in range(m) if tt[1 << i] != f0)
    max_s = _max_sensitivity_bitpacked(tt, m)

    digest = sha256_obj({"m": m, "weights": list(w_tuple), "truth_table": tt})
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
    if not _is_strict_int(n) or n < 0:
        return BooleanWitnessVerdict(
            valid=False,
            reason=f"invalid dimension n: {n!r}",
            n=-1,
            degree=-1,
            sensitivity_origin=-1,
            max_sensitivity=-1,
            nonzero_monomials=-1,
            exponent=0.0,
            beats_kushilevitz=False,
            cert_sha256="",
        )
    n = int(n)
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
    if not (set(map(type, truth_table)) == {int} and set(truth_table) <= {0, 1}):
        for idx, val in enumerate(truth_table):
            if not _is_strict_int(val) or val not in (0, 1):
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
        tt = [int(v) for v in truth_table]
    else:
        tt = list(truth_table)

    coeffs = _mobius_butterfly(list(tt), n, operator.sub)
    if _mobius_butterfly(list(coeffs), n, operator.add) != tt:
        raise RuntimeError("Internal Mobius round-trip failure")

    nonzero = expected - coeffs.count(0)
    if nonzero == 0:
        degree = 0
    elif coeffs[-1] != 0:
        degree = n
    else:
        degree = max(map(int.bit_count, compress(range(expected), coeffs)), default=0)

    f0 = tt[0]
    s_origin = sum(1 for i in range(n) if tt[1 << i] != f0)
    max_s = _max_sensitivity_bitpacked(tt, n)
    digest = sha256_obj({"n": n, "truth_table": tt})
    exp = (math.log(max_s) / math.log(degree)) if degree >= 2 and max_s >= 1 else 0.0

    if claimed_max_degree is not None and degree > claimed_max_degree:
        return BooleanWitnessVerdict(
            valid=False,
            reason=f"degree {degree} exceeds claimed bound {claimed_max_degree}",
            n=n,
            degree=degree,
            sensitivity_origin=s_origin,
            max_sensitivity=max_s,
            nonzero_monomials=nonzero,
            exponent=exp,
            beats_kushilevitz=False,
            cert_sha256=digest,
        )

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
        cert_sha256=digest,
    )


@dataclass(frozen=True)
class ExactDualLPVerdict:
    valid: bool
    reason: str
    proven_upper_bound: Fraction
    max_violation: Fraction
    cert_sha256: str


def _coerce_exact_fraction(val: Any) -> Fraction | None:
    if isinstance(val, Fraction):
        return val
    if _is_strict_int(val):
        return Fraction(val)
    return None


def _coerce_exact_vector(vec: Any, name: str) -> tuple[list[Fraction] | None, str]:
    out: list[Fraction] = []
    for idx, val in enumerate(vec):
        exact = _coerce_exact_fraction(val)
        if exact is None:
            return None, f"non-exact type in {name}[{idx}]: {type(val).__name__}"
        out.append(exact)
    return out, ""


def _coerce_exact_matrix(
    mat: Any, name: str, expected_cols: int | None
) -> tuple[list[list[Fraction]] | None, int | None, str]:
    rows: list[list[Fraction]] = []
    cols = expected_cols
    for r_idx, row in enumerate(mat):
        if cols is None:
            cols = len(row)
        elif len(row) != cols:
            return None, cols, f"non-rectangular matrix {name}: row {r_idx} has width {len(row)} != {cols}"
        parsed_row: list[Fraction] = []
        for c_idx, val in enumerate(row):
            exact = _coerce_exact_fraction(val)
            if exact is None:
                return None, cols, f"non-exact type in {name}[{r_idx}][{c_idx}]: {type(val).__name__}"
            parsed_row.append(exact)
        rows.append(parsed_row)
    return rows, cols, ""


def _coerce_optional_bounds(vec: Any, name: str, num_vars: int) -> tuple[list[Fraction | None] | None, str]:
    if len(vec) != num_vars:
        return None, f"dimension mismatch in {name}: len={len(vec)} != {num_vars}"
    out: list[Fraction | None] = []
    for idx, val in enumerate(vec):
        if val is None:
            out.append(None)
            continue
        exact = _coerce_exact_fraction(val)
        if exact is None:
            return None, f"non-exact type in {name}[{idx}]: {type(val).__name__}"
        out.append(exact)
    return out, ""


def verify_exact_linear_dual_infeasibility(
    a_eq: list[list[Fraction]],
    b_eq: list[Fraction],
    a_ub: list[list[Fraction]],
    b_ub: list[Fraction],
    y_eq: list[Fraction],
    y_ub: list[Fraction],
    var_lb: list[Fraction | None] | None = None,
    var_ub: list[Fraction | None] | None = None,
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

    y_eq_q, err = _coerce_exact_vector(y_eq, "y_eq")
    if y_eq_q is None:
        return False, err, Fraction(0)
    b_eq_q, err = _coerce_exact_vector(b_eq, "b_eq")
    if b_eq_q is None:
        return False, err, Fraction(0)
    y_ub_q, err = _coerce_exact_vector(y_ub, "y_ub")
    if y_ub_q is None:
        return False, err, Fraction(0)
    b_ub_q, err = _coerce_exact_vector(b_ub, "b_ub")
    if b_ub_q is None:
        return False, err, Fraction(0)

    for idx, val in enumerate(y_ub_q):
        if val < 0:
            return False, f"y_ub[{idx}] = {val} < 0", Fraction(0)

    a_eq_q, num_vars, err = _coerce_exact_matrix(a_eq, "a_eq", None)
    if a_eq_q is None:
        return False, err, Fraction(0)
    a_ub_q, num_vars, err = _coerce_exact_matrix(a_ub, "a_ub", num_vars)
    if a_ub_q is None:
        return False, err, Fraction(0)

    if num_vars is None:
        if var_lb is not None and var_ub is not None and len(var_lb) != len(var_ub):
            return False, f"dimension mismatch between var_lb ({len(var_lb)}) and var_ub ({len(var_ub)})", Fraction(0)
        num_vars = len(var_lb) if var_lb is not None else (len(var_ub) if var_ub is not None else 0)

    lb_q: list[Fraction | None] | None = None
    ub_q: list[Fraction | None] | None = None
    if var_lb is not None:
        lb_q, err = _coerce_optional_bounds(var_lb, "var_lb", num_vars)
        if lb_q is None:
            return False, err, Fraction(0)
    if var_ub is not None:
        ub_q, err = _coerce_optional_bounds(var_ub, "var_ub", num_vars)
        if ub_q is None:
            return False, err, Fraction(0)

    if lb_q is not None and ub_q is not None:
        for j in range(num_vars):
            lb = lb_q[j]
            ub = ub_q[j]
            if lb is not None and ub is not None and lb > ub:
                return False, f"inverted bounds at variable {j}: {lb} > {ub}", Fraction(0)

    c = [Fraction(0)] * num_vars
    for y, row in zip(y_eq_q, a_eq_q, strict=True):
        if y == 0:
            continue
        for j, aij in enumerate(row):
            if aij != 0:
                c[j] += y * aij
    for y, row in zip(y_ub_q, a_ub_q, strict=True):
        if y == 0:
            continue
        for j, aij in enumerate(row):
            if aij != 0:
                c[j] += y * aij

    rhs = sum((y * b for y, b in zip(y_eq_q, b_eq_q, strict=True)), Fraction(0)) + sum(
        (y * b for y, b in zip(y_ub_q, b_ub_q, strict=True)), Fraction(0)
    )

    lhs_min = Fraction(0)
    for j, cj in enumerate(c):
        lb = lb_q[j] if lb_q is not None else None
        ub = ub_q[j] if ub_q is not None else None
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
