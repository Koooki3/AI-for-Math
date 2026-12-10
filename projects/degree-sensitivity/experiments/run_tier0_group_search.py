"""Tier-0 Group-Invariant Exact MILP Witness Search for DegreeSensitivity.

Tests:
  1. Sanity check: (6, 3) under PSL(2, 5) -> must rediscover Kushilevitz!
  2. Benchmark: (13, 5) under affine / cyclic / dihedral / block symmetries -> recover explicit (13, 5) witness!
  3. H1 Frontier: (14, 5) under PSL(2,13), PGL(2,13), AGL(1,7)xC2, D14, C14, wreath, and 1-point stabilizers!
  4. H3 Frontier: (19, 6) & (20, 6) under AGL(1,19), QR-affine(19), PSL(2,19), PGL(2,19), wreath/product groups!

All FOUND candidates are independently verified with ZERO floating point by mri.certificates.verify_boolean_witness.
All INFEASIBLE results are recorded as exact negative theorems for those symmetry groups.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.group_search import (  # noqa: E402
    search_group_invariant_witness,
)


def _cyclic_gen(n: int) -> list[tuple[int, ...]]:
    return [tuple((i + 1) % n for i in range(n))]


def _dihedral_gens(n: int) -> list[tuple[int, ...]]:
    return [tuple((i + 1) % n for i in range(n)), tuple((n - 1 - i) % n for i in range(n))]


def _affine_subgroup_gens(p: int, mult_order: int) -> list[tuple[int, ...]]:
    """Z_p rtimes Z_k where k | (p-1), acting on {0..p-1}."""
    assert (p - 1) % mult_order == 0
    g = 2
    while len({pow(g, k, p) for k in range(1, p)}) < p - 1:
        g += 1
    a = pow(g, (p - 1) // mult_order, p)
    trans = tuple((x + 1) % p for x in range(p))
    scale = tuple((a * x) % p for x in range(p))
    return [trans, scale]


def _psl2_gens(p: int) -> list[tuple[int, ...]]:
    inf = p
    t = tuple((x + 1) % p if x < p else inf for x in range(p + 1))
    s = tuple(0 if x == inf else (inf if x == 0 else (-pow(x, -1, p)) % p) for x in range(p + 1))
    return [t, s]


def _pgl2_gens(p: int) -> list[tuple[int, ...]]:
    inf = p
    g = 2
    while len({pow(g, k, p) for k in range(1, p)}) < p - 1:
        g += 1
    t, s = _psl2_gens(p)
    sc = tuple((g * x) % p if x < p else inf for x in range(p + 1))
    return [t, s, sc]


def _fix_tail(gens: list[tuple[int, ...]], extra: int) -> list[tuple[int, ...]]:
    """Extend permutations on m points to m + extra points by fixing the last `extra` points."""
    m = len(gens[0])
    return [g + tuple(range(m, m + extra)) for g in gens]


def _block_direct_gens(block_gens: list[tuple[int, ...]], outer_gens: list[tuple[int, ...]], k_blocks: int) -> list[tuple[int, ...]]:
    """Direct product G_inner x G_outer acting on k_blocks x b grid."""
    b = len(block_gens[0])
    n = b * k_blocks
    out: list[tuple[int, ...]] = []
    # Diagonal inner action (same permutation on every block)
    for g in block_gens:
        p = [0] * n
        for blk in range(k_blocks):
            for i in range(b):
                p[blk * b + i] = blk * b + g[i]
        out.append(tuple(p))
    # Outer action permuting blocks rigidly
    for og in outer_gens:
        p = [0] * n
        for blk in range(k_blocks):
            nb = og[blk]
            for i in range(b):
                p[blk * b + i] = nb * b + i
        out.append(tuple(p))
    return out


def _wreath_gens(block_gens: list[tuple[int, ...]], outer_gens: list[tuple[int, ...]], k_blocks: int) -> list[tuple[int, ...]]:
    """Wreath product G_inner wr G_outer acting on k_blocks blocks of size b."""
    b = len(block_gens[0])
    n = b * k_blocks
    out: list[tuple[int, ...]] = []
    # Inner action on block 0 only
    for g in block_gens:
        p = list(range(n))
        for i in range(b):
            p[i] = g[i]
        out.append(tuple(p))
    # Outer action permuting blocks
    for og in outer_gens:
        p = [0] * n
        for blk in range(k_blocks):
            nb = og[blk]
            for i in range(b):
                p[blk * b + i] = nb * b + i
        out.append(tuple(p))
    return out


def _disjoint_union_gens(gens_a: list[tuple[int, ...]], gens_b: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    """Direct product G_A x G_B acting on disjoint blocks of sizes |A| and |B|."""
    na = len(gens_a[0])
    nb = len(gens_b[0])
    out: list[tuple[int, ...]] = []
    for ga in gens_a:
        out.append(ga + tuple(range(na, na + nb)))
    for gb in gens_b:
        out.append(tuple(range(na)) + tuple(na + x for x in gb))
    return out


def main() -> None:
    jobs: list[tuple[int, int, str, list[tuple[int, ...]], float]] = [
        # 1. Sanity check: Kushilevitz (6, 3)
        (6, 3, "PSL(2,5)", _psl2_gens(5), 10.0),
        # 2. Benchmark: (13, 5)
        (13, 5, "AGL(1,13)", _affine_subgroup_gens(13, 12), 15.0),
        (13, 5, "Z13_x_Z6", _affine_subgroup_gens(13, 6), 15.0),
        (13, 5, "Z13_x_Z4", _affine_subgroup_gens(13, 4), 15.0),
        (13, 5, "Z13_x_Z3", _affine_subgroup_gens(13, 3), 15.0),
        (13, 5, "D13", _dihedral_gens(13), 20.0),
        (13, 5, "C13", _cyclic_gen(13), 20.0),
        (13, 5, "PSL(2,11)+1fix", _fix_tail(_psl2_gens(11), 1), 15.0),
        (13, 5, "S3_wr_C2_plus_7_wait_C6xC2+1", _fix_tail(_block_direct_gens(_dihedral_gens(6), _cyclic_gen(2), 2), 1), 15.0),
        (13, 5, "PSL(2,5)_x_PSL(2,5)+1fix", _fix_tail(_wreath_gens(_psl2_gens(5), _cyclic_gen(2), 2), 1), 15.0),
        # 3. H1 Frontier: (14, 5) — BREAKS KUSHILEVITZ IF FOUND!
        (14, 5, "PGL(2,13)", _pgl2_gens(13), 20.0),
        (14, 5, "PSL(2,13)", _psl2_gens(13), 20.0),
        (14, 5, "AGL(1,7)_wr_C2", _wreath_gens(_affine_subgroup_gens(7, 6), _cyclic_gen(2), 2), 20.0),
        (14, 5, "AGL(1,7)_x_C2", _block_direct_gens(_affine_subgroup_gens(7, 6), _cyclic_gen(2), 2), 20.0),
        (14, 5, "F21_x_C2", _block_direct_gens(_affine_subgroup_gens(7, 3), _cyclic_gen(2), 2), 25.0),
        (14, 5, "D7_wr_C2", _wreath_gens(_dihedral_gens(7), _cyclic_gen(2), 2), 25.0),
        (14, 5, "D7_x_C2", _block_direct_gens(_dihedral_gens(7), _cyclic_gen(2), 2), 25.0),
        (14, 5, "C7_wr_C2", _wreath_gens(_cyclic_gen(7), _cyclic_gen(2), 2), 25.0),
        (14, 5, "D14", _dihedral_gens(14), 30.0),
        (14, 5, "C14", _cyclic_gen(14), 30.0),
        (14, 5, "AGL(1,13)+1fix", _fix_tail(_affine_subgroup_gens(13, 12), 1), 25.0),
        (14, 5, "Z13_x_Z6+1fix", _fix_tail(_affine_subgroup_gens(13, 6), 1), 25.0),
        (14, 5, "Z13_x_Z4+1fix", _fix_tail(_affine_subgroup_gens(13, 4), 1), 25.0),
        (14, 5, "Z13_x_Z3+1fix", _fix_tail(_affine_subgroup_gens(13, 3), 1), 25.0),
        (14, 5, "PSL(2,11)+2fix", _fix_tail(_psl2_gens(11), 2), 25.0),
        (14, 5, "PSL(2,7)_plus_PSL(2,5)", _disjoint_union_gens(_psl2_gens(7), _psl2_gens(5)), 25.0),
        # 4. H3 Frontier: (19, 6) & (20, 6) — BREAKS KUSHILEVITZ IF FOUND!
        (19, 6, "AGL(1,19)", _affine_subgroup_gens(19, 18), 30.0),
        (19, 6, "Z19_x_Z9_Paley", _affine_subgroup_gens(19, 9), 30.0),
        (19, 6, "Z19_x_Z6", _affine_subgroup_gens(19, 6), 30.0),
        (20, 6, "PGL(2,19)", _pgl2_gens(19), 30.0),
        (20, 6, "PSL(2,19)", _psl2_gens(19), 30.0),
    ]

    records = []
    out_dir = Path(__file__).resolve().parents[1] / "work"
    out_dir.mkdir(parents=True, exist_ok=True)
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)

    for n, d, gname, gens, tlim in jobs:
        r = search_group_invariant_witness(n, d, gens, gname, time_limit_sec=tlim)
        v_str = (
            f"deg={r.verdict.degree}, s={r.verdict.max_sensitivity}, exp={r.verdict.exponent:.5f}, beats={r.verdict.beats_kushilevitz}"
            if r.verdict
            else ""
        )
        print(
            f"[n={n:2d}, d={d}] {gname:28s} | val_orb={r.num_value_orbits:5d}, mon_orb={r.num_monomial_orbits:4d} "
            f"| {r.status:14s} ({r.elapsed_sec:5.2f}s) {v_str}",
            flush=True,
        )
        rec = {
            "n": n,
            "d": d,
            "group": gname,
            "num_value_orbits": r.num_value_orbits,
            "num_monomial_orbits": r.num_monomial_orbits,
            "status": r.status,
            "elapsed_sec": round(r.elapsed_sec, 4),
            "beats_kushilevitz": r.verdict.beats_kushilevitz if r.verdict else False,
            "cert_sha256": r.verdict.cert_sha256 if r.verdict else None,
        }
        records.append(rec)
        if r.status == "FOUND" and r.truth_table is not None and r.verdict is not None:
            cert_path = cert_dir / f"witness_{n}_{d}_{gname.replace('(', '_').replace(')', '').replace(',', '_')}.json"
            cert_path.write_text(
                json.dumps(
                    {
                        "n": n,
                        "d": d,
                        "group": gname,
                        "verdict": r.verdict.__dict__,
                        "orbit_poly_coeffs": r.orbit_poly_coeffs,
                        "truth_table": r.truth_table,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            if r.verdict.beats_kushilevitz:
                print(f"!!! BREAKTHROUGH WITNESS CERTIFIED AND SAVED TO {cert_path} !!!", flush=True)

    (out_dir / "tier0_group_search.json").write_text(json.dumps(records, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
