"""Tier-0 Block-Wreath Tensor-Compressed Exact MILP Sweep (up to n=37, d=9!)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.block_wreath_search import search_wreath_witness  # noqa: E402


def _sym_gens(m: int) -> list[tuple[int, ...]]:
    if m <= 1:
        return []
    swap = (1, 0) + tuple(range(2, m))
    cyc = tuple((i + 1) % m for i in range(m))
    return [swap, cyc] if m >= 3 else [swap]


def _dih_gens(m: int) -> list[tuple[int, ...]]:
    return [tuple((i + 1) % m for i in range(m)), tuple((m - 1 - i) % m for i in range(m))]


def _cyc_gens(m: int) -> list[tuple[int, ...]]:
    return [tuple((i + 1) % m for i in range(m))]


def _psl2_5_gens() -> list[tuple[int, ...]]:
    inf = 5
    t = tuple((x + 1) % 5 if x < 5 else inf for x in range(6))
    s = tuple(0 if x == inf else (inf if x == 0 else (-pow(x, -1, 5)) % 5) for x in range(6))
    return [t, s]


def main() -> None:
    jobs = [
        # Sanity checks (must find!)
        ("SANITY_9_4_S3wrS3", 3, _sym_gens(3), 3, 0, [], 4, 10.0),
        ("SANITY_18_6_A5wrS3", 6, _psl2_5_gens(), 3, 0, [], 6, 15.0),
        # Benchmark (13, 5) discovery
        ("B5_13_S3wrS4+1", 3, _sym_gens(3), 4, 1, [], 5, 20.0),
        ("B5_13_S2wrS6+1", 2, _sym_gens(2), 6, 1, [], 5, 20.0),
        ("B5_13_S4wrS3+1", 4, _sym_gens(4), 3, 1, [], 5, 20.0),
        ("B5_13_D4wrS3+1", 4, _dih_gens(4), 3, 1, [], 5, 20.0),
        ("B5_13_A5wrS2+1", 6, _psl2_5_gens(), 2, 1, [], 5, 20.0),
        ("B5_13_D6wrS2+1", 6, _dih_gens(6), 2, 1, [], 5, 20.0),
        ("B5_13_S3wrS3+S4", 3, _sym_gens(3), 3, 4, _sym_gens(4), 5, 20.0),
        ("B5_13_D5wrS2+S3", 5, _dih_gens(5), 2, 3, _sym_gens(3), 5, 20.0),
        ("B5_13_C3wrS4+1", 3, _cyc_gens(3), 4, 1, [], 5, 25.0),
        # H1 Frontier: (14, 5) — BREAKS KUSHILEVITZ IF FOUND!
        ("H1_14_5_S3wrS4+S2", 3, _sym_gens(3), 4, 2, _sym_gens(2), 5, 25.0),
        ("H1_14_5_S2wrS7", 2, _sym_gens(2), 7, 0, [], 5, 25.0),
        ("H1_14_5_S4wrS3+S2", 4, _sym_gens(4), 3, 2, _sym_gens(2), 5, 25.0),
        ("H1_14_5_D4wrS3+S2", 4, _dih_gens(4), 3, 2, _sym_gens(2), 5, 25.0),
        ("H1_14_5_A5wrS2+S2", 6, _psl2_5_gens(), 2, 2, _sym_gens(2), 5, 25.0),
        ("H1_14_5_D6wrS2+S2", 6, _dih_gens(6), 2, 2, _sym_gens(2), 5, 25.0),
        ("H1_14_5_D5wrS2+S4", 5, _dih_gens(5), 2, 4, _sym_gens(4), 5, 25.0),
        ("H1_14_5_S3wrS3+S5", 3, _sym_gens(3), 3, 5, _sym_gens(5), 5, 25.0),
        ("H1_14_5_S3wrS3+D5", 3, _sym_gens(3), 3, 5, _dih_gens(5), 5, 25.0),
        ("H1_14_5_S7wrS2", 7, _sym_gens(7), 2, 0, [], 5, 20.0),
        # H3 Frontier: (19, 6), (20, 6) — BREAKS KUSHILEVITZ IF FOUND!
        ("H3_19_6_A5wrS3+1", 6, _psl2_5_gens(), 3, 1, [], 6, 30.0),
        ("H3_19_6_S3wrS6+1", 3, _sym_gens(3), 6, 1, [], 6, 30.0),
        ("H3_19_6_S2wrS9+1", 2, _sym_gens(2), 9, 1, [], 6, 30.0),
        ("H3_19_6_S4wrS4+S3", 4, _sym_gens(4), 4, 3, _sym_gens(3), 6, 30.0),
        ("H3_19_6_D5wrS3+S4", 5, _dih_gens(5), 3, 4, _sym_gens(4), 6, 30.0),
        ("H3_20_6_A5wrS3+S2", 6, _psl2_5_gens(), 3, 2, _sym_gens(2), 6, 30.0),
        ("H3_20_6_S3wrS6+S2", 3, _sym_gens(3), 6, 2, _sym_gens(2), 6, 30.0),
        ("H3_20_6_D5wrS4", 5, _dih_gens(5), 4, 0, [], 6, 30.0),
        ("H3_20_6_S4wrS5", 4, _sym_gens(4), 5, 0, [], 6, 30.0),
        # H3 Frontier: (24, 7), (25, 7), (30, 8), (37, 9) — BREAKS KUSHILEVITZ IF FOUND!
        ("H3_24_7_A5wrS4", 6, _psl2_5_gens(), 4, 0, [], 7, 30.0),
        ("H3_24_7_S3wrS8", 3, _sym_gens(3), 8, 0, [], 7, 30.0),
        ("H3_25_7_A5wrS4+1", 6, _psl2_5_gens(), 4, 1, [], 7, 30.0),
        ("H3_30_8_A5wrS5", 6, _psl2_5_gens(), 5, 0, [], 8, 30.0),
        ("H3_37_9_A5wrS6+1", 6, _psl2_5_gens(), 6, 1, [], 9, 30.0),
    ]

    results = []
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(__file__).resolve().parents[1] / "work"
    work_dir.mkdir(parents=True, exist_ok=True)

    for label, bsz, bgens, kblk, esz, egens, d, tlim in jobs:
        r = search_wreath_witness(
            label=label,
            block_size=bsz,
            block_gens=bgens,
            num_blocks=kblk,
            extra_size=esz,
            extra_gens=egens,
            d=d,
            time_limit_sec=tlim,
        )
        print(
            f"[n={r.n:2d}, d={r.d}] {r.label:22s} | states={r.num_states:5d}, mon={r.num_monomial_orbits:4d} "
            f"| {r.status:20s} ({r.elapsed_sec:5.2f}s) exp={r.exponent:.5f} beats={r.beats_kushilevitz}",
            flush=True,
        )
        results.append(
            {
                "label": r.label,
                "n": r.n,
                "d": r.d,
                "num_states": r.num_states,
                "num_monomial_orbits": r.num_monomial_orbits,
                "status": r.status,
                "elapsed_sec": round(r.elapsed_sec, 4),
                "exponent": round(r.exponent, 6),
                "beats_kushilevitz": r.beats_kushilevitz,
                "cert_sha256": r.cert_sha256,
            }
        )
        if r.status == "FOUND_EXACT_VERIFIED":
            cpath = cert_dir / f"wreath_{r.label}.json"
            cpath.write_text(
                json.dumps(
                    {
                        "label": r.label,
                        "n": r.n,
                        "d": r.d,
                        "exponent": r.exponent,
                        "beats_kushilevitz": r.beats_kushilevitz,
                        "cert_sha256": r.cert_sha256,
                        "monomial_coeffs": r.monomial_coeffs,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            if r.beats_kushilevitz:
                print(f"!!! BREAKTHROUGH WITNESS CERTIFIED: {cpath} !!!", flush=True)

    (work_dir / "tier0_wreath_search.json").write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
