"""Orbit-Projected Diverse-Beta GPU Elser RRR Search for Boolean (n, d) Witnesses.

Combines:
  1. Exact affine subspace projection Pi_{A_{n,d}} (deg <= d, f(0)=0, f(e_i)=1 to 1e-7),
  2. Exact G-orbit symmetrization projection Pi_G on GPU (via scatter_add / index_select),
     compressing search dimension from 2^n down to (# G-orbits) — e.g. 600-3500 dims!
  3. Diverse per-trajectory RRR parameter beta in [0.2, 0.85] across 512-1024 parallel trajectories!
  4. Independent 100% exact integer Mobius verification (mri.certificates) on every hit!

Targets:
  - Benchmark: (12, 5) and (13, 5) under moderate symmetry groups (C13, C3^4+1, C4^3+1, C6^2+1, C2^6+1, S3_diag)
  - H1 Frontier: (14, 5) under ALL MILP-timed-out moderate groups (C14, D14, D7xC2, O_8v+6f, Oh_6f+6f+2, C7^2, C2^7)
  - H3 Frontier: (19, 6) & (20, 6) under Z19xZ6, D19, Johnson J(6,3) S6/A6, Dodecahedron I_h!
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Sequence

import torch

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
EXP = Path(__file__).resolve().parent
for p in (str(ROOT), str(SRC), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.gpu_dr_search import fwht_inplace_batched  # noqa: E402
from degsens.group_search import compute_mask_orbits  # noqa: E402
from mri.certificates import BooleanWitnessVerdict, verify_boolean_witness  # noqa: E402
from run_fast_gpu_search import ExactAffineSubspaceProjector  # noqa: E402
from run_tier0_geometric_groups import _cube_s4_gens, _dodecahedron_gens, _s6_on_triples_gens  # noqa: E402


@torch.no_grad()
def run_orbit_rrr_gpu(
    n: int,
    d: int,
    group_name: str,
    generators: Sequence[tuple[int, ...]],
    *,
    batch_size: int = 512,
    steps: int = 4000,
    seed: int = 42,
    check_every: int = 200,
) -> tuple[BooleanWitnessVerdict | None, list[int] | None, dict]:
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    torch.manual_seed(seed)
    t0 = time.perf_counter()

    orbit_id_list, orbits = compute_mask_orbits(n, generators)
    num_orbits = len(orbits)
    size = 1 << n

    oid_t = torch.tensor(orbit_id_list, dtype=torch.long, device=device)
    oid_sizes = torch.tensor([len(o) for o in orbits], dtype=torch.float32, device=device).unsqueeze(0)  # (1, num_orbits)
    oid_expand = oid_t.unsqueeze(0).expand(batch_size, -1)

    proj = ExactAffineSubspaceProjector(n, d, device)
    ones_idx = proj.idx[1:]

    def proj_group(u: torch.Tensor) -> torch.Tensor:
        """Exact orthogonal projection onto G-invariant functions: replace each mask by its orbit mean."""
        b = u.shape[0]
        sums = torch.zeros((b, num_orbits), dtype=torch.float32, device=device)
        idx = oid_t.unsqueeze(0).expand(b, -1)
        sums.scatter_add_(1, idx, u)
        means = sums / oid_sizes
        return torch.gather(means, 1, idx)

    def proj_subspace(u: torch.Tensor) -> torch.Tensor:
        # Since G commutes with FWHT degree projection AND preserves {0} and {e_1..e_n},
        # Pi_G and Pi_{A_{n,d}} COMMUTE! So Pi_{A_{n,d} cap G} = Pi_{A_{n,d}}(Pi_G(u)) is EXACT!
        return proj.proj_affine(proj_group(u))

    # Diverse per-trajectory beta across [0.25, 0.80]
    betas = torch.linspace(0.25, 0.80, batch_size, device=device).unsqueeze(1)

    # Initialize z directly in G-invariant space near A_{n,d}
    z_orb = torch.rand((batch_size, num_orbits), device=device)
    z = proj_subspace(torch.gather(z_orb, 1, oid_expand))
    z.add_(proj_group(torch.randn((batch_size, size), device=device) * 0.25))

    found_verdict: BooleanWitnessVerdict | None = None
    found_tt: list[int] | None = None
    hit_step = -1
    best_l2 = float("inf")
    best_ce = float("inf")

    for step in range(1, steps + 1):
        y_b = proj_subspace(z)
        r_b = 2.0 * y_b - z
        # Group-invariant Boolean projection: round orbit averages to {0, 1}
        r_orb = proj_group(r_b)
        y_a = (r_orb >= 0.5).to(dtype=torch.float32)
        y_a[:, 0] = 0.0
        y_a[:, ones_idx] = 1.0
        z.add_(betas * (y_a - y_b))

        if step % check_every == 0 or step == steps:
            diff = (y_a - y_b).abs()
            l2_errs = (diff * diff).sum(dim=1).sqrt()
            min_i = int(torch.argmin(l2_errs).item())
            cur_l2 = float(l2_errs[min_i].item())
            best_l2 = min(best_l2, cur_l2)

            top_idx = torch.topk(l2_errs, k=min(8, batch_size), largest=False).indices
            cands = (proj_group(y_b[top_idx]) >= 0.5).to(dtype=torch.float32)
            cands[:, 0] = 0.0
            cands[:, ones_idx] = 1.0
            pc = fwht_inplace_batched(fwht_inplace_batched(cands) * proj.deg_mask)
            cerrs = (cands - pc).abs().max(dim=1).values
            cur_ce = float(cerrs.min().item())
            best_ce = min(best_ce, cur_ce)

            if cur_ce < 0.05:
                for k_i in range(len(top_idx)):
                    if float(cerrs[k_i].item()) < 0.05:
                        tt = [int(v) for v in cands[k_i].cpu().tolist()]
                        verdict = verify_boolean_witness(tt, n, claimed_max_degree=d)
                        if verdict.valid and verdict.sensitivity_origin == n and verdict.degree <= d:
                            found_verdict = verdict
                            found_tt = tt
                            hit_step = step
                            break
            if found_verdict is not None:
                break

    elapsed = time.perf_counter() - t0
    st = {
        "n": n,
        "d": d,
        "group": group_name,
        "num_orbits": num_orbits,
        "batch_size": batch_size,
        "steps": steps,
        "found": found_verdict is not None,
        "hit_step": hit_step,
        "best_l2": round(best_l2, 4),
        "best_round_deg_err": round(best_ce, 4),
        "elapsed_sec": round(elapsed, 2),
        "beats_kushilevitz": found_verdict.beats_kushilevitz if found_verdict else False,
    }
    return found_verdict, found_tt, st


def _cyc(m: int) -> tuple[int, ...]:
    return tuple((i + 1) % m for i in range(m))


def _block_cyc(block_size: int, num_blocks: int, extra: int = 0) -> list[tuple[int, ...]]:
    """Diagonal cyclic rotation inside all blocks simultaneously + optional cyclic swap of blocks."""
    n = block_size * num_blocks + extra
    g_in = list(range(n))
    for b in range(num_blocks):
        for i in range(block_size):
            g_in[b * block_size + i] = b * block_size + (i + 1) % block_size
    g_out = list(range(n))
    for b in range(num_blocks):
        nb = (b + 1) % num_blocks
        for i in range(block_size):
            g_out[b * block_size + i] = nb * block_size + i
    return [tuple(g_in), tuple(g_out)]


def _single_perm_cycles(lengths: Sequence[int]) -> list[tuple[int, ...]]:
    perm = []
    off = 0
    for L in lengths:
        perm.extend(off + ((i + 1) % L) for i in range(L))
        off += L
    return [tuple(perm)]


def _affine_sub(p: int, k: int) -> list[tuple[int, ...]]:
    g = 2
    while len({pow(g, j, p) for j in range(1, p)}) < p - 1:
        g += 1
    a = pow(g, (p - 1) // k, p)
    return [tuple((x + 1) % p for x in range(p)), tuple((a * x) % p for x in range(p))]


def main() -> None:
    s4_oh = _cube_s4_gens(with_inversion=True)
    s4_o = _cube_s4_gens(with_inversion=False)

    jobs = [
        # Sanity: (12, 5) with C3 diagonal on 3+3+3+3 (must hit fast!)
        (12, 5, "SANITY_C3_4blk", _single_perm_cycles([3, 3, 3, 3]), 512, 2000),
        # Benchmark (13, 5) across moderate symmetries (including MILP-timed-out C13!)
        (13, 5, "C13", [_cyc(13)], 512, 4000),
        (13, 5, "C6_C6_1", _single_perm_cycles([6, 6, 1]), 512, 4000),
        (13, 5, "C4_C4_C4_1", _single_perm_cycles([4, 4, 4, 1]), 512, 4000),
        (13, 5, "C3_x4_1", _single_perm_cycles([3, 3, 3, 3, 1]), 512, 4000),
        (13, 5, "C3_blk_C4_1", _block_cyc(3, 4, 1), 512, 4000),
        (13, 5, "C2_x6_1", _single_perm_cycles([2, 2, 2, 2, 2, 2, 1]), 512, 4000),
        (13, 5, "C5_C5_3", _single_perm_cycles([5, 5, 3]), 512, 4000),
        # H1 Frontier (14, 5) — MILP-timed-out moderate symmetries!
        (14, 5, "D14", [_cyc(14), tuple((13 - i) for i in range(14))], 512, 5000),
        (14, 5, "C14", [_cyc(14)], 512, 5000),
        (14, 5, "RhombicDodec_O", s4_o["14_8v+6f"], 512, 5000),
        (14, 5, "Oh_6f+6f+2", s4_oh["14_6f+6f+2"], 512, 5000),
        (14, 5, "C7_C7_diag", _single_perm_cycles([7, 7]), 512, 5000),
        (14, 5, "C6_C6_C2", _single_perm_cycles([6, 6, 2]), 512, 5000),
        (14, 5, "C3_blk_C4_2", _block_cyc(3, 4, 2), 512, 5000),
        # H3 Frontier (19, 6) & (20, 6) — BREAKS KUSHILEVITZ IF FOUND!
        (19, 6, "Z19_x_Z6", _affine_sub(19, 6), 128, 3000),
        (20, 6, "Johnson_J63_S6", _s6_on_triples_gens(alternating=False), 64, 3000),
        (20, 6, "Johnson_J63_A6", _s6_on_triples_gens(alternating=True), 64, 3000),
        (20, 6, "Dodecahedron_Ih", _dodecahedron_gens(with_inversion=True), 64, 3000),
    ]

    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(__file__).resolve().parents[1] / "work"
    work_dir.mkdir(parents=True, exist_ok=True)
    all_stats = []

    for idx, (n, d, gname, gens, bs, steps) in enumerate(jobs):
        v, tt, st = run_orbit_rrr_gpu(n, d, gname, gens, batch_size=bs, steps=steps, seed=500 + idx)
        all_stats.append(st)
        tag = f"HIT@{st['hit_step']} exp={v.exponent:.5f} beats={v.beats_kushilevitz}" if v else f"no_hit (l2={st['best_l2']}, deg_err={st['best_round_deg_err']})"
        print(
            f"[n={n:2d}, d={d}] {gname:18s} | orb={st['num_orbits']:5d} | {tag:40s} ({st['elapsed_sec']:5.2f}s)",
            flush=True,
        )
        if v is not None and tt is not None:
            cpath = cert_dir / f"orbit_rrr_{n}_{d}_{gname}.json"
            cpath.write_text(
                json.dumps({"stats": st, "verdict": v.__dict__, "truth_table": tt}, indent=2),
                encoding="utf-8",
            )
            if v.beats_kushilevitz:
                print(f"!!! BREAKTHROUGH WITNESS CERTIFIED: {cpath} !!!", flush=True)

    (work_dir / "tier0_orbit_gpu_rrr.json").write_text(json.dumps(all_stats, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
