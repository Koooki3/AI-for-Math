"""GPU-Batched Douglas-Rachford / Difference-Map FWHT Search for Boolean (n, d) Witnesses.

Searches the UNRESTRICTED space of all Boolean functions f: {0,1}^n -> {0,1}
satisfying:
  Set A (Boolean + full origin sensitivity): f(x) in {0, 1}, f(0) = 0, f(e_i) = 1.
  Set B (Real polynomial degree <= d):       Walsh-Hadamard coeff f_hat(S) = 0 for all |S| > d.

Both projections Pi_A and Pi_B are exact Euclidean projections:
  - Pi_A: clamp f(0)=0, f(e_i)=1, round remaining entries to {0, 1}.
  - Pi_B: Fast Walsh-Hadamard Transform (O(n * 2^n)), zero |S| > d, inverse FWHT.

Runs hundreds of parallel trajectories simultaneously on CUDA GPU (or CPU fallback).
Every candidate hitting low residual is IMMEDIATELY verified with 100% exact
arbitrary-precision integer Mobius transform via mri.certificates.verify_boolean_witness!
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import torch

ROOT = Path(__file__).resolve().parents[4]
SRC = Path(__file__).resolve().parents[1]
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from mri.certificates import BooleanWitnessVerdict, verify_boolean_witness  # noqa: E402


def fwht_inplace_batched(x: torch.Tensor) -> torch.Tensor:
    """In-place normalized orthogonal Fast Walsh-Hadamard Transform along last dim (size 2^n).

    Input shape: (B, 2^n). Since H / sqrt(2^n) is symmetric orthogonal, applying it twice
    is the exact identity!
    """
    b, size = x.shape
    n = size.bit_length() - 1
    assert (1 << n) == size
    out = x
    for bit in range(n):
        step = 1 << bit
        view = out.view(b, -1, 2, step)
        u = view[:, :, 0, :]
        v = view[:, :, 1, :]
        a = u + v
        c = u - v
        out = torch.stack((a, c), dim=2).reshape(b, size)
    return out * (size ** -0.5)


def build_low_degree_mask(n: int, d: int, device: torch.device) -> torch.Tensor:
    """Boolean float mask of length 2^n: 1.0 iff popcount(mask) <= d else 0.0."""
    pop = torch.zeros(1 << n, dtype=torch.int32)
    for m in range(1, 1 << n):
        pop[m] = pop[m & (m - 1)] + 1
    return (pop <= d).to(dtype=torch.float32, device=device)


def run_dr_search(
    n: int,
    d: int,
    *,
    batch_size: int = 256,
    max_iters: int = 4000,
    beta: float = 0.9,
    seed: int = 42,
    antipodal_mode: int | None = None,  # None, +1 (f(bar x)=f(x)), -1 (f(bar x)=1-f(x))
    check_every: int = 100,
    verbose: bool = True,
) -> tuple[BooleanWitnessVerdict | None, list[int] | None, dict]:
    """Run batched Douglas-Rachford (Difference Map) on CUDA GPU."""
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    torch.manual_seed(seed)
    t0 = time.perf_counter()

    size = 1 << n
    deg_mask = build_low_degree_mask(n, d, device).unsqueeze(0)  # (1, 2^n)
    ones_idx = torch.tensor([1 << i for i in range(n)], dtype=torch.long, device=device)

    # Initialize z in [0, 1] randomly around 0.5 with exact boundary values
    z = torch.rand((batch_size, size), device=device, dtype=torch.float32)

    def proj_bool(u: torch.Tensor) -> torch.Tensor:
        y = (u >= 0.5).to(dtype=torch.float32)
        y[:, 0] = 0.0
        y[:, ones_idx] = 1.0
        if antipodal_mode == -1:
            # Force f(bar x) = 1 - f(x): average (u(x) + (1 - u(bar x))) / 2 >= 0.5
            u_sym = 0.5 * (u + (1.0 - torch.flip(u, dims=[1])))
            y = (u_sym >= 0.5).to(dtype=torch.float32)
            y[:, 0] = 0.0
            y[:, ones_idx] = 1.0
            y[:, size - 1] = 1.0
            y[:, (size - 1) ^ ones_idx] = 0.0
        elif antipodal_mode == 1:
            u_sym = 0.5 * (u + torch.flip(u, dims=[1]))
            y = (u_sym >= 0.5).to(dtype=torch.float32)
            y[:, 0] = 0.0
            y[:, ones_idx] = 1.0
            y[:, size - 1] = 0.0
            y[:, (size - 1) ^ ones_idx] = 1.0
        return y

    def proj_deg(u: torch.Tensor) -> torch.Tensor:
        h = fwht_inplace_batched(u)
        h = h * deg_mask
        return fwht_inplace_batched(h)

    best_l2 = float("inf")
    best_max_err = float("inf")
    found_verdict: BooleanWitnessVerdict | None = None
    found_tt: list[int] | None = None
    hit_iter = -1

    for it in range(1, max_iters + 1):
        # Standard Douglas-Rachford / Difference Map (Elser):
        # yA = Pi_A(z), rA = 2*yA - z
        # yB = Pi_B(rA)
        # z <- z + beta * (yB - yA)
        y_a = proj_bool(z)
        y_b = proj_deg(2.0 * y_a - z)
        z = z + beta * (y_b - y_a)

        if it % check_every == 0 or it == max_iters:
            # Check exact degree-<=d projection of the Boolean candidate y_a!
            # Notice: y_a is ALREADY Boolean with f(0)=0, f(e_i)=1!
            # Its distance to B is ||y_a - Pi_B(y_a)||_inf! If < 0.01, check EXACT integer Mobius!
            p_ya = proj_deg(y_a)
            diff = (y_a - p_ya).abs()
            max_errs = diff.max(dim=1).values
            l2_errs = (diff * diff).sum(dim=1).sqrt()
            min_idx = int(torch.argmin(max_errs).item())
            cur_max = float(max_errs[min_idx].item())
            cur_l2 = float(l2_errs[min_idx].item())
            if cur_max < best_max_err:
                best_max_err = cur_max
            if cur_l2 < best_l2:
                best_l2 = cur_l2

            # Also check rounded y_b directly!
            yb_round = proj_bool(y_b)
            p_yb = proj_deg(yb_round)
            max_errs_b = (yb_round - p_yb).abs().max(dim=1).values
            min_idx_b = int(torch.argmin(max_errs_b).item())
            cur_max_b = float(max_errs_b[min_idx_b].item())

            cand_tensor = None
            if cur_max < 1e-3:
                cand_tensor = y_a[min_idx]
            elif cur_max_b < 1e-3:
                cand_tensor = yb_round[min_idx_b]

            if cand_tensor is not None:
                tt = [int(v) for v in cand_tensor.cpu().tolist()]
                verdict = verify_boolean_witness(tt, n, claimed_max_degree=d)
                if verdict.valid and verdict.sensitivity_origin == n and verdict.degree <= d:
                    found_verdict = verdict
                    found_tt = tt
                    hit_iter = it
                    if verbose:
                        print(
                            f"  [HIT! iter={it}] EXACT VERIFIED ({n}, {verdict.degree}, s={verdict.max_sensitivity}) "
                            f"exp={verdict.exponent:.5f} beats={verdict.beats_kushilevitz} "
                            f"time={time.perf_counter()-t0:.2f}s",
                            flush=True,
                        )
                    break

            if verbose and (it % (check_every * 5) == 0 or it == check_every):
                print(
                    f"  [n={n},d={d} it={it:4d}] best_max_err={min(cur_max, cur_max_b):.5f} "
                    f"best_l2={cur_l2:.4f} elapsed={time.perf_counter()-t0:.2f}s",
                    flush=True,
                )

    stats = {
        "n": n,
        "d": d,
        "device": str(device),
        "batch_size": batch_size,
        "max_iters": max_iters,
        "beta": beta,
        "antipodal_mode": antipodal_mode,
        "found": found_verdict is not None,
        "hit_iter": hit_iter,
        "best_max_err": round(best_max_err, 6),
        "best_l2": round(best_l2, 6),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    return found_verdict, found_tt, stats


def main() -> None:
    cert_dir = Path(__file__).resolve().parents[2] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(__file__).resolve().parents[2] / "work"
    work_dir.mkdir(parents=True, exist_ok=True)

    runs = [
        (6, 3, 128, 500, 0.9, None, 101),
        (9, 4, 256, 2000, 0.9, None, 102),
        (13, 5, 512, 6000, 0.9, None, 103),
        (13, 5, 512, 6000, 0.9, -1, 104),
        (14, 5, 512, 8000, 0.9, None, 105),
        (14, 5, 512, 8000, 0.9, -1, 106),
        (14, 5, 512, 8000, 0.9, 1, 107),
    ]
    all_stats = []
    for n, d, bs, iters, beta, anti, seed in runs:
        print(f"\n=== GPU DR SEARCH: n={n}, d={d}, batch={bs}, iters={iters}, anti={anti} ===", flush=True)
        verdict, tt, st = run_dr_search(
            n, d, batch_size=bs, max_iters=iters, beta=beta, seed=seed, antipodal_mode=anti, check_every=100
        )
        all_stats.append(st)
        if verdict is not None and tt is not None:
            cpath = cert_dir / f"gpu_dr_{n}_{d}_anti{anti}_seed{seed}.json"
            cpath.write_text(
                json.dumps({"n": n, "d": d, "stats": st, "verdict": verdict.__dict__, "truth_table": tt}, indent=2),
                encoding="utf-8",
            )
            print(f"  Saved exact certified witness to {cpath}", flush=True)
    (work_dir / "tier0_gpu_dr_stats.json").write_text(json.dumps(all_stats, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
