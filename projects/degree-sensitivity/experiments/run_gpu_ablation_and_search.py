"""GPU Autoresearch Ablation: Elser RRR (A/B) vs Smooth Quartic Booleanity Energy on W_{<=d} (C).

Tests on verified benchmarks (6,3), (9,4), (12,5), then deploys the winning GPU engine
on (13,5) (benchmark discovery) and (14,5) (H1 Kushilevitz breaker!).
Every hit is independently certified with ZERO floating-point tolerance via mri.certificates.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import torch

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
for p in (str(ROOT), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

from degsens.gpu_dr_search import build_low_degree_mask, fwht_inplace_batched  # noqa: E402
from mri.certificates import BooleanWitnessVerdict, verify_boolean_witness  # noqa: E402


def proj_deg(u: torch.Tensor, deg_mask: torch.Tensor) -> torch.Tensor:
    return fwht_inplace_batched(fwht_inplace_batched(u) * deg_mask)


def run_smooth_quartic_gpu(
    n: int,
    d: int,
    *,
    batch_size: int = 512,
    steps: int = 4000,
    lr: float = 0.08,
    orig_weight: float = 20.0,
    seed: int = 42,
    antipodal_mode: int | None = None,
    check_every: int = 200,
) -> tuple[BooleanWitnessVerdict | None, list[int] | None, dict]:
    """Minimize E[f^2(1-f)^2] + orig_weight * (f(0)^2 + mean_i (1-f(e_i))^2) over f in W_{<=d}."""
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    torch.manual_seed(seed)
    t0 = time.perf_counter()
    size = 1 << n
    deg_mask = build_low_degree_mask(n, d, device).unsqueeze(0)
    ones_idx = torch.tensor([1 << i for i in range(n)], dtype=torch.long, device=device)

    # Parameterize directly in Fourier space: only active modes |S| <= d are optimized!
    # Even simpler: maintain full Fourier tensor h of shape (B, 2^n), masked by deg_mask.
    init_f = torch.rand((batch_size, size), device=device) * 0.6 + 0.2
    init_f[:, 0] = 0.0
    init_f[:, ones_idx] = 1.0
    if antipodal_mode == -1:
        init_f = 0.5 * (init_f + (1.0 - torch.flip(init_f, dims=[1])))
    h = fwht_inplace_batched(init_f) * deg_mask
    h = h.detach().clone().requires_grad_(True)

    opt = torch.optim.Adam([h], lr=lr)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=lr * 0.05)

    best_loss = float("inf")
    best_max_bool_err = float("inf")
    found_verdict: BooleanWitnessVerdict | None = None
    found_tt: list[int] | None = None
    hit_step = -1

    # For antipodal_mode == -1 (f(bar x) = 1 - f(x)): even-weight non-zero Fourier modes vanish!
    if antipodal_mode == -1:
        pop = torch.zeros(size, dtype=torch.int32)
        for m in range(1, size):
            pop[m] = pop[m & (m - 1)] + 1
        anti_mask = ((pop == 0) | ((pop % 2 == 1) & (pop <= d))).to(dtype=torch.float32, device=device).unsqueeze(0)
        active_mask = deg_mask * anti_mask
    else:
        active_mask = deg_mask

    for step in range(1, steps + 1):
        opt.zero_grad(set_to_none=True)
        h_masked = h * active_mask
        f = fwht_inplace_batched(h_masked)
        # Exact Booleanity loss: f^2 (1 - f)^2
        bool_loss = (f * f * (1.0 - f) * (1.0 - f)).mean(dim=1)
        # Exact origin sensitivity boundary loss
        orig_loss = f[:, 0].pow(2) + (1.0 - f[:, ones_idx]).pow(2).mean(dim=1)
        per_sample = bool_loss + orig_weight * orig_loss
        loss = per_sample.sum()
        loss.backward()
        opt.step()
        sched.step()

        if step % check_every == 0 or step == steps:
            with torch.no_grad():
                f_eval = fwht_inplace_batched(h * active_mask)
                bl = (f_eval * f_eval * (1.0 - f_eval) * (1.0 - f_eval)).mean(dim=1)
                ol = f_eval[:, 0].pow(2) + (1.0 - f_eval[:, ones_idx]).pow(2).mean(dim=1)
                tot = bl + orig_weight * ol
                idx = int(torch.argmin(tot).item())
                cur_loss = float(tot[idx].item())
                f_best = f_eval[idx]
                rounded = (f_best >= 0.5).to(dtype=torch.float32)
                max_err = float((f_best - rounded).abs().max().item())
                s0_ok = (rounded[0].item() == 0.0) and bool((rounded[ones_idx] == 1.0).all().item())
                if cur_loss < best_loss:
                    best_loss = cur_loss
                if max_err < best_max_bool_err and s0_ok:
                    best_max_bool_err = max_err

                # Check exact integer verification whenever rounded candidate is close or s0_ok & low loss!
                if s0_ok and (max_err < 0.25 or cur_loss < 1e-4):
                    # Check top-5 lowest-loss candidates!
                    top_k = torch.topk(tot, k=min(8, batch_size), largest=False).indices.tolist()
                    for ci in top_k:
                        fc = f_eval[ci]
                        rc = (fc >= 0.5).to(dtype=torch.float32)
                        if rc[0].item() != 0.0 or not bool((rc[ones_idx] == 1.0).all().item()):
                            continue
                        # Quick GPU degree check before full Python exact Mobius
                        p_rc = proj_deg(rc.unsqueeze(0), deg_mask).squeeze(0)
                        if float((rc - p_rc).abs().max().item()) < 0.05:
                            tt = [int(v) for v in rc.cpu().tolist()]
                            verdict = verify_boolean_witness(tt, n, claimed_max_degree=d)
                            if verdict.valid and verdict.sensitivity_origin == n and verdict.degree <= d:
                                found_verdict = verdict
                                found_tt = tt
                                hit_step = step
                                print(
                                    f"  [HIT! step={step}] EXACT VERIFIED ({n}, {verdict.degree}, s={verdict.max_sensitivity}) "
                                    f"exp={verdict.exponent:.5f} beats={verdict.beats_kushilevitz} "
                                    f"time={time.perf_counter()-t0:.2f}s",
                                    flush=True,
                                )
                                break
                if found_verdict is not None:
                    break
                if step % (check_every * 5) == 0 or step == check_every:
                    print(
                        f"  [Smooth n={n},d={d} step={step:4d}] loss={cur_loss:.6f} max_err={max_err:.4f} "
                        f"s0_ok={s0_ok} elapsed={time.perf_counter()-t0:.2f}s",
                        flush=True,
                    )

    return found_verdict, found_tt, {
        "method": "smooth_quartic_adam",
        "n": n,
        "d": d,
        "batch_size": batch_size,
        "steps": steps,
        "antipodal_mode": antipodal_mode,
        "found": found_verdict is not None,
        "hit_step": hit_step,
        "best_loss": round(best_loss, 8),
        "best_max_bool_err": round(best_max_bool_err, 6),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(__file__).resolve().parents[1] / "work"
    work_dir.mkdir(parents=True, exist_ok=True)

    jobs = [
        (6, 3, 256, 1500, 0.1, None, 201),
        (9, 4, 512, 2500, 0.08, None, 202),
        (12, 5, 512, 3000, 0.06, None, 203),
        (13, 5, 512, 5000, 0.05, None, 204),
        (13, 5, 512, 5000, 0.05, -1, 205),
        (14, 5, 512, 6000, 0.05, None, 206),
        (14, 5, 512, 6000, 0.05, -1, 207),
    ]
    all_stats = []
    for n, d, bs, steps, lr, anti, seed in jobs:
        print(f"\n=== SMOOTH QUARTIC GPU: n={n}, d={d}, batch={bs}, steps={steps}, anti={anti} ===", flush=True)
        v, tt, st = run_smooth_quartic_gpu(
            n, d, batch_size=bs, steps=steps, lr=lr, seed=seed, antipodal_mode=anti, check_every=200
        )
        all_stats.append(st)
        if v is not None and tt is not None:
            cpath = cert_dir / f"gpu_smooth_{n}_{d}_anti{anti}_seed{seed}.json"
            cpath.write_text(
                json.dumps({"n": n, "d": d, "stats": st, "verdict": v.__dict__, "truth_table": tt}, indent=2),
                encoding="utf-8",
            )
            print(f"  CERTIFIED WITNESS SAVED: {cpath}", flush=True)

    (work_dir / "tier0_gpu_smooth_stats.json").write_text(json.dumps(all_stats, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
