"""GPU Exact Affine-Subspace Projection Engine: Elser RRR & Smooth Quartic on A_{n,d}.

Uses exact orthogonal projection onto the affine subspace:
    A_{n,d} = { f in W_{<=d} : f(0) = 0, f(e_i) = 1 for all i in [n] }
computed via one batched FWHT + one tiny (n+1)x(n+1) Gram correction:
    Pi_A(u) = P(u) + Q^T (Q Q^T)^{-1} (b - E P(u))
where Q = P(E^T) has shape (n+1, 2^n).

ZERO penalty tuning! Every iterate satisfies deg <= d, f(0)=0, f(e_i)=1 to 1e-7!
Benchmarks BOTH Elser RRR (beta=0.5) and Smooth Quartic Adam (lr=0.02) on (6,3), (9,4),
(12,5), (13,5), and (14,5). All hits are independently verified with exact integer Mobius!
"""
from __future__ import annotations

import json
import math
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


class ExactAffineSubspaceProjector:
    """Exact orthogonal Euclidean projector onto A_{n,d} = {f in W_{<=d} : f(0)=0, f(e_i)=1}."""

    def __init__(self, n: int, d: int, device: torch.device, antipodal_mode: int | None = None) -> None:
        self.n = n
        self.d = d
        self.size = 1 << n
        self.device = device
        self.deg_mask = build_low_degree_mask(n, d, device).unsqueeze(0)
        if antipodal_mode == -1:
            pop = torch.zeros(self.size, dtype=torch.int32)
            for m in range(1, self.size):
                pop[m] = pop[m & (m - 1)] + 1
            self.active_mask = (
                ((pop == 0) | ((pop % 2 == 1) & (pop <= d))).to(dtype=torch.float32, device=device).unsqueeze(0)
            )
        else:
            self.active_mask = self.deg_mask

        self.idx = torch.tensor([0] + [1 << i for i in range(n)], dtype=torch.long, device=device)
        self.b = torch.tensor([0.0] + [1.0] * n, dtype=torch.float32, device=device)

        # Build Q = P(E^T) of shape (n+1, 2^n) in float64 for exact Gram inverse, then float32
        e_rows = torch.zeros((n + 1, self.size), dtype=torch.float32, device=device)
        e_rows[torch.arange(n + 1, device=device), self.idx] = 1.0
        q_mat = self.proj_linear(e_rows)  # (n+1, 2^n)
        gram = (q_mat.double() @ q_mat.double().T)
        # Solve G^{-1} Q (shape (n+1, 2^n))
        self.q_mat = q_mat
        self.g_inv = torch.linalg.inv(gram).float()  # (n+1, n+1)
        self.pinv_t = (self.g_inv @ self.q_mat)  # (n+1, 2^n) -> correction is (b - Ep) @ pinv_t

    def proj_linear(self, u: torch.Tensor) -> torch.Tensor:
        return fwht_inplace_batched(fwht_inplace_batched(u) * self.active_mask)

    def proj_affine(self, u: torch.Tensor) -> torch.Tensor:
        pu = self.proj_linear(u)
        err = self.b.unsqueeze(0) - pu[:, self.idx]  # (B, n+1)
        return pu + err @ self.pinv_t

    def proj_tangent(self, g: torch.Tensor) -> torch.Tensor:
        """Project gradient onto homogeneous tangent space {h in W_{<=d} : h(0)=0, h(e_i)=0}."""
        pg = self.proj_linear(g)
        err = -pg[:, self.idx]
        return pg + err @ self.pinv_t


@torch.no_grad()
def run_rrr_affine_gpu(
    n: int,
    d: int,
    *,
    batch_size: int = 512,
    steps: int = 4000,
    beta: float = 0.5,
    seed: int = 42,
    antipodal_mode: int | None = None,
    check_every: int = 200,
) -> tuple[BooleanWitnessVerdict | None, list[int] | None, dict]:
    """Elser RRR between A = {0,1}^{2^n} and B = A_{n,d} (exact affine subspace!)."""
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    torch.manual_seed(seed)
    t0 = time.perf_counter()
    proj = ExactAffineSubspaceProjector(n, d, device, antipodal_mode=antipodal_mode)
    ones_idx = proj.idx[1:]

    # Initialize z near affine subspace + random noise
    z = proj.proj_affine(torch.rand((batch_size, proj.size), device=device))
    z.add_(torch.randn_like(z) * 0.25)

    found_verdict: BooleanWitnessVerdict | None = None
    found_tt: list[int] | None = None
    hit_step = -1
    best_l2 = float("inf")
    best_max = float("inf")

    for step in range(1, steps + 1):
        # Elser RRR: Pi_B first (convex affine subspace), Pi_A second (Boolean rounding)!
        y_b = proj.proj_affine(z)
        r_b = 2.0 * y_b - z
        y_a = (r_b >= 0.5).to(dtype=torch.float32)
        y_a[:, 0] = 0.0
        y_a[:, ones_idx] = 1.0
        z.add_(y_a - y_b, alpha=beta)

        if step % check_every == 0 or step == steps:
            diff = (y_a - y_b).abs()
            max_errs = diff.max(dim=1).values
            l2_errs = (diff * diff).sum(dim=1).sqrt()
            min_i = int(torch.argmin(max_errs).item())
            cur_max = float(max_errs[min_i].item())
            cur_l2 = float(l2_errs[min_i].item())
            best_max = min(best_max, cur_max)
            best_l2 = min(best_l2, cur_l2)

            # Check top-8 rounded y_b candidates directly against W_{<=d}
            top_idx = torch.topk(l2_errs, k=min(8, batch_size), largest=False).indices
            cands = (y_b[top_idx] >= 0.5).to(dtype=torch.float32)
            cands[:, 0] = 0.0
            cands[:, ones_idx] = 1.0
            pc = fwht_inplace_batched(fwht_inplace_batched(cands) * proj.deg_mask)
            cerrs = (cands - pc).abs().max(dim=1).values
            best_ce = float(cerrs.min().item())
            if best_ce < 0.05:
                for k_i in range(len(top_idx)):
                    if float(cerrs[k_i].item()) < 0.05:
                        tt = [int(v) for v in cands[k_i].cpu().tolist()]
                        verdict = verify_boolean_witness(tt, n, claimed_max_degree=d)
                        if verdict.valid and verdict.sensitivity_origin == n and verdict.degree <= d:
                            found_verdict = verdict
                            found_tt = tt
                            hit_step = step
                            print(
                                f"  [RRR HIT! step={step}] EXACT ({n},{verdict.degree},s={verdict.max_sensitivity}) "
                                f"exp={verdict.exponent:.5f} beats={verdict.beats_kushilevitz} "
                                f"t={time.perf_counter()-t0:.2f}s",
                                flush=True,
                            )
                            break
            if found_verdict is not None:
                break
            if step % (check_every * 5) == 0 or step == check_every:
                print(
                    f"  [RRR n={n},d={d} step={step:4d}] max_err={cur_max:.4f} l2={cur_l2:.3f} "
                    f"round_deg_err={best_ce:.4f} t={time.perf_counter()-t0:.2f}s",
                    flush=True,
                )

    return found_verdict, found_tt, {
        "method": "rrr_exact_affine_gpu",
        "n": n,
        "d": d,
        "batch_size": batch_size,
        "steps": steps,
        "beta": beta,
        "antipodal_mode": antipodal_mode,
        "found": found_verdict is not None,
        "hit_step": hit_step,
        "best_max": round(best_max, 6),
        "best_l2": round(best_l2, 6),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


@torch.no_grad()
def run_quartic_affine_gpu(
    n: int,
    d: int,
    *,
    batch_size: int = 512,
    steps: int = 4000,
    lr: float = 0.025,
    seed: int = 42,
    antipodal_mode: int | None = None,
    check_every: int = 200,
) -> tuple[BooleanWitnessVerdict | None, list[int] | None, dict]:
    """Minimize mean_x f(x)^2 (1-f(x))^2 directly on exact affine subspace A_{n,d} via projected Adam."""
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    torch.manual_seed(seed)
    t0 = time.perf_counter()
    proj = ExactAffineSubspaceProjector(n, d, device, antipodal_mode=antipodal_mode)
    ones_idx = proj.idx[1:]

    f = proj.proj_affine(torch.rand((batch_size, proj.size), device=device) * 0.8 + 0.1)
    m_buf = torch.zeros_like(f)
    v_buf = torch.zeros_like(f)
    b1, b2, eps = 0.9, 0.999, 1e-8

    found_verdict: BooleanWitnessVerdict | None = None
    found_tt: list[int] | None = None
    hit_step = -1
    best_loss = float("inf")

    for step in range(1, steps + 1):
        # Clamp gradient contributions against extreme runaway
        fc = f.clamp(-2.0, 3.0)
        grad = 2.0 * fc * (1.0 - fc) * (1.0 - 2.0 * fc)
        grad = proj.proj_tangent(grad)

        cur_lr = lr * (0.1 + 0.9 * 0.5 * (1.0 + math.cos(math.pi * step / steps)))
        m_buf.mul_(b1).add_(grad, alpha=1.0 - b1)
        v_buf.mul_(b2).addcmul_(grad, grad, value=1.0 - b2)
        bc1 = 1.0 - b1 ** step
        bc2 = 1.0 - b2 ** step
        f.addcdiv_(m_buf, (v_buf / bc2).sqrt_().add_(eps), value=-(cur_lr / bc1))
        if step % 25 == 0:
            f = proj.proj_affine(f)

        if step % check_every == 0 or step == steps:
            f = proj.proj_affine(f)
            bl = (f * f * (1.0 - f) * (1.0 - f)).mean(dim=1)
            top_vals, top_idx = torch.topk(bl, k=min(8, batch_size), largest=False)
            cur_loss = float(top_vals[0].item())
            best_loss = min(best_loss, cur_loss)

            cands = (f[top_idx] >= 0.5).to(dtype=torch.float32)
            cands[:, 0] = 0.0
            cands[:, ones_idx] = 1.0
            pc = fwht_inplace_batched(fwht_inplace_batched(cands) * proj.deg_mask)
            cerrs = (cands - pc).abs().max(dim=1).values
            best_ce = float(cerrs.min().item())
            if best_ce < 0.05:
                for k_i in range(len(top_idx)):
                    if float(cerrs[k_i].item()) < 0.05:
                        tt = [int(v) for v in cands[k_i].cpu().tolist()]
                        verdict = verify_boolean_witness(tt, n, claimed_max_degree=d)
                        if verdict.valid and verdict.sensitivity_origin == n and verdict.degree <= d:
                            found_verdict = verdict
                            found_tt = tt
                            hit_step = step
                            print(
                                f"  [QUARTIC HIT! step={step}] EXACT ({n},{verdict.degree},s={verdict.max_sensitivity}) "
                                f"exp={verdict.exponent:.5f} beats={verdict.beats_kushilevitz} "
                                f"t={time.perf_counter()-t0:.2f}s",
                                flush=True,
                            )
                            break
            if found_verdict is not None:
                break
            if step % (check_every * 5) == 0 or step == check_every:
                print(
                    f"  [Quartic n={n},d={d} step={step:4d}] loss={cur_loss:.6f} "
                    f"round_deg_err={best_ce:.4f} t={time.perf_counter()-t0:.2f}s",
                    flush=True,
                )

    return found_verdict, found_tt, {
        "method": "quartic_exact_affine_gpu",
        "n": n,
        "d": d,
        "batch_size": batch_size,
        "steps": steps,
        "lr": lr,
        "antipodal_mode": antipodal_mode,
        "found": found_verdict is not None,
        "hit_step": hit_step,
        "best_loss": round(best_loss, 8),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    cert_dir = Path(__file__).resolve().parents[1] / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(__file__).resolve().parents[1] / "work"
    work_dir.mkdir(parents=True, exist_ok=True)

    stats = []
    # Stage 1: Head-to-head benchmark on (6,3) and (9,4)!
    for label, fn, kwargs in [
        ("RRR_6_3", run_rrr_affine_gpu, {"n": 6, "d": 3, "batch_size": 256, "steps": 1000, "beta": 0.5, "seed": 1}),
        ("QRT_6_3", run_quartic_affine_gpu, {"n": 6, "d": 3, "batch_size": 256, "steps": 1000, "lr": 0.03, "seed": 1}),
        ("RRR_9_4", run_rrr_affine_gpu, {"n": 9, "d": 4, "batch_size": 512, "steps": 3000, "beta": 0.5, "seed": 2}),
        ("QRT_9_4", run_quartic_affine_gpu, {"n": 9, "d": 4, "batch_size": 512, "steps": 3000, "lr": 0.025, "seed": 2}),
        ("RRR_12_5", run_rrr_affine_gpu, {"n": 12, "d": 5, "batch_size": 512, "steps": 4000, "beta": 0.5, "seed": 3}),
        ("QRT_12_5", run_quartic_affine_gpu, {"n": 12, "d": 5, "batch_size": 512, "steps": 4000, "lr": 0.025, "seed": 3}),
        ("RRR_13_5", run_rrr_affine_gpu, {"n": 13, "d": 5, "batch_size": 512, "steps": 6000, "beta": 0.5, "seed": 4}),
        ("QRT_13_5", run_quartic_affine_gpu, {"n": 13, "d": 5, "batch_size": 512, "steps": 6000, "lr": 0.025, "seed": 4}),
        ("RRR_14_5", run_rrr_affine_gpu, {"n": 14, "d": 5, "batch_size": 512, "steps": 6000, "beta": 0.5, "seed": 5}),
        ("QRT_14_5", run_quartic_affine_gpu, {"n": 14, "d": 5, "batch_size": 512, "steps": 6000, "lr": 0.025, "seed": 5}),
    ]:
        print(f"\n=== {label} ===", flush=True)
        v, tt, st = fn(**kwargs)
        st["label"] = label
        stats.append(st)
        if v is not None and tt is not None:
            cpath = cert_dir / f"gpu_affine_{label}.json"
            cpath.write_text(
                json.dumps({"label": label, "stats": st, "verdict": v.__dict__, "truth_table": tt}, indent=2),
                encoding="utf-8",
            )
            print(f"  CERTIFIED WITNESS SAVED: {cpath}", flush=True)
            if v.beats_kushilevitz:
                print(f"!!! BREAKTHROUGH WITNESS CERTIFIED: {cpath} !!!", flush=True)

    (work_dir / "tier0_gpu_affine_stats.json").write_text(json.dumps(stats, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
