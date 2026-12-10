# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-10 (Tier-3 Complete)
- **Active Stage**: Tier-3 Verified → Ready for Tier-4
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### Formally Verified in Lean 4 (`lean-m4/`, 3 Kernels: `con-ron` + `nanoda` + `Lean v4.35.0-rc2`, Axioms `[propext, Classical.choice, Quot.sound]`, Zero `sorry`, Zero `native_decide`)
1. `DegreeSensitivity.layer2_ge_85_deg5_dim14`: $S_2(f) \ge 85$ (preserved historical Farkas certificate) — **M4**
2. `DegreeSensitivity.forced_antipode_deg5_dim14`: $f(\mathbf{1}^{14}) = 1$ — **M4**
3. `DegreeSensitivity.antipodal_defect_sum_le_two_deg5_dim14`: $89 + S_{13}(f) \le S_2(f)$ (backed by exact identity $12(e+t) + (a-1)(a-2) + R = 30$) — **M4**
4. `DegreeSensitivity.layer2_ge_89_deg5_dim14`: $S_2(f) \ge 89$ ($|E(G_f)| \le 2$, defect graph $\in \{E_{14}, K_2, 2K_2, P_3\}$) — **M4**
5. `DegreeSensitivity.self_dual_reduction_of_layer13_le_one_deg5_dim14`: $S_{13}(f) \le 1 \implies \exists$ pointwise self-dual normalized $(14, 5)$ Boolean function (attributed to Towell `selfdualization.md`) — **M4**
6. `DegreeSensitivity.layer2_eq_89_forces_self_dual_deg5_dim14`: $S_2(f) = 89 \implies \forall x, f(!x) = !f(x)$ (Even-Spectrum Triangle Inequality + Walsh–Schwartz–Zippel) — **M4**

### Additional Verified Results (`M2`/`M3`)
- Pure-algebra **`240 → 29 → 12`** profile collapse (`EvenSpectrumRigidity.lean` + `tests/test_tier3_spectral_rigidity.py`).
- Elimination of `P21` (`(91, 232, 296, 310)`, $S_{13}=2, a=0$) via Kasami–Tokura $\mathrm{RM}(4,14)$ weight spectrum + 8-edge simple-graph degree obstruction (`M3_PROVED`).
- Exact pinning of `P19` (`(91, 231, 287, 274)`, $S_{13}=2, a=1$) to $E_{\mathrm{even}} = 24, R_2 + R_4 = 4, R_{\mathrm{odd}} \le 2$ (`M3_PROVED`).
- `w = (2, 1^{11}), D = 5` cubic derivative Parseval energy bound $24 \le \sum u_T^2 \le 44$ (`M2`); un-capped cubic $\Delta$ SAT witness (`energy = 34`, fails Layer-4/7 caps & F0 LP lift in 0.25s); layer-capped OPB (`2,101` binary vars) `UNKNOWN` at 120s (`M1`).
- Competitor audit completed for both `[Wei2026]` (`docs/03-competitor-audit-wei26.md`) and `[Towell2026]` (`docs/05-competitor-audit-towell26.md`).
- Private LaTeX working manuscript drafted at `paper/main.tex` + `paper/references.bib`.

### Preserved Negative / Rejected Findings
- Floating-point Terwilliger PSD cutting planes (`eig_tol = -1e-7`) produce spurious infeasibility on tight feasible profiles (`P09`, `P19`, `P21`, etc.), caught by exact integer-quantized eigenvector checks (`certify_s13_eq_2_terwilliger_exact.py`). Rejected (`M0`), excluded from all mathematical claims.

---

## 2. Recovery Points & Key Files
- Lean 4 3-kernel suite: `projects/degree-sensitivity/lean-m4/` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `DegreeSensitivity/ForcedAntipodeTheorem.lean`, `DegreeSensitivity/AntipodalSpectralRigidity.lean`, `DegreeSensitivity/EvenSpectrumRigidity.lean`)
- Private manuscript: `projects/degree-sensitivity/paper/main.tex`, `projects/degree-sensitivity/paper/references.bib`
- Tier-3 report: `projects/degree-sensitivity/outputs/tier3-spectral-rigidity-report.md`
- Competitor audits: `projects/degree-sensitivity/docs/03-competitor-audit-wei26.md`, `projects/degree-sensitivity/docs/05-competitor-audit-towell26.md`
- Tier-3 scripts & tests: `experiments/audit_tier3_fourier_rigidity.py`, `experiments/attack_tier3_29_profiles_psd.py`, `experiments/certify_s13_eq_2_terwilliger_exact.py`, `experiments/solve_w2_1_11_cubic_fourier.py`, `experiments/inspect_w2_1_11_sat_lift.py`, `tests/test_tier3_spectral_rigidity.py`

---

## 3. Tier-4 Next Actions
1. **P0**: Eliminate `P19` (`(91, 231, 287, 274)`, $S_{13}=2, a=1, R_{\mathrm{odd}} \le 2$) and formalize `S_{13}(f) \le 1` in Lean 4 to complete a 100% premise-free formal reduction of $(14, 5)$ existence to the 3 self-dual profiles ($S_2 \in \{89, 90, 91\}$).
2. **P0**: Eliminate the self-dual $S_2 = 89$ (`R = 4`, at most 2 anomalous odd coefficients!) and $S_2 = 90$ (`R = 16`, $K_2$ defect graph) profiles via odd-level mod-2/4 congruences + Booleanity convolution.
3. **P1**: Close `w = (2, 1^{11}), D = 5` via structural degree-sequence branching + RoundingSat/VeriPB (completing 100% $D = 5$ weighted-composition No-Go or finding a breakthrough); probe `D = 8, w = (2^8, 1^6)` (`s = 30`).
4. **P2**: Compile `paper/main.tex` to PDF (once LaTeX toolchain is confirmed or on MLDA/WSL2), refine proofs/exposition, and update with Tier-4 theorems.
