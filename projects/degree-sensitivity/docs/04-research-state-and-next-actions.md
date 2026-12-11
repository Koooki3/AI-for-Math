# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-11 (Tier-8 Complete — **All 26 Exported Lean 4 Theorems 3-Kernel `M4` Verified** [`con-ron` 21,851 decls + `nanoda` + Lean 4.35], **End-to-End `M4` Exclusions of $D = 6, w = (3^1, 1^{13})$ and $D = 12, w = (3^6, 2^7)$**, Track B Collapsed to Master Candidate $D = 8, w = (2^8, 1^5)$, Track A $S_2 = 90$ Single-Pair Linear Integrality Gap Quantified, Paper A & Paper B Revised & Recompiled)
- **Active Stage**: Tier-8 Complete (`TIER8_3KERNEL_ALL_26_PASSED`), Ready for Tier-9 Attack on Master Open Frontiers (`B_5 ∈ {13, 14}` Multi-Pair Coupling & `D = 8, w = (2^8, 1^5)`)
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`) — **26 / 26 `M4` Theorems**
All **26** exported theorems in `lean-m4/Challenge.lean` & `Solution.lean` pass independent 3-kernel verification (`con-ron` [21,851 decls `--verified`] + `nanoda` + `Lean v4.35.0-rc2` via Palomar `lake comparator`), with zero `sorry`, zero `native_decide`, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]` (`work/tier8-lean/mlda_3kernel_tier8.log`, `TIER8_3KERNEL_ALL_26_PASSED`):
- **Tier-1–7 Core Suite (23 theorems)**: `layer2_ge_85_deg5_dim14`, `forced_antipode_deg5_dim14`, `antipodal_defect_sum_le_two_deg5_dim14`, `layer2_ge_89_deg5_dim14`, `self_dual_reduction_of_layer13_le_one_deg5_dim14` (attributed to Towell), `layer2_eq_89_forces_self_dual_deg5_dim14`, `layer13_le_one_deg5_dim14`, `full_self_dual_reduction_deg5_dim14`, `recursive_d8_rational_exponent_cert`, `heterogeneous_recurrence_growth`, `weighted_d8_no_2_9_1_poly`, `covering_12_5_2_ge_9`, `s2_eq_90_exists_isolated_clean_pair`, `s2_eq_91_exists_low_anomaly_pair`, `clean_pair_euler_derivative_identity`, `general_heterogeneous_recursive_separation`, `weighted_d6_no_2_3_1_10_poly`, `local_parseval_energy_identity`, `universal_weighted_euler_derivative_identity`, `constant_weight_affine_subspace_dim_le` (`dim(H) ≤ k`), `weighted_self_dualization_general`, `nae_lifting_forced_endpoints`, `nae_triple_replication_spectral_rigidity`.
- **Tier-8 New `M4` Theorems (+3 theorems)**:
  24. `weighted_evenization_general` (`WeightedEvenizationAndD6NoGo.lean`): General Weighted Evenization for ANY even $D$, ANY odd heavy weights $w_h$, and ANY unit light weights $\implies$ lossless global complement-evenness $\widetilde{F}(\neg u, \neg y) = \widetilde{F}(u, y)$ preserving $\deg_w \le D$.
  25. `weighted_d6_no_3_1_13_poly` (`WeightedEvenizationAndD6NoGo.lean`): Complete end-to-end solver-free `M4` exclusion of $D = 6, w = (3^1, 1^{13})$ ($\alpha^* \approx 1.646320$) via cleared integer Dual #1 (`W1`) $\to$ Weighted Evenization $\to$ cleared integer Dual #2 (`W2`) $\to$ cubic moments ($U_1 = -14, U_3 = 22, R_1 \ge 2$) $\to$ pair degrees ($\sum d = 66, m \ge 45$) $\to$ isolated complement-graph triangle bound ($\tau(\overline{G}) \ge 13$) $\to$ 3rd-order discrete difference ($u_T \le -1 \implies R_3 \ge 26$) $\to$ strict Parseval contradiction ($64 \le E_\Delta < 64$).
  26. `weighted_d12_no_3_6_2_7_poly` (`WeightedD12FarkasNoGo.lean`): Complete end-to-end `M4` upgrade of $D = 12, w = (3^6, 2^7)$ via two cleared pure-integer bi-graded Farkas duals (`dualD12NoF0` [20 weights] + `dualD12NoF1` [19 weights]).

### B. Track B Master Remaining Candidate: `D = 8, w = (2^8, 1^5)` (Dominates `(2^8, 1^6)` and all `k ≥ 5`)
- Track B's live two-block weighted frontier has now collapsed from **5 → 4 → 3 → 2 candidates**, governed by a single master problem: `D = 8, w = (2^8, 1^5)` ($\alpha^* \approx 1.632469 > \alpha_0$).
- **Exact Rational Duals (`work/tier8-d8/tier8_d8_2x8_1x5_analysis.json`, `orth_err = 0`)**:
  - $H_{2,0} \le -6/7 \implies S_2(F_0) \ge 26/28$ (17 integer weights).
  - $H_{1,1} \le -2/3 \implies \sum_{i,j} F(e_i, e_j) \ge 34/40$ (17 integer weights).
- **Light-Evenization Dichotomy**: Branch E (light-evenized $F(x, \mathbf{1}-y)=F(x,y)$: granular LP `11324 / 16384`) vs Branch N ($H_{0,4} = +1$: granular LP `11401.19 / 16384`).
- **Exploratory Negative Results (`M1` / Heuristic)**: 5 symmetric MILP families ($S_8 \times S_5$, $(S_4 \wr S_2) \times S_5$, $D_8 \times S_5$, $C_8 \times S_5$, $D_8 \times D_5$) all infeasible; unrestricted `RoundingSat` PB (7 pigeonhole configs on MLDA) timed out; short-horizon RRR search ($k=1..5$, `work/tier8-d8/tier8_d8_rrr_search.json`) found no witness (`best_err = 0.864` on `(2^8, 1^5)`).

### C. Track A ($B_5 \in \{13, 14\}$ — OPEN) Single-Clean-Pair Linear Relaxation Diagnostic
- Executed the full 14-variable coupled $(h_{00}, h_{10})$ sparse radix-8 butterfly High-Walsh + Convex Parseval-Slack LP on MLDA across representatives of all 7 closed 2-manifolds (`work/tier8-trackA/tier8_s90_45orbits_high_walsh_lp.json`).
- **Key Structural Finding**: All 6 $S^2$-manifold representatives give $R_{\mathrm{LP}} = 0.0$, and $\mathbb{R}P^2_6 \sqcup \mathbb{R}P^2_6$ gives $R_{\mathrm{LP}} = 5.211763 < 16$. Unlike $D=5$ Orbit #41 (`582/1024 = 56.8%` locked), a single clean pair on $S_2=90$ locks at most `100/4096 = 2.4%`, so pure single-pair linear relaxation cannot close $S_2=90$.

### D. Errata Fixed & Manuscripts Recompiled
- Fixed Paper B §5 Theorem 5.2 prose NAE₃ Walsh sign typo (`-1/2 Δ + 1/2 Δ(χ12+χ13+χ23)`), added new §6 (`Weighted Evenization` + `D=6 w=(3,1^13)` `M4` proof), upgraded §7 `D=12 w=(3^6,2^7)` to `M4`, added `D=8 w=(2^8,1^5)` dominance & structural findings, and added Appendix B (full Orbit #41 reproducibility + pure-Python arbitrary-precision `int` overflow audit).
- Fixed Tier-7 report/docs prose transcription error (`dim(H) = 0` → `dim(H) ≤ k`), updated Paper A theorem counts (`26`) and added Remark 5.3 on the $S_2=90$ linear relaxation integrality gap.

---

## 2. Recovery Points & Key Files
- **Compiled Split Manuscripts**:
  - Paper A: `projects/degree-sensitivity/paper-A/main.tex`, `generated_manifolds_appendix.tex`, `main.pdf`
  - Paper B: `projects/degree-sensitivity/paper-B/main.tex`, `generated_landscape_table.tex`, `main.pdf`
- **Lean 4 26-Theorem Suite & MLDA 3-Kernel Log**:
  - `lean-m4/` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean`, `DegreeSensitivity/WeightedD12FarkasNoGo.lean`)
  - `work/tier8-lean/mlda_3kernel_tier8.log` (`TIER8_3KERNEL_ALL_26_PASSED`, `con-ron` 21,851 decls)
- **Tier-8 Audits & Experiments**:
  - `work/tier8-audit/tier8_p0_audit.json`, `work/tier8-audit/tier8_lean_certs.json`
  - `work/tier8-d8/tier8_d8_2x8_1x5_analysis.json`, `tier8_d8_pigeonhole_pb.json`, `tier8_d8_rrr_search.json`
  - `work/tier8-trackA/tier8_s90_45orbits_high_walsh_lp.json`
- **Tier-8 Report & Tests**: `outputs/tier8-d6-m4-and-frontier-report.md`, `tests/test_tier8_d6_d12_and_trackAB.py`, `docs/paper-to-lean-correspondence.md`.

---

## 3. Immediate Next Actions (Tier-9 Research Agenda)
1. **Track B Master Target (`D = 8, w = (2^8, 1^5)`)**: Exploit the identical degree-4 heavy part across all 32 light slices ($F(\cdot, y) - F(\cdot, 0)$ has $\deg_x \le 3$!) + $S_2(F_0) \ge 26$ + Light-Evenization dichotomy + GPU-accelerated RRR / SAT-with-Gaussian-elimination (CryptoMiniSat/Kissat+XOR) or 2nd-order slice-coupling Parseval obstructions to either construct a Kushilevitz breakthrough or close Track B's entire two-block catalog!
2. **Track A (`S_2 = 90` & `S_2 = 91` Multi-Pair Coupling)**: Since single-clean-pair LP has an integrality gap ($R_{\mathrm{LP}} \le 5.21 < 16$), derive exact multi-pair covering bounds (two intersecting clean pairs $\{i, j\}$ and $\{i, k\}$ couple their manifolds $K_{ij}, K_{ik}$ on shared 5-tuples $z_{\{i,j,k,a,b\}}$!) and classify single-anomaly ($R_{ij}=2$) perturbations on $S_2=91$.
3. **Selective `M2 → M4` Promotion (Optional)**: Evaluate Lean 4 internalization of the Orbit #41 High-Walsh Farkas check (`nnz = 336`, `2558 > 2376`) and semantic OPB bridge templates.
