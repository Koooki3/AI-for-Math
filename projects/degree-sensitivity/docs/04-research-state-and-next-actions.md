# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-11 (Tier-7 Complete — **All 23 Exported Lean 4 Theorems 3-Kernel `M4` Verified** [`con-ron` 21,323 decls + `nanoda` + Lean 4.35], **Complete Hybrid `M4`+`M2` Exclusion of $D = 5, w = (2^1, 1^{11})$**, All Paper A & Paper B P0/P1 Review Errata Fixed & Recompiled)
- **Active Stage**: Tier-7 Complete (`TIER7_3KERNEL_ALL_23_PASSED`, `TIER7_D5_COMPLETE_74_VERIPB_PASSED`), Ready for Tier-8 Attack on Track A Full-Anomaly-Coverage $S_2 \in \{90, 91\}$ & Track B 3 Remaining Open Candidates
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`) — **23 / 23 `M4` Theorems**
All **23** exported theorems in `lean-m4/Challenge.lean` & `Solution.lean` pass independent 3-kernel verification (`con-ron` [21,323 decls `--verified`] + `nanoda` + `Lean v4.35.0-rc2` via Palomar `lake comparator`), with zero `sorry`, zero `native_decide`, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]` (`work/tier7-lean/mlda_3kernel_tier7.log`, `TIER7_3KERNEL_ALL_23_PASSED`):
- **Tier-1–6 Core Suite (19 theorems)**: `layer2_ge_85_deg5_dim14`, `forced_antipode_deg5_dim14`, `antipodal_defect_sum_le_two_deg5_dim14`, `layer2_ge_89_deg5_dim14`, `self_dual_reduction_of_layer13_le_one_deg5_dim14` (attributed to Towell), `layer2_eq_89_forces_self_dual_deg5_dim14`, `layer13_le_one_deg5_dim14`, `full_self_dual_reduction_deg5_dim14`, `recursive_d8_rational_exponent_cert`, `heterogeneous_recurrence_growth`, `weighted_d8_no_2_9_1_poly`, `covering_12_5_2_ge_9`, `s2_eq_90_exists_isolated_clean_pair`, `s2_eq_91_exists_low_anomaly_pair`, `clean_pair_euler_derivative_identity`, `general_heterogeneous_recursive_separation`, `weighted_d6_no_2_3_1_10_poly`, `local_parseval_energy_identity`, `universal_weighted_euler_derivative_identity`.
- **Tier-7 New `M4` Theorems (+4 theorems)**:
  20. `constant_weight_affine_subspace_dim_le` (`ConstantWeightAffine.lean`): any affine subspace $H \subseteq \mathbb{F}_2^n$ contained in a constant-weight layer has $\dim(H) = 0$ (replaces the faulty P21 prose coset step in Paper A).
  21. `weighted_self_dualization_general` (`WeightedSelfDualAndNAE.lean`): General Weighted Self-Dualization for ANY odd $D$, ANY finite set of even-weight heavy variables, and ANY unit-weight light variables.
  22. `nae_lifting_forced_endpoints` (`WeightedSelfDualAndNAE.lean`): $\mathrm{NAE}_3$ lifting of $D = 5, w = (2, 1^{11})$ to $(14, 5)$, forcing $F_1(e_j) = 1$, $F_0(\mathbf{1}) = 1$, $F_1(\mathbf{1}) = 0$, and $\exists k : F_0(\mathbf{1} - e_k) = 0$.
  23. `nae_triple_replication_spectral_rigidity` (`WeightedSelfDualAndNAE.lean`): exact Walsh triple-replication $z_{\{0,1\}\cup(T+3)} = z_{\{0,2\}\cup(T+3)} = z_{\{1,2\}\cup(T+3)} = u_T$, $z_{\{0\}} = z_{\{1\}} = z_{\{2\}} = 0$, $U_1 = -10$, $U_3 = 18$, $E_\Delta = 28 + R_\Delta$, $S_2(f) \ge 90$ (unconditionally ruling out $e = 2$), $R_\Delta \le 2$ ($S_2 = 90$), and $R_\Delta \le 6$ ($S_2 = 91$).

### B. Major Tier-7 Breakthrough — Complete Hybrid (`M4`+`M2`) Exclusion of $D = 5, w = (2^1, 1^{11})$
- **Reduction (`M4`)**: `weighted_self_dualization_general` + `nae_lifting_forced_endpoints` + `nae_triple_replication_spectral_rigidity` collapse the 7 pre-self-dual coupled profiles to 2 self-dual profiles (Profile B: $e=1, R_\Delta \le 2$; Profile A: $e=0, R_\Delta \le 6$) sharing identical difference profile $\Delta = F_1 - F_0$ with $U_1 = -10, U_3 = 18$.
- **Exhaustive `VeriPB 3.0.2` Classification (`M2`, `74/74` UNSAT proofs verified on MLDA)**:
  - `work/tier7-pb-d5/mlda_d5_complete_veripb.log` (`TIER7_D5_VERIPB_PASSED=74/74`, `TIER7_D5_COMPLETE_74_VERIPB_PASSED`): `1` ($R_\Delta=0$) + `6` ($R_\Delta=2$, killing Profile B in full) + `7` ($R_\Delta=4$) + `16` ($R_\Delta=6$ 15 anomaly patterns, with `three_neg1` split losslessly into 2 $S_{10}$-symmetry halves) + `43` (non-surviving orbits of `{t1, t2}` in `R1=2_R3=4_two_neg1`) + `1` (uniqueness of $\Delta^*$ in the sole surviving Orbit #41 `t1=(0,1,3), t2=(0,2,3)`).
- **Exact Integer High-Walsh Farkas Refutation (`M2`)**:
  - `work/tier7-delta/orbit41_unique_delta_farkas_cert.json`: pure integer dual vector $c_{\mathrm{hi}} \in \mathbb{Z}^{386}$ (`382` nonzero) on odd Walsh degrees `7, 9, 11`, giving $Y = W_{\mathrm{hi}} c_{\mathrm{hi}}$ strictly orthogonal to all 638 odd degree-$\le 5$ Walsh characters (`W5^T Y == 0` verified via exact int64 FWHT), with `lhs_fixed = 4068 > 2540 = rhs_free_abs_sum` on the $y_0 = 0$ half-cube (margin **`+1528`**; full cube `8136 > 5080`).

### C. Paper A & Paper B Errata Audit & PDF Recompilation
- **All P0/P1 Tier-6 Review Errata Resolved**:
  - Paper A (`paper-A/main.pdf`, 185 KB): added Lemma 3.2 (`constant_weight_affine_subspace_dim_le`) + sound P21 proof, simplified $S_2=89$ via $16|a| \le E_{\mathrm{even}}$, corrected inverted `Clean-Coordinate Subcase` vs `Full-Anomaly-Coverage Regime` terminology throughout, added auto-generated Appendix A (`paper-A/generated_manifolds_appendix.tex`), clarified classical vs formalized Kasami–Tokura scope.
  - Paper B (`paper-B/main.pdf`, 167 KB): fixed normalized bi-graded Krawtchouk identity, replaced manual Table 2 with auto-generated `paper-B/generated_landscape_table.tex` (exact exponents + $k \ge 2$ / $k \ge 4$ thresholds), fixed $m \ge 2$ and $s_0(g_i)$ hypotheses, clearly separated `M4` Theorem 2.1 vs prose Corollary 2.2, and added complete new Section 5 documenting $\mathrm{NAE}_3$ lifting + $D=5, w=(2,1^{11})$ exclusion.

### D. Remaining Open Frontiers (Strictly Honest Epistemic State)
- **Track A ($B_5 \in \{13, 14\}$ — OPEN)**: Full-Anomaly-Coverage Regime ($\forall i \in [14] : R_i \ge 2$) on $S_2 = 90$ ($K_2, R = 16$, 45 Clean-Pair manifold-defect orbits) and $S_2 = 91$ ($E_{14}, R = 28$, low-anomaly pairs $R_{ij} \le 2$). Plus `746` Track A + `74` Track B `VeriPB` proofs currently sit at `M2` (semantic OPB-to-Lean bridge open).
- **Track B (Heterogeneous Composition — Reduced from 4 → 3 Live Open Candidates)**:
  1. `D = 6, w = (3^1, 1^{13})` ($\alpha^* \approx 1.646320$, granular LP `880.57 / 1024`) — natural target for Kushilevitz-$(6,3)$ lifting to $(19, 6)$!
  2. `D = 8, w = (2^8, 1^5)` ($\alpha^* \approx 1.632469$, granular LP `10956 / 16384`) — natural target for $\mathrm{NAE}_3$-lifting of weight-2 variables!
  3. `D = 8, w = (2^8, 1^6)` ($\alpha^* \approx 1.654174$, granular LP `13386 / 16384`).

---

## 2. Recovery Points & Key Files
- **Compiled Split Manuscripts**:
  - Paper A: `projects/degree-sensitivity/paper-A/main.tex`, `generated_manifolds_appendix.tex`, `main.pdf` (185 KB)
  - Paper B: `projects/degree-sensitivity/paper-B/main.tex`, `generated_landscape_table.tex`, `main.pdf` (167 KB)
- **Lean 4 23-Theorem Suite & MLDA 3-Kernel Log**:
  - `lean-m4/` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `DegreeSensitivity/ConstantWeightAffine.lean`, `DegreeSensitivity/WeightedSelfDualAndNAE.lean`)
  - `work/tier7-lean/mlda_3kernel_tier7.log` (`TIER7_3KERNEL_ALL_23_PASSED`, `con-ron` 21,323 decls)
- **D=5 w=(2,1^11) Exact Certificates**:
  - `work/tier7-pb-d5/mlda_d5_complete_veripb.log` (`74/74` `VeriPB 3.0.2` verified UNSAT)
  - `work/tier7-delta/orbit41_unique_delta_farkas_cert.json` (exact integer High-Walsh Farkas `4068 > 2540`)
- **Tier-7 Report & Tests**: `outputs/tier7-nae-unified-and-d5-exclusion-report.md`, `tests/test_tier7_nae_and_papers.py`, `docs/paper-to-lean-correspondence.md`.

---

## 3. Immediate Next Actions (Tier-8 Research Agenda)
1. **Track A ($S_2 = 90$ Full-Anomaly-Coverage Regime)**: Exploit the 45 Clean-Pair `(Manifold K, Defect Edge)` orbits + 4-component Walsh Booleanity + `local_parseval_energy_identity` ($E_i = 54 + 8\delta_i + 6p_i + R_i$) + `R_i ≥ 2` for all $i \in [14]$ to build a clean PB/High-Walsh attack on $S_2 = 90$.
2. **Track B (`D = 6, w = (3^1, 1^{13})` Lifting & Slice Analysis)**: Apply Kushilevitz-$(6,3)$ lifting (or direct cubic slice $\Delta = F_1 - F_0$ with $\deg(\Delta) \le 3$ on $n = 13$ variables and Weighted Fourier Granularity $4 \mid z_T$ for $h \in T$) to attack the next lowest-degree live Track B candidate!
3. **Formalization Upgrade (`M2` → `M4` Selective Promotion)**: Formalize the exact integer High-Walsh Farkas check for `orbit41_unique_delta_farkas_cert.json` (and/or the `D = 12, w = (3^6, 2^7)` exact-$\mathbb{Q}$ Farkas check) directly inside Lean 4.
