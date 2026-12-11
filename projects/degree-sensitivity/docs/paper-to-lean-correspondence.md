# Paper-to-Lean Correspondence & Mathematical Errata Audit (Tier-9)

**Last Updated:** 2026-12-11 (Tier-9 — **All 32 Exported Theorems 3-Kernel `M4` Verified** [`con-ron` 24,316 decls + `nanoda` + Lean `v4.35.0-rc2`] + End-to-End `M4` `D = 8, w = (2^8, 1^5)` Three-Profile Reduction [$S_2(F_0) = 28$], General Support-Extension Fourier Granularity, & Track A Multi-Pair Clean Rigidity Suite)
**Lean 4 Trusted Surface:** [`lean-m4/Challenge.lean`](../lean-m4/Challenge.lean) (**32** exported theorems)
**Independent Kernels:** Lean `v4.35.0-rc2`, `nanoda` (`nanoda_bin`), `con-ron` (`24,316` declarations accepted `--verified`, via Palomar `lake comparator`); standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`.
- **Full Tier-9 3-Kernel `M4` Verification Log:** `work/tier9-lean/mlda_3kernel_tier9.log` (`TIER9_3KERNEL_ALL_32_PASSED`, `Your solution is okay!`, generated via `work/tier9-lean/run_mlda_lean9.sh`).
- **Historical Baselines:** Tier-8 (`work/tier8-lean/mlda_3kernel_tier8.log`, 26 theorems, `21,851` `con-ron` decls); Tier-7 (`work/tier7-lean/mlda_3kernel_tier7.log`, 23 theorems, `21,323` `con-ron` decls); Tier-6 (`work/tier6-lean/mlda_3kernel_tier6.log`, 19 theorems, `20,921` `con-ron` decls); Tier-5 (`work/tier5-lean/mlda_3kernel_tier5.log`, 15 theorems, `17,585` `con-ron` decls).

---

## 1. Mathematical Errata Resolution Log (Tier-6 through Tier-9)

Every P0 and P1 mathematical issue identified in adversarial audits of `paper-A/main.tex` and `paper-B/main.tex` has been audited and fixed, with auto-generated tables replacing manual transcription:

| # | Manuscript & Issue | Lean 4 / Exact Ground Truth Audit | Resolution |
| :-: | :--- | :--- | :--- |
| **A1–A4 (Tier-7)** | Paper A P21 coset lemma (`dim(H) ≤ k`), $S_2=89$ shortcut, Clean-Coordinate vs Full-Anomaly-Coverage terminology, 7-manifold triangle appendix. | `ConstantWeightAffine.lean` (`M4`), `P19P21CosetRigidity.lean`, `generated_manifolds_appendix.tex`. | All resolved & locked by `tests/test_tier7_nae_and_papers.py` and `tests/test_tier8_d6_d12_and_trackAB.py`. |
| **A5 (P0, Tier-9)** | Paper A Remark 5.3 overclaimed a universal single-clean-pair linear integrality gap from 7 tested representative orbits. | Only 7 representative cases (1 per manifold type) were tested (`M1` LP). | Rewrote Remark 5.3 strictly as exploratory `M1` evidence on 7 selected representative cases, explicitly disclaiming any formal integrality-gap proof across all 45 orbits. Expanded Forced Antipode §2 proof outline. |
| **B1–B4 (Tier-7/8)** | Paper B bi-graded Krawtchouk normalization, auto-generated landscape table, Theorem 2.1 $m \ge 2$ & Remark 2.3, Theorem 5.2 NAE₃ Walsh sign fix + Orbit #41 reproducibility appendix. | `WeightedGranularNoGo.lean`, `WeightedSelfDualAndNAE.lean`, `generate_paper_tables.py`. | All resolved & locked by Tier-7/8 tests. |
| **B5 (P0, Tier-9)** | Paper B §7 Theorem 7.1 ($D=12, w=(3^6,2^7)$) lacked explicit integer dual weight tables in the manuscript, and several prose phrases risked implying the finite two-block catalog exhausts all weighted compositions. | Exact 20 + 19 cleared weights verified in `WeightedD12FarkasNoGo.lean` and `work/tier8-audit/tier8_lean_certs.json`. | Added Appendix C (`Table tab:d12-weights`) listing all 20 + 19 nonzero integer weights verbatim, qualified every catalog reference as "within our registered finite two-block catalog", and added explicit disclaimer that finite exclusions do not prove $\log_3 6$ optimal. |

---

## 2. Complete Paper-to-Lean Theorem Correspondence (**32** Exported `M4` Theorems)

### Paper A — *Spectral and Topological Rigidity of Degree-Five Boolean Functions* (**18** Exported `M4` Theorems)

| Paper A Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Prop. 2.1 | Layer-2 lower bound $S_2(f) \ge 85$ (historic LP baseline) | `layer2_ge_85_deg5_dim14` | `DegreeSensitivity/Layer2Ge85.lean` | `M4` |
| Thm. 2.2 | Forced Antipode Theorem: $f(\mathbf{1}^{14}) = 1$ | `forced_antipode_deg5_dim14` | `DegreeSensitivity/ForcedAntipode.lean` | `M4` |
| Thm. 2.3 | Antipodal Spectral Rigidity: $89 + S_{13}(f) \le S_2(f)$ ($e + t \le 2$) | `antipodal_defect_sum_le_two_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Cor. 2.4 | Sharp Layer-2 Bound: $S_2(f) \ge 89$ ($|E(G_f)| \le 2$) | `layer2_ge_89_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.5 | Conditional self-dualization from $S_{13}(f) \le 1$ (Towell) | `self_dual_reduction_of_layer13_le_one_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.6 | Automatic pointwise self-duality when $S_2(f) = 89$ | `layer2_eq_89_forces_self_dual_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Thm. 3.1 (helper) | Kasami–Tokura low-weight RM support codimension ($\operatorname{codim} = r - 2$) | `kasami_tokura_rm_codim` (internal to `P19Elimination`) | `DegreeSensitivity/KasamiTokuraRM.lean` (`KTPred`) | `M4` |
| Lem. 3.2 | Constant-Weight Affine Subspace Lemma: $H \subseteq \{x : |x| = k\} \implies \dim(H) \le k$ | `constant_weight_affine_subspace_dim_le` | `DegreeSensitivity/ConstantWeightAffine.lean` | `M4` |
| Thm. 3.3 | Unconditional Layer-13 Bound: $S_{13}(f) \le 1$ (P19 & P21 excluded) | `layer13_le_one_deg5_dim14` | `DegreeSensitivity/P19Elimination.lean` | `M4` |
| **Thm. 3.4 (Main)** | **Unconditional Full Self-Dualization Reduction for $(14, 5)$** | `full_self_dual_reduction_deg5_dim14` | `DegreeSensitivity/P19Elimination.lean` | `M4` |
| Lem. 4.1 | Self-contained covering bound $C(12, 5, 2) \ge 9$ | `covering_12_5_2_ge_9` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.2 | Isolated Clean Pair existence on $S_2 = 90$ | `s2_eq_90_exists_isolated_clean_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.3 | Low-Anomaly Pair existence ($R_{ij} \le 2$, $\ge 42$ pairs if all $\ge 2$) on $S_2 = 91$ | `s2_eq_91_exists_low_anomaly_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.4 | Clean Pair 2-Manifold ($\chi(K) = 2$) & Euler Derivative Identity | `clean_pair_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.5 | Corrected Universal Weighted Euler Derivative Identity (with $\varepsilon_{ik} + \varepsilon_{jk}$) | `universal_weighted_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.6 | Local Parseval Energy Identity ($E_i = 54 + 8\delta_i + 6p_i + R_i$) | `local_parseval_energy_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| **Thm. 5.3 (Tier-9)** | **$S_2 = 90$ Intersecting Clean-Pair Dichotomy** (Branch A: $\exists i,j,k \in I$ with $R_{ij}=R_{ik}=0$; OR Branch B: $|\mathcal{A}|=8, r_T=2, \sum|T\cap I|\ge 36, 2n_1+n_3\le 2$, plus conditional full-coverage $n_1=0, n_3\le 1, n_5\ge 7$) | `s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| **Thm. 5.4 (Tier-9)** | **Intersecting Clean-Pair Link Compatibility**: $\operatorname{link}_{K_{ij}}(k) = \operatorname{link}_{K_{ik}}(j)$, $|E| \in \{0, 4, 5\}$, every vertex degree $\in \{0, 2\}$ | `intersecting_clean_pair_link_compatibility` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| **Thm. 5.5 (Tier-9)** | **$S_2 = 91$ Low-Anomaly Pair Count Bounds**: $2N_0 + N_2 \ge 42$, $N_0 + N_2 \ge 21$, $\exists \deg_{\le 2} \ge 3$, and $N_0=0 \implies \exists \deg_{=2} \ge 6$ | `s2_eq_91_low_anomaly_pair_count` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| Prop. 5.1 & App. A | Closed 2-Manifold link classification ($2n_4 + n_5 = 12$, 7 isomorphism types, auto-generated triangle lists) | Partial (`clean_pair_euler_derivative_identity` + $2n_4+n_5=12$ lemma; full enumeration verified in Python) | `DegreeSensitivity/CleanPairRigidity.lean` + `paper-A/generated_manifolds_appendix.tex` | `M3` / `M4` (partial) |
| Comp. 5.2 | Computer-assisted exclusions: $S_2=89$ (`676`), Clean-Coordinate Subcase $S_2=90$ (`56`) and $S_2=91$ (`14`) | `VeriPB 3.0.2` verified `.opb`/`.pbp` proofs (semantic OPB-to-Lean bridge open) | `work/tier4-pb/`, `work/tier5-pb/` | `M2_CERTIFIED` |

### Paper B — *Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition* (**14** Exported `M4` Theorems + 1 Hybrid `M4`+`M2` Exclusion)

*Totals: 18 exported Lean 4 symbols in Paper A + 14 exported Lean 4 symbols in Paper B = **32 exported `M4` theorems** (`con-ron`: 24,316 declarations accepted `--verified`).*

| Paper B Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Thm. 2.1 | General Arbitrary-Ratio Budget-Tree Recursive Separation ($\sum r_i^\alpha = 1 \implies S(B) \ge (B/C)^\alpha$, $m \ge 2$) | `general_heterogeneous_recursive_separation` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Cor. 2.2 | Boolean budget-tree specialization ($s_0(G_B) \ge (B/C)^\alpha$) | Proved in prose (Remark 2.3 notes Boolean tree formalization as future work) | `paper-B/main.tex` | `M3` (prose) |
| Prop. 2.2 | Exact rational certificate for $\rho^3 - 9\rho - 2 = 0$ | `recursive_d8_rational_exponent_cert` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Prop. 2.3 | Inductive growth $9 s_{k+1} + 2 s_k \le s_{k+3} \implies s_k \ge c (621/200)^k$ | `heterogeneous_recurrence_growth` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Thm. 3.1 | Unconditional Weighted No-Go for $D = 8, w = (2^9, 1^k)$ & $D = 12, w = (3^9, 1^k)$ | `weighted_d8_no_2_9_1_poly` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| **Thm. 4.1 (Tier-9)** | **General Support-Extension Fourier Granularity**: $2^{n+1-m(T)} \mid \sum_x h(x)\chi_T(x)$ for arbitrary weights $w$ and $m(T) = \max\{|U| : U \supseteq T,\; w(U) \le D\}$ | `support_extension_fourier_granularity` | `DegreeSensitivity/SupportExtensionAndD8Reduction.lean` | `M4` |
| Thm. 4.3 | Unconditional Weighted Granular No-Go for $D = 6, w = (2^3, 1^{10})$ (`1024 ≥ 1102`) | `weighted_d6_no_2_3_1_10_poly` | `DegreeSensitivity/WeightedGranularNoGo.lean` | `M4` |
| Thm. 5.1 | General Weighted Self-Dualization (odd $D$, even heavy weights $w_h$, unit light weights) | `weighted_self_dualization_general` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| §5 | $\mathrm{NAE}_3$-Lifting Forced Endpoints ($F_1(e_j)=1, F_0(\mathbf{1})=1, F_1(\mathbf{1})=0, \exists k : F_0(\mathbf{1}-e_k)=0$) | `nae_lifting_forced_endpoints` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| Thm. 5.2 | $\mathrm{NAE}_3$ Triple-Replication Spectral Rigidity ($z_0=z_1=z_2=0$, $z_{\{a,b\}\cup(T+3)}=u_T$, $U_1=-10, U_3=18$, $e\le 1$, $R_\Delta \le 2$ / $\le 6$) | `nae_triple_replication_spectral_rigidity` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| Thm. 5.3 | Complete Hybrid Exclusion of $D = 5, w = (2^1, 1^{11})$ ($\alpha^* \approx 1.645410$) | `M4` reduction (above 3 theorems) + 74/74 `VeriPB 3.0.2` UNSAT proofs + exact integer High-Walsh Farkas (`4068 > 2540`, margin `+1528`, Appendix B) | `work/tier7-pb-d5/`, `work/tier7-delta/` | `M4`+`M2` (Hybrid) |
| Thm. 6.1 | General Weighted Evenization (even $D$, odd heavy weights $w_h$, unit light weights $\implies$ lossless $\widetilde{F}(\neg u, \neg y) = \widetilde{F}(u, y)$) | `weighted_evenization_general` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| Thm. 6.2 | Unconditional End-to-End Exclusion of $D = 6, w = (3^1, 1^{13})$ ($\alpha^* \approx 1.646320$, via Duals #1–#2 + Evenization + $\tau(\overline{G}) \ge 13 \implies 64 \le E_\Delta < 64$) | `weighted_d6_no_3_1_13_poly` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| Thm. 7.1 & App. C | Unconditional Bi-Graded Farkas Exclusion of $D = 12, w = (3^6, 2^7)$ (20+19 cleared integer duals tabulated verbatim in Appendix C) | `weighted_d12_no_3_6_2_7_poly` | `DegreeSensitivity/WeightedD12FarkasNoGo.lean` | `M4` |
| **Thm. 7.2(i) (Tier-9)** | **Forced Bi-Graded Layer Bounds for $D = 8, w = (2^8, 1^5)$**: $S_2(F_0) \ge 26$ and $\sum_{i,j} F(e_i, e_j) \ge 34$ | `d8_2x8_1x5_forced_layer_bounds` | `DegreeSensitivity/SupportExtensionAndD8Reduction.lean` | `M4` |
| **Thm. 7.2(ii) (Tier-9)** | **End-to-End Three-Profile Reduction for $D = 8, w = (2^8, 1^5)$**: $S_2(F_0) = 28$ (empty heavy-slice defect graph), base slice in $\{P_1, P_2, P_3\}$, and $P_3$ forces a light-evenization coordinate (33 compact pure-integer Farkas certificates, `max |v| = 507`) | `d8_2x8_1x5_three_profile_reduction` | `DegreeSensitivity/SupportExtensionAndD8Reduction.lean` | `M4` |
| §7.1 (`M2` / Open) | Exact 8-Cube Audit of $P_1, P_2, P_3$: $P_1$ (`R=2`) UNSAT certified by `VeriPB 3.0.2` (`M2`), leaving 3 branches across $\{P_2, P_3\}$; $P_3$ explicit verified 8-var degree-4 witness $F_0^*$ & antipodal cubic-diff slice $F_1$; $P_2$ & full 5-light-var $P_3$ extension OPEN | `p1_exact_r2.opb` / `p1_exact_r2.vpb.log` (`s VERIFIED UNSATISFIABLE`) + `tier9_d8_slice_profile_and_p123_audit.json` | `work/tier9-d8/` | `M2` / OPEN |
| Tab. 7.2 | Auto-generated finite two-block weighted catalog (**2** open catalog candidates remaining: master `(2^8, 1^5)` and dominated `(2^8, 1^6)`) | Auto-generated from `experiments/generate_paper_tables.py` (`M1` LP strictly separated from `M2`/`M4`) | `paper-B/generated_landscape_table.tex` | `M1` / `M2` / `M4` |
