# Paper-to-Lean Correspondence & Mathematical Errata Audit (Tier-10)

**Last Updated:** 2026-12-11 (Tier-10 — **All 36 Exported Theorems 3-Kernel `M4` Verified** [`con-ron` 24,603 decls + `nanoda` + Lean `v4.35.0-rc2`] + **Solver-Free End-to-End `M4` Closure of `D = 8, w = (2^8, 1^k)` ($\forall k \ge 5$)** via 7-Subcube Mod-3 Obstructions & Track A Relative-Embedding / Full-Odd-Spectrum / $R_{ij} = 2$ No-$(+2)$ Obstruction)
**Lean 4 Trusted Surface:** [`lean-m4/Challenge.lean`](../lean-m4/Challenge.lean) (**36** exported theorems)
**Independent Kernels:** Lean `v4.35.0-rc2`, `nanoda` (`nanoda_bin`), `con-ron` (`24,603` declarations accepted `--verified`, via Palomar `lake comparator`); standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`.
- **Full Tier-10 3-Kernel `M4` Verification Log:** `work/tier10-lean/mlda_3kernel_tier10.log` (`TIER10_3KERNEL_ALL_36_PASSED`, `Your solution is okay!`, generated via `work/tier10-lean/run_mlda_lean10.sh`).
- **Historical Baselines:** Tier-9 (`work/tier9-lean/mlda_3kernel_tier9.log`, 32 theorems, `24,316` `con-ron` decls); Tier-8 (`26` theorems, `21,851` decls); Tier-7 (`23` theorems, `21,323` decls); Tier-6 (`19` theorems, `20,921` decls); Tier-5 (`15` theorems, `17,585` decls).

---

## 1. Mathematical Errata Resolution Log (Tier-6 through Tier-10)

Every P0 and P1 mathematical issue identified in adversarial audits of `paper-A/main.tex` and `paper-B/main.tex` has been audited and resolved, with auto-generated tables replacing manual transcription:

| # | Manuscript & Issue | Lean 4 / Exact Ground Truth Audit | Resolution |
| :-: | :--- | :--- | :--- |
| **A1–A5 (Tier-7/9)** | Paper A P21 coset lemma, $S_2=89$ shortcut, terminology, 7-manifold appendix, Remark 5.3 exploratory `M1` scope & Forced Antipode proof outline. | Verified across `ConstantWeightAffine.lean`, `P19P21CosetRigidity.lean`, `generated_manifolds_appendix.tex`. | Resolved & locked by Tier-7/8/9 tests. |
| **A6 (P1, Tier-10)** | Paper A Introduction still listed `13` core / `26` exported theorems; Branch B remark claimed Fourier parity was strictly necessary and risked conflating the 8 anomalies with a zero-boundary cycle; 51 abstract manifold-type pairs were not explicitly separated from full relative embeddings. | `comparator.json` (`36` theorems); `work/tier10-trackA/tier10_trackA_audit.json` (`51` abstract / vertex-orbit pairs vs relative embeddings; `17` full-odd-spectrum families; isolated $R_{ij} = 2$ no-$(+2)$ obstruction). | Updated Intro (`16` core / `36` exported), softened & expanded Branch B remark (explicitly separating full odd spectrum `C_5^odd` from even `+2` anomalies + adding $R_{ij}=2$ no-$(+2)$ obstruction), distinguished 51 abstract pairs from full relative embeddings. |
| **B1–B5 (Tier-7/8/9)** | Paper B bi-graded Krawtchouk normalization, landscape table, Theorem 2.1 $m \ge 2$ & Remark 2.3, NAE₃ sign fix & Orbit #41 appendix, Appendix C `D=12` integer weights & finite-catalog disclaimer. | Verified across `WeightedGranularNoGo.lean`, `WeightedSelfDualAndNAE.lean`, `WeightedD12FarkasNoGo.lean`, `generate_paper_tables.py`. | Resolved & locked by Tier-7/8/9 tests. |
| **B6 (P1, Tier-10)** | Paper B §4 Support-Extension LP ratio comparison had a typo (`69.71% / 69.12% / 69.59%` instead of `66.87% / 69.12% / 69.59%`); §6.1 needed the `P2/P3 ⇒ U` reduction, `P3` `(P3, U, V)` full slice lock (revising the $M_3=21$ antipodal slice remark), and end-to-end `M4` closure of `D=8, w=(2^8, 1^k)` ($k \ge 5$). | Apples-to-apples LP audit (`66.87% → 69.71%`, `69.12% → 71.45%`, `69.59% → 72.19%`); `D8UnifiedClosure.lean` (`M4`, 3-kernel verified). | Fixed LP comparison verbatim, replaced §6.1 with Theorems `thm:d8-p2p3-u`, `thm:d8-mod3`, and Corollary `thm:d8-closure` (`M4`), regenerated `generated_landscape_table.tex`, preserved explicit disclaimer that finite-catalog closure does not prove $\log_3 6$ optimal. |

---

## 2. Complete Paper-to-Lean Theorem Correspondence (**36** Exported `M4` Theorems)

### Paper A — *Spectral and Topological Rigidity of Degree-Five Boolean Functions* (**18** Exported `M4` Theorems)

| Paper A Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Prop. 2.1 | Layer-2 lower bound $S_2(f) \ge 85$ (historic LP baseline) | `layer2_ge_85_deg5_dim14` | `DegreeSensitivity/ForcedAntipodeTheorem.lean` | `M4` |
| Thm. 2.2 | Forced Antipode Theorem: $f(\mathbf{1}^{14}) = 1$ | `forced_antipode_deg5_dim14` | `DegreeSensitivity/ForcedAntipodeTheorem.lean` | `M4` |
| Thm. 2.3 | Antipodal Spectral Rigidity: $89 + S_{13}(f) \le S_2(f)$ ($e + t \le 2$) | `antipodal_defect_sum_le_two_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Cor. 2.4 | Sharp Layer-2 Bound: $S_2(f) \ge 89$ ($|E(G_f)| \le 2$) | `layer2_ge_89_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.5 | Conditional self-dualization from $S_{13}(f) \le 1$ (Towell) | `self_dual_reduction_of_layer13_le_one_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.6 | Automatic pointwise self-duality when $S_2(f) = 89$ | `layer2_eq_89_forces_self_dual_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Thm. 3.1 (helper) | Kasami–Tokura low-weight RM support codimension ($\operatorname{codim} = r - 2$) | `kasami_tokura_rm_codim` (internal) | `DegreeSensitivity/KasamiTokuraRM.lean` | `M4` |
| Lem. 3.2 | Constant-Weight Affine Subspace Lemma: $\dim(H) \le k$ | `constant_weight_affine_subspace_dim_le` | `DegreeSensitivity/ConstantWeightAffine.lean` | `M4` |
| Thm. 3.3 | Unconditional Layer-13 Bound: $S_{13}(f) \le 1$ (P19 & P21 excluded) | `layer13_le_one_deg5_dim14` | `DegreeSensitivity/P19P21CosetRigidity.lean` | `M4` |
| **Thm. 3.4 (Main)** | **Unconditional Full Self-Dualization Reduction for $(14, 5)$** | `full_self_dual_reduction_deg5_dim14` | `DegreeSensitivity/P19P21CosetRigidity.lean` | `M4` |
| Lem. 4.1 | Self-contained covering bound $C(12, 5, 2) \ge 9$ | `covering_12_5_2_ge_9` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.2 | Isolated Clean Pair existence on $S_2 = 90$ | `s2_eq_90_exists_isolated_clean_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.3 | Low-Anomaly Pair existence ($R_{ij} \le 2$, $\ge 42$ pairs if all $\ge 2$) on $S_2 = 91$ | `s2_eq_91_exists_low_anomaly_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.4 | Clean Pair 2-Manifold ($\chi(K) = 2$) & Euler Derivative Identity | `clean_pair_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.5 | Corrected Universal Weighted Euler Derivative Identity | `universal_weighted_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.6 | Local Parseval Energy Identity ($E_i = 54 + 8\delta_i + 6p_i + R_i$) | `local_parseval_energy_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 5.3 | $S_2 = 90$ Intersecting Clean-Pair Dichotomy (Branch A / Branch B) | `s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| Thm. 5.4 | Intersecting Clean-Pair Link Compatibility ($\operatorname{link}_{K_{ij}}(k) = \operatorname{link}_{K_{ik}}(j)$) | `intersecting_clean_pair_link_compatibility` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| Thm. 5.5 | $S_2 = 91$ Low-Anomaly Pair Count Bounds ($2N_0 + N_2 \ge 42$) | `s2_eq_91_low_anomaly_pair_count` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| Prop. 5.1 & Rem. 5.4 | 7 closed 2-manifolds, 51 abstract/orbit pairs vs relative embeddings, isolated $R_{ij} = 2$ no-$(+2)$ obstruction | Verified in Python (`work/tier10-trackA/tier10_trackA_audit.json`) | `experiments/analyze_tier10_trackA_multipair_and_branchB.py` | `M3` / `M2` |
| Comp. 5.2 | Computer-assisted exclusions: $S_2=89$ (`676`), Clean-Coordinate Subcase $S_2=90$ (`56`) & $S_2=91$ (`14`) | `VeriPB 3.0.2` verified `.opb`/`.pbp` proofs (OPB semantic bridge open) | `work/tier4-pb/`, `work/tier5-pb/` | `M2_CERTIFIED` |

### Paper B — *Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition* (**18** Exported `M4` Theorems + 1 Hybrid `M4`+`M2` Exclusion)

*Totals: 18 exported Lean 4 symbols in Paper A + 18 exported Lean 4 symbols in Paper B = **36 exported `M4` theorems** (`con-ron`: 24,603 declarations accepted `--verified`).*

| Paper B Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Thm. 2.1 | General Arbitrary-Ratio Budget-Tree Recursive Separation ($m \ge 2$) | `general_heterogeneous_recursive_separation` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Cor. 2.2 | Boolean budget-tree specialization ($s_0(G_B) \ge (B/C)^\alpha$) | Proved in prose (Remark 2.3) | `paper-B/main.tex` | `M3` (prose) |
| §2 | Exact rational certificate for $\rho^3 - 9\rho - 2 = 0$ & recurrence growth | `recursive_d8_rational_exponent_cert`, `heterogeneous_recurrence_growth` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Thm. 3.1 | Unconditional Weighted No-Go for $D = 8, w = (2^9, 1^k)$ & $D = 12, w = (3^9, 1^k)$ | `weighted_d8_no_2_9_1_poly` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Thm. 4.1 | General Support-Extension Fourier Granularity ($2^{n+1-m(T)} \mid \sum h\chi_T$) | `support_extension_fourier_granularity` | `DegreeSensitivity/SupportExtensionAndD8Reduction.lean` | `M4` |
| Thm. 4.3 | Unconditional Weighted Granular No-Go for $D = 6, w = (2^3, 1^{10})$ (`1024 ≥ 1102`) | `weighted_d6_no_2_3_1_10_poly` | `DegreeSensitivity/WeightedGranularNoGo.lean` | `M4` |
| Thm. 5.1 | General Weighted Self-Dualization (odd $D$, even heavy weights) | `weighted_self_dualization_general` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| §5 | $\mathrm{NAE}_3$-Lifting Forced Endpoints & Triple-Replication Spectral Rigidity | `nae_lifting_forced_endpoints`, `nae_triple_replication_spectral_rigidity` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| Thm. 5.3 | Complete Hybrid Exclusion of $D = 5, w = (2^1, 1^{11})$ ($\alpha^* \approx 1.645410$) | `M4` reduction + 74/74 `VeriPB 3.0.2` proofs + High-Walsh Farkas (`4068 > 2540`) | `work/tier7-pb-d5/`, `work/tier7-delta/` | `M4`+`M2` (Hybrid) |
| Thm. 6.1 | General Weighted Evenization (even $D$, odd heavy weights) | `weighted_evenization_general` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| Thm. 6.2 | Unconditional End-to-End Exclusion of $D = 6, w = (3^1, 1^{13})$ ($\alpha^* \approx 1.646320$) | `weighted_d6_no_3_1_13_poly` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| Thm. 7.1 & App. C | Unconditional Bi-Graded Farkas Exclusion of $D = 12, w = (3^6, 2^7)$ | `weighted_d12_no_3_6_2_7_poly` | `DegreeSensitivity/WeightedD12FarkasNoGo.lean` | `M4` |
| Thm. 7.2 | Forced Bi-Graded Bounds & Three-Profile Reduction ($S_2(F_0)=28, \{P_1,P_2,P_3\}$) | `d8_2x8_1x5_forced_layer_bounds`, `d8_2x8_1x5_three_profile_reduction` | `DegreeSensitivity/SupportExtensionAndD8Reduction.lean` | `M4` |
| **Thm. 7.3 (Tier-10)** | **Unified $P_2 / P_3 \Rightarrow U$ Slice Forcing** (quadratic $M_3$ identity + `ValidSlice8` at $M_4 = -14$) | `d8_2x8_1x5_p2_p3_forces_u_slice` | `DegreeSensitivity/D8UnifiedClosure.lean` | `M4` |
| **Thm. 7.4 (Tier-10)** | **7-Subcube Mod-3 Nonexistence of $U$ ($S_1=8, S_4=1$) and $P_1$ ($S_0=0, S_1=8, S_2=28, S_5 \in \{1,2\}$)** | `no_deg4_dim8_u_slice`, `no_deg4_dim8_p1_slice` | `DegreeSensitivity/D8UnifiedClosure.lean` | `M4` |
| **Cor. 7.5 (Tier-10)** | **Unconditional End-to-End `M4` Closure of $D = 8, w = (2^8, 1^k)$ ($\forall k \ge 5$)** | `weighted_d8_no_2_8_1_k_poly` | `DegreeSensitivity/D8UnifiedClosure.lean` | `M4` |
| Tab. 7.2 | Auto-generated finite two-block weighted catalog (**0** open candidates remaining in registered finite two-block catalog; does NOT prove $\log_3 6$ globally optimal) | Auto-generated from `experiments/generate_paper_tables.py` | `paper-B/generated_landscape_table.tex` | `M1` / `M2` / `M4` |
