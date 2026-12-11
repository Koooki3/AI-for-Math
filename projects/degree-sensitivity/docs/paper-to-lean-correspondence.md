# Paper-to-Lean Correspondence & Mathematical Errata Audit (Tier-12)

**Last Updated:** 2026-12-12 (Tier-12 — **All 50 Exported Theorems 3-Kernel `M4` Verified** [`con-ron` `26,070` decls + `nanoda` + Lean `v4.35.0-rc2`], **Branch~(B) Irreducibility & FAC-Conditional Unique Spectrum `(0, 0, 8)` + Exact Fourier Booleanity Convolution**, **Complete $R_{ij} = 2$ Complex Theory with Exhaustion-Free SNTC Collapse $\chi(K) \in \{1, 2\}$**, and **3-Kernel Lean 4 `M4` Upgrade of Orbit #41 High-Walsh Farkas Lift Impossibility `8136 > 5080`**)
**Lean 4 Trusted Surface:** [`lean-m4/Challenge.lean`](../lean-m4/Challenge.lean) (**50** exported theorems)
**Independent Kernels:** Lean `v4.35.0-rc2`, `nanoda` (`nanoda_bin`), `con-ron` (`26,070` declarations accepted `--verified`, via Palomar `lake comparator`); standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`.
- **Full Tier-12 3-Kernel `M4` Verification Log:** `work/tier12-lean/mlda_3kernel_tier12.log` (`TIER12_3KERNEL_ALL_50_PASSED`, `Your solution is okay!`, generated via `work/tier12-lean/run_mlda_lean12.sh`).
- **Historical Baselines:** Tier-11 (`work/tier11-lean/mlda_3kernel_tier11.log`, 44 theorems, `25,277` `con-ron` decls); Tier-10 (`36` theorems, `24,603` decls); Tier-9 (`32` theorems, `24,316` decls); Tier-8 (`26` theorems, `21,851` decls); Tier-7 (`23` theorems, `21,323` decls); Tier-6 (`19` theorems, `20,921` decls); Tier-5 (`15` theorems, `17,585` decls).

---

## 1. Mathematical Errata & Upgrade Log (Tier-6 through Tier-12)

Every P0, P1, and P2 mathematical and compilation issue identified in adversarial audits of `paper-A/main.tex` and `paper-B/main.tex` has been audited and resolved, with auto-generated tables and appendices replacing manual transcription:

| # | Manuscript & Issue | Lean 4 / Exact Ground Truth Audit | Resolution |
| :-: | :--- | :--- | :--- |
| **A1–A7 (Tier-7–11)** | Paper A P21 coset lemma, $S_2=89$ shortcut, terminology, 7-manifold appendix, Remark 5.3 exploratory `M1` scope, Forced Antipode outline, full-odd-spectrum Branch B remark, 51 abstract vs relative embeddings, exhaustion-free $R_{ij}=2$ no-$(+2)$, sharpened Branch B/$S_2=91$ bounds, Subcube Congruence Rigidity. | Verified across `ConstantWeightAffine.lean`, `P19P21CosetRigidity.lean`, `MultiPairCleanRigidity.lean`, `TrackAPos2ObstructionAndBounds.lean`, `SubcubeCongruenceRigidity.lean`. | Resolved & locked by Tier-7–11 tests. |
| **A8 (Tier-12)** | Strengthen Branch~(B) unconditionally via Anomaly-Coverage Irreducibility (Private Isolated Pair $\implies n_1=p=0, n_3 \le 1$) and FAC-conditional unique spectrum $(0,0,8)$ (`10*(+1), 4*(+2), 108*(-1), 8*(-1), 114*(+1), |C_5^{\mathrm{odd}}|=122, N_2^I \ge 47$); establish complete $R_{ij}=2$ complex structure including exhaustion-free SNTC collapse $u_3 \le 1, E_4 \le 1, u_3+E_4 \le 1 \implies \chi(K) \in \{1,2\}$ and deg-3 $\chi(K)=2$; formalize exact Fourier Booleanity convolution & weight-10 hitting-set corollary; record abstract 8-block covering SAT negative finding. | `BranchBUniqueSpectrumAndConvolution.lean` & `SingleNegativeTriangleComplex.lean` (5 new 3-kernel `M4` theorems). | Added Theorems `thm:branchB-irreducibility`, `thm:sntc-collapse`, `thm:deg3-r2-complex`, `thm:fourier-conv`; updated Abstract, Intro (`29` Paper A / `50` total), Remark 5.4, Conclusion, Appendix B (`con-ron` `26,070` decls). |
| **B1–B7 (Tier-7–11)** | Paper B bi-graded Krawtchouk normalization, landscape table, Theorem 2.1 $m \ge 2$ & Remark 2.3, NAE₃ sign fix & Orbit #41 appendix, Appendix C `D=12` weights, `D=8, w=(2^8,1^k)` `M4` closure, `D=12, w=(3^a,2^b)` `M4` upgrade, explicit $0 < w_i < D$, zero `xdvipdfmx` warnings. | Verified across `WeightedGranularNoGo.lean`, `WeightedSelfDualAndNAE.lean`, `WeightedD12FarkasNoGo.lean`, `D8UnifiedClosure.lean`, `WeightedD12No3x5_2x9.lean`. | Resolved & locked by Tier-7–11 tests. |
| **B8 (Tier-12)** | (i) Upgrade Orbit #41 High-Walsh Farkas lift impossibility (`8136 > 5080`, `4068 > 2540` half-cube) from `M2` to 3-kernel Lean 4 `M4` via 11-stage `BitTree` FWHT; (ii) embed all 4 exact cleared integer dual weight tables for `D=12, w=(3^5,2^9)` directly in Paper B as Appendix D (`generated_d12_3x5_2x9_appendix.tex`, with granularity step `g_{a,b} = 2^{6 - m(a,b)}` verified); (iii) clarify "solver-free" accurately ("verification requires no trusted solver judgment; LP/MILP solvers assisted dual discovery"). | `Orbit41HighWalshNoLift.lean` (`d5_orbit41_unique_delta_no_deg5_boolean_lift`, `M4`); `experiments/gen_paperB_appD_d12_weights.py` verified against `WeightedD12No3x5_2x9.lean`. | Updated Abstract, Intro, Theorem `thm:d5-hybrid`, `generated_landscape_table.tex`, Theorem `thm:granular-3-5-2-9`, Section `subsec:d8-three-profile`, Appendix A (`21` Paper B / `50` total, `con-ron` `26,070` decls), Appendix B, and added Appendix D (`app:d12-3x5-2x9`); zero `xdvipdfmx` warnings. |

---

## 2. Complete Paper-to-Lean Theorem Correspondence (**50** Exported `M4` Theorems)

### Paper A — *Spectral and Topological Rigidity of Degree-Five Boolean Functions* (**29** Exported `M4` Theorems)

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
| Thm. 5.5 | Exhaustion-Free $R_{ij} = 2$ No-$(+2)$ Obstruction (spanning-tree/bridge-parity $\chi(C) \le 2$) | `isolated_r2_pair_no_deg5_pos2_anomaly` | `DegreeSensitivity/TrackAPos2ObstructionAndBounds.lean` | `M4` |
| Thm. 5.6 | Sharpened Branch B ($5p + 7n_3 + 10n_1 \le 20$; FAC $p+n_3 \le 2$) & $S_2=91$ ($N_0=0 \Rightarrow p \le 9$) | `s2_eq_90_branchB_anomaly_count_bounds`, `s2_eq_91_no_clean_pair_pos2_le_nine` | `DegreeSensitivity/TrackAPos2ObstructionAndBounds.lean` | `M4` |
| **Thm. 5.7 (Tier-12)** | **Branch~(B) Irreducibility & Unconditional Bounds** (every $P \in \mathcal{A}$ has a Private Isolated Pair; unconditionally $n_1 = 0, p = 0, n_3 \le 1, q \ge 7$) & **FAC-Conditional Unique Spectrum $(0, 0, 8)$** (`10*(+1), 4*(+2), 108*(-1), 8*(-1), 114*(+1), |C_5^{\mathrm{odd}}| = 122, N_2^I \ge 47$, $\ge 10$ isolated coords each with $\ge 8$ isolated $R_{ij}=2$ partners) | `s2_eq_90_branchB_irreducibility_and_unconditional_bounds`, `s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners` | `DegreeSensitivity/BranchBUniqueSpectrumAndConvolution.lean` | `M4` |
| **Thm. 5.8 (Tier-12)** | **Single-Negative-Triangle Complex (SNTC) Structure & Exhaustion-Free Topological Collapse** ($u_3 \le 1 \land E_4 \le 1 \land u_3 + E_4 \le 1 \implies \chi(K) \in \{1, 2\}$, refuting all $\chi \in \{3, 4\}$ profiles) | `isolated_r2_single_negative_triangle_complex_structure` | `DegreeSensitivity/SingleNegativeTriangleComplex.lean` | `M4` |
| **Thm. 5.9 (Tier-12)** | **Degree-$3$ $R_{ij} = 2$ Anomaly Complex Structure** (closed 2-manifold, every active edge deg 2, $\chi(K) = 2$, exact degree equations for $q_c \in \{+1, -2\}$) | `isolated_r2_deg3_anomaly_complex_structure` | `DegreeSensitivity/SingleNegativeTriangleComplex.lean` | `M4` |
| **Thm. 5.10 (Tier-12)** | **Exact Integer Fourier Booleanity Convolution, Mod-$2$ Parity & Weight-$10$ Hitting-Set Intersecting Corollary** | `fourier_booleanity_convolution_exact_and_mod2_parity` | `DegreeSensitivity/BranchBUniqueSpectrumAndConvolution.lean` | `M4` |
| Thm. 5.11 | Intersecting Clean-Pair Link Compatibility ($\operatorname{link}_{K_{ij}}(k) = \operatorname{link}_{K_{ik}}(j)$) | `intersecting_clean_pair_link_compatibility` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| Thm. 5.12 | $S_2 = 91$ Low-Anomaly Pair Count Bounds ($2N_0 + N_2 \ge 42$) | `s2_eq_91_low_anomaly_pair_count` | `DegreeSensitivity/MultiPairCleanRigidity.lean` | `M4` |
| Thm. 6.1 | Universal Subcube Layer-$r$ & Top-Evaluation Möbius–Krawtchouk Identities ($d < r \le m$) | `subcube_layer_r_mobius_identity`, `subcube_top_eval_mobius_layer_identity` | `DegreeSensitivity/SubcubeCongruenceRigidity.lean` | `M4` |
| Thm. 6.2 | Self-Dual $(14, 5)$ Subcube Congruence Rigidity (mod $3, 5, 7, 14$ across $|J| \in \{8, 10, 11, 12, 13, 14\}$) | `self_dual_deg5_dim14_subcube_congruences` | `DegreeSensitivity/SubcubeCongruenceRigidity.lean` | `M4` |
| Prop. 5.1 | 7 closed 2-manifolds, 45 clean-pair orbits, 51 abstract/orbit pairs vs relative embeddings | Verified in Python (`work/tier6-audit/`, `work/tier10-trackA/`) | `experiments/audit_tier6_manifolds_euler.py` | `M3` / `M2` |
| Comp. 5.2 | Computer-assisted exclusions: $S_2=89$ (`676`), Clean-Coordinate Subcase $S_2=90$ (`56`) & $S_2=91$ (`14`) | `VeriPB 3.0.2` verified `.opb`/`.pbp` proofs (OPB semantic bridge open) | `work/tier4-pb/`, `work/tier5-pb/` | `M2_CERTIFIED` |

### Paper B — *Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition* (**21** Exported `M4` Theorems + 1 Hybrid `M4`+`M2` Exclusion)

*Totals: 29 exported Lean 4 symbols in Paper A + 21 exported Lean 4 symbols in Paper B = **50 exported `M4` theorems** (`con-ron`: `26,070` declarations accepted `--verified`).*

| Paper B Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Thm. 2.1 | General Arbitrary-Ratio Budget-Tree Recursive Separation ($m \ge 2, 0 < r_i < 1$) | `general_heterogeneous_recursive_separation` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Cor. 2.2 | Boolean budget-tree specialization ($s_0(G_B) \ge (B/C)^\alpha$) | Proved in prose (Remark 2.3) | `paper-B/main.tex` | `M3` (prose) |
| §2 | Exact rational certificate for $\rho^3 - 9\rho - 2 = 0$ & recurrence growth | `recursive_d8_rational_exponent_cert`, `heterogeneous_recurrence_growth` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Thm. 3.1 | Unconditional Weighted No-Go for $D = 8, w = (2^9, 1^k)$ & $D = 12, w = (3^9, 1^k)$ | `weighted_d8_no_2_9_1_poly` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Thm. 4.1 | General Support-Extension Fourier Granularity ($2^{n+1-m(T)} \mid \sum h\chi_T$) | `support_extension_fourier_granularity` | `DegreeSensitivity/SupportExtensionAndD8Reduction.lean` | `M4` |
| Thm. 4.3 | Unconditional Weighted Granular No-Go for $D = 6, w = (2^3, 1^{10})$ (`1024 ≥ 1102`) | `weighted_d6_no_2_3_1_10_poly` | `DegreeSensitivity/WeightedGranularNoGo.lean` | `M4` |
| Thm. 5.1 | General Weighted Self-Dualization (odd $D$, even heavy weights) | `weighted_self_dualization_general` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| §5 | $\mathrm{NAE}_3$-Lifting Forced Endpoints & Triple-Replication Spectral Rigidity | `nae_lifting_forced_endpoints`, `nae_triple_replication_spectral_rigidity` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| **Thm. 5.3 & App. B (Tier-12)** | **Complete Hybrid Exclusion of $D = 5, w = (2^1, 1^{11})$ ($\alpha^* \approx 1.645410$)**: NAE₃ reductions (`M4`) + **Orbit #41 High-Walsh Farkas Lift Impossibility (`8136 > 5080`, upgraded `M2 → M4` via 11-stage `BitTree` FWHT!)** + 74/74 `VeriPB 3.0.2` cubic-$\Delta$ proofs (`M2`) | `d5_orbit41_unique_delta_no_deg5_boolean_lift` (+ 74 `VeriPB` proofs) | `DegreeSensitivity/Orbit41HighWalshNoLift.lean`, `work/tier7-pb-d5/` | `M4`+`M2` (Hybrid) |
| Thm. 6.1 | General Weighted Evenization (even $D$, odd heavy weights) | `weighted_evenization_general` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| Thm. 6.2 | Unconditional End-to-End Exclusion of $D = 6, w = (3^1, 1^{13})$ ($\alpha^* \approx 1.646320$) | `weighted_d6_no_3_1_13_poly` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| Thm. 7.1 & App. C | Unconditional Bi-Graded Farkas Exclusion of $D = 12, w = (3^6, 2^7)$ | `weighted_d12_no_3_6_2_7_poly` | `DegreeSensitivity/WeightedD12FarkasNoGo.lean` | `M4` |
| Thm. 7.2 & **App. D (Tier-12)** | Unconditional Pure-Integer 4-Dual Granular Exclusion of $D = 12, w = (3^5, 2^9)$ & Infinite Family $w = (3^a, 2^b)$ ($a \ge 5, b \ge 9$) (all 4 exact dual tables embedded in Appendix D!) | `weighted_d12_no_3_5_2_9_poly`, `weighted_d12_no_3_a_2_b_poly` | `DegreeSensitivity/WeightedD12No3x5_2x9.lean`, `paper-B/generated_d12_3x5_2x9_appendix.tex` | `M4` |
| Thm. 7.3 | Forced Bi-Graded Bounds & Three-Profile Reduction ($S_2(F_0)=28, \{P_1,P_2,P_3\}$) | `d8_2x8_1x5_forced_layer_bounds`, `d8_2x8_1x5_three_profile_reduction` | `DegreeSensitivity/SupportExtensionAndD8Reduction.lean` | `M4` |
| Thm. 7.4 | Unified $P_2 / P_3 \Rightarrow U$ Slice Forcing (quadratic $M_3$ identity + `ValidSlice8` at $M_4 = -14$) | `d8_2x8_1x5_p2_p3_forces_u_slice` | `DegreeSensitivity/D8UnifiedClosure.lean` | `M4` |
| Thm. 7.5 | 7-Subcube Mod-3 Nonexistence of $U$ ($S_1=8, S_4=1$) and $P_1$ ($S_0=0, S_1=8, S_2=28, S_5 \in \{1,2\}$) | `no_deg4_dim8_u_slice`, `no_deg4_dim8_p1_slice` | `DegreeSensitivity/D8UnifiedClosure.lean` | `M4` |
| Cor. 7.6 | Unconditional End-to-End `M4` Closure of $D = 8, w = (2^8, 1^k)$ ($\forall k \ge 5$) | `weighted_d8_no_2_8_1_k_poly` | `DegreeSensitivity/D8UnifiedClosure.lean` | `M4` |
| Tab. 7.2 | Auto-generated finite catalog (**ZERO** `M1` two-block entries remain: all two-block candidates excluded at `M4` except $D=5,(2^1,1^{11})$ at hybrid `M4+M2` with Orbit #41 now `M4`; $2{,}183$ three-block configs remain `M1`-screened; does NOT prove $\log_3 6$ globally optimal) | Auto-generated from `experiments/generate_paper_tables.py` | `paper-B/generated_landscape_table.tex` | `M1` / `M2` / `M4` |
