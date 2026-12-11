# Paper-to-Lean Correspondence & Tier-8 Mathematical Errata Audit

**Last Updated:** 2026-12-11 (Tier-8 — **All 26 Exported Theorems 3-Kernel `M4` Verified** [`con-ron` 21,851 decls + `nanoda` + Lean `v4.35.0-rc2`] + End-to-End `M4` Exclusions of $D = 6, w = (3^1, 1^{13})$ and $D = 12, w = (3^6, 2^7)$)
**Lean 4 Trusted Surface:** [`lean-m4/Challenge.lean`](../lean-m4/Challenge.lean) (26 exported theorems)
**Independent Kernels:** Lean `v4.35.0-rc2`, `nanoda` (`nanoda_bin`), `con-ron` (`21,851` declarations accepted `--verified`, via Palomar `lake comparator`); standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`.
- **Full Tier-8 3-Kernel `M4` Verification Log:** `work/tier8-lean/mlda_3kernel_tier8.log` (`TIER8_3KERNEL_ALL_26_PASSED`, `Your solution is okay!`, generated via `work/tier8-lean/run_mlda_lean8.sh`).
- **Historical Baselines:** Tier-7 (`work/tier7-lean/mlda_3kernel_tier7.log`, 23 theorems, `21,323` `con-ron` decls); Tier-6 (`work/tier6-lean/mlda_3kernel_tier6.log`, 19 theorems, `20,921` `con-ron` decls); Tier-5 (`work/tier5-lean/mlda_3kernel_tier5.log`, 15 theorems, `17,585` `con-ron` decls).

---

## 1. Tier-6 Review Errata Resolution Log (Paper A & Paper B)

Every P0 and P1 mathematical issue identified in the Tier-6 review of `paper-A/main.tex` and `paper-B/main.tex` has been audited and fixed, with auto-generated tables replacing manual transcription:

| # | Manuscript & Issue | Lean 4 / Exact Ground Truth Audit | Tier-7 Resolution |
| :-: | :--- | :--- | :--- |
| **A1 (P0)** | Paper A §3 P21 proof cited an erroneous coset step (`|A_1| ≥ 8` implies coset containment). | **Lean 4 was ALREADY SOUND** (`P19P21CosetRigidity.lean` used an elementary 8-edge graph degree $\{0,4,8\}$ obstruction, NOT the faulty coset step). | Proved & formalized `constant_weight_affine_subspace_dim_le` (`ConstantWeightAffine.lean`, **`M4`**): any injective affine subspace $H \subseteq \mathbb{F}_2^n$ contained in a constant-weight-$k$ layer satisfies $\dim(H) \le k$ (fixing the Tier-7 prose transcription `dim(H)=0` in Tier-8). Added Lemma 3.2 and clean self-contained P21 proof to Paper A §3. |
| **A2 (P0)** | Paper A §2 $S_2 = 89$ proof used an unnecessary `16a ∈ E_even` detour. | Directly follows from $16|a| \le E_{\mathrm{even}} = 16 \implies |a| \le 1$, and $a = 0$ fails $S_2 = 89$ unless $E_{\mathrm{even}} = 0$. | Simplified Paper A Proposition 2.6 using $16|a| \le E_{\mathrm{even}}$ directly. |
| **A3 (P0)** | Paper A §5 & Conclusion inverted terminology ("full-anomaly-covering" vs "clean-coordinate subcase"), creating risk of misstating what the 56 + 14 VeriPB instances ruled out. | The `56` ($S_2=90$) and `14` ($S_2=91$) VeriPB proofs rule out the **Clean-Coordinate Subcase** ($\exists i : R_i = 0$); the remaining open frontier is the **Full-Anomaly-Coverage Regime** ($\forall i \in [14] : R_i \ge 2$). | Fixed terminology everywhere in Paper A Abstract, §5, Computation 5.2, and Conclusion; explicitly distinguished the 45 Clean-Pair orbits from the Clean-Coordinate subcase. |
| **A4 (P1)** | Paper A lacked canonical triangle lists for the 7 closed 2-manifolds, and Theorem 3.1 conflated classical Kasami–Tokura normal form with our formalized `codim = r - 2` predicate. | `KasamiTokuraRM.lean` formalizes the exact support-codimension bound `codim = r - 2`; all 7 manifolds are archived in `work/tier6-audit/tier6_manifold_euler_audit.json`. | Added auto-generated Appendix A (`paper-A/generated_manifolds_appendix.tex`, built by `experiments/generate_paper_tables.py`) and clarified classical vs formalized scope in Theorem 3.1. |
| **B1 (P0)** | Paper B §4 bi-graded Krawtchouk identity omitted the normalization factor $\binom{3}{a}^{-1}\binom{10}{b}^{-1}$. | `WeightedGranularNoGo.lean` already used exact un-averaged sums with pure integer multiplier $M = 1296$. | Fixed Paper B §4 to state both $\mathbb{E}[\chi_T(x) \mid k, l] = \frac{K_a^{(3)}(k)}{\binom{3}{a}} \frac{K_b^{(10)}(l)}{\binom{10}{b}}$ and the exact layer sum $\frac{\binom{3}{k}\binom{10}{l}}{\binom{3}{a}\binom{10}{b}} K_a^{(3)}(k) K_b^{(10)}(l)$. |
| **B2 (P0)** | Paper B Table 2 had manually transcribed conditional separation exponents $\alpha^*$ that drifted from exact roots of $\sum (w_i/D)^{\alpha^*} = 1$ (e.g., $D=5, w=(2,1^{11})$ is `1.645410`, not `1.6317`; $(2^9,1^k)$ exceeds $\alpha_0$ only for $k \ge 2$; $(3^9,1^k)$ only for $k \ge 4$). | Exact bisection in `experiments/generate_paper_tables.py` (140 iterations, verified in `tests/test_tier7_nae_and_papers.py`). | Replaced manual Table 2 with `\input{generated_landscape_table}` auto-generated directly from `generate_paper_tables.py`. |
| **B3 (P0/P1)** | Paper B Theorem 2.1 wrote $m \ge 1$ (needs $m \ge 2$ for unique $\alpha > 0$), Corollary 2.2 omitted origin sensitivity $s_0(g_i)$ & $g_i(0)=0$, and §2 did not clearly distinguish abstract Theorem 2.1 (`M4`) from prose Corollary 2.2. | `general_heterogeneous_recursive_separation` in `WeightedNoGoAndRecursive.lean` formalizes the abstract real recurrence Theorem 2.1. | Fixed $m \ge 2$ in Theorem 2.1, added $s_0(g_i)$ and $g_i(0)=0$ in §1 and Corollary 2.2, and added Remark 2.3 explicitly documenting formalization scope. |
| **B4 (P0, Tier-8)** | Paper B §5 Theorem 5.2 proof had flipped signs on $\pm \tfrac{1}{2}\Delta$ in the prose expansion of $h_f$ (`+1/2 Δ - 1/2 Δ(χ12+χ13+χ23)` instead of `-1/2 Δ + 1/2 Δ(χ12+χ13+χ23)`). | **Lean 4 (`WeightedSelfDualAndNAE.lean`) and ALL PB/Farkas scripts were ALREADY SOUND** (`z_{{a,b} U (T+3)} = +u_T`). | Fixed Paper B §5 Theorem 5.2 prose proof sign and added full Reproducibility Appendix B (`orbit41` $\Delta^*$ spectrum + pure-Python arbitrary-precision `int` overflow audit). |

---

## 2. Complete Paper-to-Lean Theorem Correspondence (26 Exported `M4` Theorems)

### Paper A — *Spectral and Topological Rigidity of Degree-Five Boolean Functions* (15 Exported `M4` Theorems)

| Paper A Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Prop. 2.1 | Layer-2 lower bound $S_2(f) \ge 85$ (historic LP baseline) | `layer2_ge_85_deg5_dim14` | `DegreeSensitivity/Layer2Ge85.lean` | `M4` |
| Thm. 2.2 | Forced Antipode Theorem: $f(\mathbf{1}^{14}) = 1$ | `forced_antipode_deg5_dim14` | `DegreeSensitivity/ForcedAntipode.lean` | `M4` |
| Thm. 2.3 | Antipodal Spectral Rigidity: $89 + S_{13}(f) \le S_2(f)$ ($e + t \le 2$) | `antipodal_defect_sum_le_two_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Cor. 2.4 | Sharp Layer-2 Bound: $S_2(f) \ge 89$ ($|E(G_f)| \le 2$) | `layer2_ge_89_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.5 | Conditional self-dualization from $S_{13}(f) \le 1$ (Towell) | `self_dual_reduction_of_layer13_le_one_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.6 | Automatic pointwise self-duality when $S_2(f) = 89$ | `layer2_eq_89_forces_self_dual_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Thm. 3.1 (helper) | Kasami–Tokura low-weight RM support codimension ($\operatorname{codim} = r - 2$) | `kasami_tokura_rm_codim` (internal to `P19Elimination`) | `DegreeSensitivity/KasamiTokuraRM.lean` (`KTPred`) | `M4` |
| **Lem. 3.2 (Tier-7)** | **Constant-Weight Affine Subspace Lemma**: $H \subseteq \{x : |x| = k\} \implies \dim(H) \le k$ | `constant_weight_affine_subspace_dim_le` | `DegreeSensitivity/ConstantWeightAffine.lean` | `M4` |
| Thm. 3.3 | Unconditional Layer-13 Bound: $S_{13}(f) \le 1$ (P19 & P21 excluded) | `layer13_le_one_deg5_dim14` | `DegreeSensitivity/P19Elimination.lean` | `M4` |
| **Thm. 3.4 (Main)** | **Unconditional Full Self-Dualization Reduction for $(14, 5)$** | `full_self_dual_reduction_deg5_dim14` | `DegreeSensitivity/P19Elimination.lean` | `M4` |
| Lem. 4.1 | Self-contained covering bound $C(12, 5, 2) \ge 9$ | `covering_12_5_2_ge_9` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.2 | Isolated Clean Pair existence on $S_2 = 90$ | `s2_eq_90_exists_isolated_clean_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.3 | Low-Anomaly Pair existence ($R_{ij} \le 2$, $\ge 42$ pairs if all $\ge 2$) on $S_2 = 91$ | `s2_eq_91_exists_low_anomaly_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.4 | Clean Pair 2-Manifold ($\chi(K) = 2$) & Euler Derivative Identity | `clean_pair_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.5 | Corrected Universal Weighted Euler Derivative Identity (with $\varepsilon_{ik} + \varepsilon_{jk}$) | `universal_weighted_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.6 | Local Parseval Energy Identity ($E_i = 54 + 8\delta_i + 6p_i + R_i$) | `local_parseval_energy_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Prop. 5.1 & App. A | Closed 2-Manifold link classification ($2n_4 + n_5 = 12$, 7 isomorphism types, auto-generated triangle lists) | Partial (`clean_pair_euler_derivative_identity` + $2n_4+n_5=12$ lemma; full enumeration verified in Python) | `DegreeSensitivity/CleanPairRigidity.lean` + `paper-A/generated_manifolds_appendix.tex` | `M3` / `M4` (partial) |
| Comp. 5.2 | Computer-assisted exclusions: $S_2=89$ (`676`), Clean-Coordinate Subcase $S_2=90$ (`56`) and $S_2=91$ (`14`) | `VeriPB 3.0.2` verified `.opb`/`.pbp` proofs (semantic OPB-to-Lean bridge open) | `work/tier4-pb/`, `work/tier5-pb/` | `M2_CERTIFIED` |

### Paper B — *Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition* (11 Exported `M4` Theorems + 1 Hybrid `M4`+`M2` Exclusion)

*Totals: 15 exported Lean 4 symbols in Paper A + 11 exported Lean 4 symbols in Paper B = **26 exported `M4` theorems** (`con-ron`: 21,851 declarations accepted `--verified`).*

| Paper B Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Thm. 2.1 | General Arbitrary-Ratio Budget-Tree Recursive Separation ($\sum r_i^\alpha = 1 \implies S(B) \ge (B/C)^\alpha$, $m \ge 2$) | `general_heterogeneous_recursive_separation` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Cor. 2.2 | Boolean budget-tree specialization ($s_0(G_B) \ge (B/C)^\alpha$) | Proved in prose (Remark 2.3 notes Boolean tree formalization as future work) | `paper-B/main.tex` | `M3` (prose) |
| Prop. 2.2 | Exact rational certificate for $\rho^3 - 9\rho - 2 = 0$ | `recursive_d8_rational_exponent_cert` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Prop. 2.3 | Inductive growth $9 s_{k+1} + 2 s_k \le s_{k+3} \implies s_k \ge c (621/200)^k$ | `heterogeneous_recurrence_growth` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Thm. 3.1 | Unconditional Weighted No-Go for $D = 8, w = (2^9, 1^k)$ & $D = 12, w = (3^9, 1^k)$ | `weighted_d8_no_2_9_1_poly` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Thm. 4.2 | Unconditional Weighted Granular No-Go for $D = 6, w = (2^3, 1^{10})$ (`1024 ≥ 1102`) | `weighted_d6_no_2_3_1_10_poly` | `DegreeSensitivity/WeightedGranularNoGo.lean` | `M4` |
| **Thm. 5.1 (Tier-7)** | **General Weighted Self-Dualization** (odd $D$, even heavy weights $w_h$, unit light weights) | `weighted_self_dualization_general` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| **§5 (Tier-7)** | **$\mathrm{NAE}_3$-Lifting Forced Endpoints** ($F_1(e_j)=1, F_0(\mathbf{1})=1, F_1(\mathbf{1})=0, \exists k : F_0(\mathbf{1}-e_k)=0$) | `nae_lifting_forced_endpoints` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| **Thm. 5.2 (Tier-7)** | **$\mathrm{NAE}_3$ Triple-Replication Spectral Rigidity** ($z_0=z_1=z_2=0$, $z_{\{a,b\}\cup(T+3)}=u_T$, $U_1=-10, U_3=18$, $e\le 1$, $R_\Delta \le 2$ / $\le 6$) | `nae_triple_replication_spectral_rigidity` | `DegreeSensitivity/WeightedSelfDualAndNAE.lean` | `M4` |
| **Thm. 5.3 (Tier-7)** | **Complete Hybrid Exclusion of $D = 5, w = (2^1, 1^{11})$** ($\alpha^* \approx 1.645410$) | `M4` reduction (above 3 theorems) + **74/74 `VeriPB 3.0.2` UNSAT proofs** + **exact integer High-Walsh Farkas certificate** (`4068 > 2540`, margin `+1528`, `W5^T Y = 0`, pure-Python arbitrary-precision `int` overflow audit; full reproducibility in Appendix B) | `work/tier7-pb-d5/mlda_d5_complete_veripb.log`, `work/tier7-delta/orbit41_unique_delta_farkas_cert.json` | `M4`+`M2` (Hybrid) |
| **Thm. 6.1 (Tier-8)** | **General Weighted Evenization** (even $D$, odd heavy weights $w_h$, unit light weights $\implies$ lossless $\widetilde{F}(\neg u, \neg y) = \widetilde{F}(u, y)$) | `weighted_evenization_general` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| **Thm. 6.2 (Tier-8)** | **Unconditional End-to-End Exclusion of $D = 6, w = (3^1, 1^{13})$** ($\alpha^* \approx 1.646320$, via Duals #1–#2 + Evenization + $\tau(\overline{G}) \ge 13 \implies 64 \le E_\Delta < 64$) | `weighted_d6_no_3_1_13_poly` | `DegreeSensitivity/WeightedEvenizationAndD6NoGo.lean` | `M4` |
| **Thm. 7.1 (Tier-8)** | **Unconditional Bi-Graded Farkas Exclusion of $D = 12, w = (3^6, 2^7)$** (upgraded `M2 → M4`, 20+19 cleared integer duals) | `weighted_d12_no_3_6_2_7_poly` | `DegreeSensitivity/WeightedD12FarkasNoGo.lean` | `M4` |
| Tab. 7.2 | Auto-generated weighted landscape (**2** live open candidates remaining: master `(2^8, 1^5)` and dominated `(2^8, 1^6)`) | Auto-generated from `experiments/generate_paper_tables.py` (`M1` LP strictly separated from `M2`/`M4`) | `paper-B/generated_landscape_table.tex` | `M1` / `M2` / `M4` |
