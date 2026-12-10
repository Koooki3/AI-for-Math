# Paper-to-Lean Correspondence & Tier-6 Mathematical Errata Audit

**Last Updated:** 2026-12-11 (Tier-6 — 15 Theorems 3-Kernel `M4` Verified; 4 New Tier-6 Theorems Formalized, Final 19-Theorem 3-Kernel Run Pending MLDA VPN Reconnection)
**Lean 4 Trusted Surface:** [`lean-m4/Challenge.lean`](../lean-m4/Challenge.lean) (19 exported theorems)
**Independent Kernels:** Lean `v4.35.0-rc2`, `nanoda`, `con-ron` (standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`).
- **Verified 3-Kernel `M4` Baseline:** 15 theorems (`work/tier5-lean/mlda_3kernel_tier5.log`, `TIER5_3KERNEL_ALL_15_PASSED`).
- **Tier-6 Lean 4 Status:** `general_heterogeneous_recursive_separation`, `local_parseval_energy_identity`, and `universal_weighted_euler_derivative_identity` compiled cleanly on MLDA (`Lean v4.35.0-rc2`, zero errors); `weighted_d6_no_2_3_1_10_poly` had its sole `dualWeight13` match-splitter recursion fixed locally and awaits MLDA VPN reconnection for the final `lake exe comparator` 19-theorem 3-kernel run (`work/tier6-lean/run_mlda_lean6.sh`).

---

## 1. Tier-5 Manuscript Errata Resolution Log

Every mathematical issue identified in the AI-assisted review of the Tier-5 draft (`paper/main.tex`) has been audited against Lean 4 source code and resolved for the split Tier-6 manuscripts (`paper-A/main.tex` and `paper-B/main.tex`):

| # | Issue in Tier-5 Draft (`paper/main.tex`) | Lean 4 Ground Truth Audit | Tier-6 Resolution |
| :-: | :--- | :--- | :--- |
| **E1 (P0)** | Theorem 3.1(2) misstated Kasami–Tokura weight-$\frac{3}{2} 2^{n-r}$ support codimension as `2` for general `r ≥ 2` (false at `r = 2, n = 4`: `x₁x₂ + x₃x₄` has weight `6` and cannot fit in a 4-point codim-2 affine subspace). | **Lean 4 was ALREADY EXACT!** `KasamiTokuraRM.lean:1102–1106` defines `KTPred` with `HasAffSupp (k := r - 2) h` (exact codimension `r - 2`, specializing to `4 - 2 = 2` at `r = 4` for P19). Zero soundness impact on `layer13_le_one_deg5_dim14`. | Fixed prose statement in Paper A Theorem 3.1(2) to $\operatorname{codim}(H) = r - 2$ (and verified exact match with `KasamiTokuraRM.lean`). |
| **E2 (P0)** | Remark 4.4 stated a Universal Weighted Euler Identity for any non-defect pair `{i, j}` without the defect-edge correction terms $\varepsilon_{ik} + \varepsilon_{jk}$ when `i` or `j` touches *other* defect edges. | `clean_pair_euler_derivative_identity` in `CleanPairRigidity.lean` required `defectDeg f i = 0 ∧ defectDeg f j = 0`, where $\varepsilon_{ik} = \varepsilon_{jk} = 0$, so Tier-5 `M4` was sound. | Corrected Paper A formula to include $\varepsilon_{ik} + \varepsilon_{jk}$ inside $\chi_r(S)$, AND formalized the corrected `universal_weighted_euler_derivative_identity` unconditionally in Lean 4 (`M4`). |
| **E3 (P0)** | Lemma 4.1 ($C(12,5,2) \ge 9$) prose contained a verbose, imprecise final case split. | `covering_12_5_2_ge_9_proof` in `CleanPairRigidity.lean` was already formally verified via `omega` on `a, b, c, r, h`. | Replaced Paper A proof with the 3-line algebraic derivation $r = 2h - 3 + c \implies 3h \le 2h^2 - 4h + 5 + (h - 2)c$, ruling out $h \in \{0, 1, 2\}$ immediately. |
| **E4 (P1)** | Table 1 last row wrote $16 D_{ij} h \in [-1, 3]$ instead of $\chi(K[S]) \in [-1, 3]$ and $16 D_{ij} h \in \{-16, -8, 0, 8, 16\}$. | `CleanPairRigidity.lean:2008` proved `-1 ≤ chiS ∧ chiS ≤ 3` and `4 * (...) = 8 - 8 * chiS`. | Fixed Table 1 in Paper A. |
| **E5 (P1)** | Abstract was ~2 pages long and mixed internal proof/engineering metadata; §3 and §5 omitted human-readable proofs; §6 conflated floating-point LP screening (`2,183` 3-block configs) with exact proofs; AI Disclosure called AI-assisted critique "third-party scientific review". | N/A (manuscript structure & epistemic precision). | Split into clean **Paper A** and **Paper B** (~220-word abstracts each); added full human-readable P19/P21 and 7-manifold classification proofs; strictly separated `M1` floating-point LP vs. `M2` exact rational/VeriPB vs. `M4` 3-kernel Lean 4; clarified AI-assisted review disclosure; moved engineering metadata to Reproducibility Appendices. |

---

## 2. Complete Paper-to-Lean Theorem Correspondence (19 Exported `M4` Theorems)

### Paper A — *Spectral and Topological Rigidity of Degree-Five Boolean Functions*

| Paper A Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| Prop. 2.1 | Layer-2 lower bound $S_2(f) \ge 85$ (historic LP baseline) | `layer2_ge_85_deg5_dim14` | `DegreeSensitivity/Layer2Ge85.lean` | `M4` |
| Thm. 2.2 | Forced Antipode Theorem: $f(\mathbf{1}^{14}) = 1$ | `forced_antipode_deg5_dim14` | `DegreeSensitivity/ForcedAntipode.lean` | `M4` |
| Thm. 2.3 | Antipodal Spectral Rigidity: $89 + S_{13}(f) \le S_2(f)$ ($e + t \le 2$) | `antipodal_defect_sum_le_two_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Cor. 2.4 | Sharp Layer-2 Bound: $S_2(f) \ge 89$ ($|E(G_f)| \le 2$) | `layer2_ge_89_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.5 | Conditional self-dualization from $S_{13}(f) \le 1$ (Towell) | `self_dual_reduction_of_layer13_le_one_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Prop. 2.6 | Automatic pointwise self-duality when $S_2(f) = 89$ | `layer2_eq_89_forces_self_dual_deg5_dim14` | `DegreeSensitivity/AntipodalSpectralRigidity.lean` | `M4` |
| Thm. 3.1 (helper) | Kasami–Tokura low-weight RM classification ($\operatorname{codim} = r - 2$) | `kasami_tokura_rm_codim` (internal to `P19Elimination`) | `DegreeSensitivity/KasamiTokuraRM.lean` (`KTPred`) | `M4` |
| Thm. 3.2 | Unconditional Layer-13 Bound: $S_{13}(f) \le 1$ (P19 & P21 excluded) | `layer13_le_one_deg5_dim14` | `DegreeSensitivity/P19Elimination.lean` | `M4` |
| **Thm. 3.3 (Main)** | **Unconditional Full Self-Dualization Reduction for $(14, 5)$** | `full_self_dual_reduction_deg5_dim14` | `DegreeSensitivity/P19Elimination.lean` | `M4` |
| Lem. 4.1 | Self-contained covering bound $C(12, 5, 2) \ge 9$ | `covering_12_5_2_ge_9` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.2 | Isolated Clean Pair existence on $S_2 = 90$ | `s2_eq_90_exists_isolated_clean_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.3 | Low-Anomaly Pair existence ($R_{ij} \le 2$, $\ge 42$ pairs if all $\ge 2$) on $S_2 = 91$ | `s2_eq_91_exists_low_anomaly_pair` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| Thm. 4.4 | Clean Pair 2-Manifold ($\chi(K) = 2$) & Euler Derivative Identity | `clean_pair_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M4` |
| **Thm. 4.5 (Tier-6)** | **Corrected Universal Weighted Euler Derivative Identity** (with $\varepsilon_{ik} + \varepsilon_{jk}$) | `universal_weighted_euler_derivative_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M3` (Lean 4.35 built; 3-kernel pending VPN) |
| **Thm. 4.6 (Tier-6)** | **Local Parseval Energy Identity** ($E_i = 54 + 8\delta_i + 6p_i + R_i$) | `local_parseval_energy_identity` | `DegreeSensitivity/CleanPairRigidity.lean` | `M3` (Lean 4.35 built; 3-kernel pending VPN) |
| Prop. 5.1 | Closed 2-Manifold link classification ($2n_4 + n_5 = 12$, 7 isomorphism types) | Partial (`clean_pair_euler_derivative_identity` + $2n_4+n_5=12$ lemma; full enumeration verified in Python) | `DegreeSensitivity/CleanPairRigidity.lean` + `experiments/` | `M3` / `M4` (partial) |
| Comp. 5.2 | Computer-assisted exclusions: $S_2=89$ (`676`), full-covering $S_2=90$ (`56`), full-covering $S_2=91$ (`14`) | `VeriPB 3.0.2` verified `.opb`/`.pbp` proofs (semantic OPB-to-Lean bridge open) | `work/tier4-pb/`, `work/tier5-pb/` | `M2_CERTIFIED` |

### Paper B — *Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition*

| Paper B Reference | Mathematical Statement | Lean 4 `Challenge.lean` Symbol | Implementation Module | Evidence Level |
| :--- | :--- | :--- | :--- | :---: |
| **Thm. 2.1 (Tier-6)** | **General Arbitrary-Ratio Budget-Tree Recursive Separation** ($\sum r_i^\alpha = 1 \implies S(B) \ge (B/C)^\alpha$) | `general_heterogeneous_recursive_separation` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M3` (Lean 4.35 built; 3-kernel pending VPN) |
| Prop. 2.2 | Exact rational certificate for $\rho^3 - 9\rho - 2 = 0$ ($\log_3 6 < \frac{67}{41} < \log_2 \frac{621}{200} < \log_2 \rho$) | `recursive_d8_rational_exponent_cert` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| Prop. 2.3 | Inductive growth $9 s_{k+1} + 2 s_k \le s_{k+3} \implies s_k \ge c (621/200)^k$ | `heterogeneous_recurrence_growth` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| **Thm. 3.2** | **Unconditional Weighted No-Go for $D = 8, w = (2^9, 1^k)$** (and $D = 12, w = (3^9, 1^k)$) | `weighted_d8_no_2_9_1_poly` | `DegreeSensitivity/WeightedNoGoAndRecursive.lean` | `M4` |
| **Thm. 4.2 (Tier-6)** | **Unconditional Weighted Granular No-Go for $D = 6, w = (2^3, 1^{10})$** (`1024 ≥ 1102`) | `weighted_d6_no_2_3_1_10_poly` | `DegreeSensitivity/WeightedGranularNoGo.lean` | `M2` Exact-$\mathbb{Q}$ (`M4` pending VPN) |
| Prop. 5.1 | Exact rational bi-graded Farkas No-Go for $D = 12, w = (3^6, 2^7)$ ($\frac{4093}{5899} \le F(\mathbf{1}^{13}) \le \frac{53}{70}$) | Exact-$\mathbb{Q}$ Python verifier (`audit_tier5_farkas_3_6_2_7.py`) | `experiments/audit_tier5_farkas_3_6_2_7.py` | `M2_CERTIFIED` |
| Tab. 5.2 | Floating-point LP screening of `2,183` 3-block configs & 4 remaining live candidates | Clearly flagged as `M1` numerical screening (not exact proof) | `experiments/screen_tier5_3block_lp.py`, `experiments/audit_tier6_weighted_granular.py` | `M1_SCREENED` |
