# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-10 (Tier-5 Complete)
- **Active Stage**: Tier-5 Verified → Ready for Tier-6 (15 Unconditional 3-Kernel `M4` Theorems, 746/746 `VeriPB` Refutations, Real Compiled `paper/main.pdf`)
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### Formally Verified in Lean 4 (`lean-m4/`, 3 Kernels: `con-ron` [17,585 decls] + `nanoda` + `Lean v4.35.0-rc2`, Axioms `[propext, Classical.choice, Quot.sound]`, Zero `sorry`, Zero `native_decide`, Zero External Assumptions)
1. `DegreeSensitivity.layer2_ge_85_deg5_dim14`: $S_2(f) \ge 85$ (preserved historical Farkas certificate) — **`M4`**
2. `DegreeSensitivity.forced_antipode_deg5_dim14`: $f(\mathbf{1}^{14}) = 1$ — **`M4`**
3. `DegreeSensitivity.antipodal_defect_sum_le_two_deg5_dim14`: $89 + S_{13}(f) \le S_2(f)$ (exact identity $12(e+t)+(a-1)(a-2)+R=30$) — **`M4`**
4. `DegreeSensitivity.layer2_ge_89_deg5_dim14`: $S_2(f) \ge 89$ ($|E(G_f)| \le 2$, defect graph $\in \{E_{14}, K_2, 2K_2, P_3\}$) — **`M4`**
5. `DegreeSensitivity.self_dual_reduction_of_layer13_le_one_deg5_dim14`: $S_{13}(f) \le 1 \implies \exists$ pointwise self-dual normalized $(14, 5)$ Boolean function (attributed to Towell `selfdualization.md`) — **`M4`**
6. `DegreeSensitivity.layer2_eq_89_forces_self_dual_deg5_dim14`: $S_2(f) = 89 \implies \forall x, f(!x) = !f(x)$ — **`M4`**
7. `DegreeSensitivity.layer13_le_one_deg5_dim14`: $S_{13}(f) \le 1$ **unconditionally** (via self-contained `KasamiTokuraRM.lean` + `P19P21CosetRigidity.lean`) — **`M4`**
8. `DegreeSensitivity.full_self_dual_reduction_deg5_dim14`: $\exists$ normalized $(14, 5)$ $f \implies \exists$ **pointwise self-dual** normalized $(14, 5)$ $F$ **unconditionally** — **`M4`**
9. `DegreeSensitivity.recursive_d8_rational_exponent_cert` *(Tier-5 New)*: Exact rational breakthrough bracket $6^{41} < 3^{67}$, $2^{67}\cdot 200^{41} < 621^{41}$, $(621/200)^3 - 9(621/200) - 2 < 0$ — **`M4`**
10. `DegreeSensitivity.heterogeneous_recurrence_growth` *(Tier-5 New)*: $s_{k+3} \ge 9 s_{k+1} + 2 s_k \implies s_k \ge c (621/200)^k$ — **`M4`**
11. `DegreeSensitivity.weighted_d8_no_2_9_1_poly` *(Tier-5 New)*: **Unconditional Weighted No-Go** on raw `MvPolynomial (Fin 10) ℝ` — no normalized origin-sensitive Boolean function of weighted degree $\le 8$ exists for $w = (2^9, 1)$ (immediately killing $D = 8, w = (2^9, 1^k)$ and $D = 12, w = (3^9, 1^k)$ for ALL $k \ge 1$!) — **`M4`**
12. `DegreeSensitivity.covering_12_5_2_ge_9` *(Tier-5 New)*: **Completely self-contained proof** of $C(12, 5, 2) \ge 9$ (no external Horsley dependency) — **`M4`**
13. `DegreeSensitivity.s2_eq_90_exists_isolated_clean_pair` *(Tier-5 New)*: Every self-dual normalized $(14, 5)$ Boolean function with $S_2(f) = 90$ ($K_2, R = 16$) admits an isolated clean coordinate pair $i \ne j$ ($R_{ij} = 0$) — **`M4`**
14. `DegreeSensitivity.s2_eq_91_exists_low_anomaly_pair` *(Tier-5 New)*: Every self-dual normalized $(14, 5)$ Boolean function with $S_2(f) = 91$ ($E_{14}, R = 28$) admits a pair $i \ne j$ with $R_{ij} \le 2$, and if every pair has $R_{ij} \ge 2$ then at least $42$ unordered pairs satisfy $R_{ij} = 2$ — **`M4`**
15. `DegreeSensitivity.clean_pair_euler_derivative_identity` *(Tier-5 New)*: For every isolated clean coordinate pair $\{i, j\}$, the active link complex $K$ satisfies $|F| = 8 + |Q|$, every active edge in exactly $2$ triangles, $\chi(K) = 2$, and for every $S$ disjoint from $\{i, j\}$: $4(h(1_S) - h(1_{S\cup\{i\}}) - h(1_{S\cup\{j\}}) + h(1_{S\cup\{i,j\}})) = 8 - 8\,\chi(K[S])$ with $\chi(K[S]) \in \{-1, 0, 1, 2, 3\}$ — **`M4`**

### VeriPB 3.0.2 & Exact Rational Certified Results (`M2_CERTIFIED`, 746 / 746 `VeriPB` Proofs + Exact Rational Farkas)
- **Complete Elimination of $S_2 = 89 \implies S_2(f) \ge 90$ (`676 / 676` VeriPB 3.0.2)**: $189$ $P_3$ + $337$ $2K_2$ Case A + $150$ $2K_2$ Case B (`126` base + `24` weight-5 ternary).
- **NEW — Unified Anomaly-Covering Theorem Across BOTH Remaining Self-Dual Branches (`70 / 70` VeriPB 3.0.2)**:
  - **$S_2 = 90$ ($K_2$, `56 / 56` VeriPB 3.0.2, FULL compressed `.tar.zst` proof archives preserved on MLDA with SHA-256!)**: `45 / 45` Case A (isolated clean coordinate $\delta_i = 0, R_i = 0$) + `11 / 11` Case B (`9` base + `2` weight-5 ternary-enhanced, defect-endpoint clean coordinate $\delta_u = 1, R_u = 0$).
  - **$S_2 = 91$ ($E_{14}$, `14 / 14` VeriPB 3.0.2)**: All 7 closed 2-manifold links $\times$ $p_i \in \{1, 2\}$.
  - **Consequence**: On BOTH $S_2 = 90$ and $S_2 = 91$, **NO coordinate $i \in [14]$ can be anomaly-free ($R_i \ge 2$ for ALL 14 coordinates)**!
- **NEW — Track B Exact Rational Farkas Refutation of $D = 12, w = (3^6, 2^7)$ (`M2_CERTIFIED`)**:
  - $\frac{4093}{5899} \le F(\mathbf{1}^{13}) \le \frac{53}{70}$ (16 and 15 active inequalities, exact integer denominators `17697` and `140`), contradicting $F(\mathbf{1}^{13}) \in \{0, 1\}$!
- **NEW — Universal Weighted Euler Characteristic Derivative Identity (`M3` / Symbolic + Exact Verification)**:
  - Generalizes Theorem 15 to *arbitrary* non-defect pairs $\{i, j\}$ (without $R_{ij} = 0$!): $16 D_{ij} h(1_S) = 8 - 8 \chi_r(S) \in \{-1, 0, 1, 2, 3\}$ with $\chi_r([14]\setminus\{i,j\}) = 2$. At $R_{ij} = 2$, Types 3A ($q_{k^*} = +1$) and 3B ($q_{k^*} = -2$) cancel identically (preserving $\chi(K) = 2$), while Type 5B ($r_{t^*} = +2$) uniquely pins $K_{\text{odd}} \cong (K_6 \setminus \triangle) \sqcup K_6$ ($S^2 \sqcup \mathbb{R}P^2$).
- **Important Evidence Boundary**: The 746 VeriPB refutations are `M2_CERTIFIED`; the semantic equivalence between the Boolean problem and Python-generated `.opb` encodings + 7-manifold orbit classification has not yet been formalized inside Lean 4.

### Track B Live Breakthrough Landscape (Updated After Tier-5 Eliminations)
- **Eliminated**: `D=8, w=(2^9,1^k)` and `D=12, w=(3^9,1^k)` (`M4` Lean 4); `D=12, w=(3^6,2^7)` (`M2` exact rational Farkas); `D=12, w=(3^5,2^9)` (`M1` bi-graded integer MILP infeasible); **0 / 2,183** 3-block configs ($D \le 12, m \le 12, \text{monos} \le 2000$) survive tri-graded LP!
- **Only 5 Genuinely Live 2-Block Self-Recursive Targets ($D \le 12, m \le 14$)**:
  1. `D = 5, w = (2^1, 1^11)` ($m = 12$, 1,256 monos, $\alpha^* = 1.645410$)
  2. `D = 8, w = (2^8, 1^5)` ($m = 13$, 2,122 monos, $\alpha^* = 1.632469$)
  3. `D = 6, w = (2^3, 1^10)` ($m = 13$, 2,175 monos, $\alpha^* = 1.656627$)
  4. `D = 8, w = (2^8, 1^6)` ($m = 14$, 3,474 monos, $\alpha^* = 1.654174$)
  5. `D = 6, w = (3^1, 1^13)` ($m = 14$, 4,474 monos, $\alpha^* = 1.646320$)

---

## 2. Recovery Points & Key Files
- Lean 4 3-kernel suite (15 theorems): `projects/degree-sensitivity/lean-m4/` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `DegreeSensitivity/CleanPairRigidity.lean`, `DegreeSensitivity/WeightedNoGoAndRecursive.lean`)
- 3-kernel log: `projects/degree-sensitivity/work/tier5-lean/mlda_3kernel_tier5.log`
- Tier-5 VeriPB SHA-256 manifests & compressed MLDA archives (56/56 `K_2` proofs):
  - `work/tier5-s90-k2-clean-coord/mlda_k2_veripb_manifest.txt` + `mlda_k2_bundle_sha256.txt` (`tier5_s90_k2_veripb_bundle.tar.zst`, 1.4 GB on MLDA)
  - `work/tier5-s90-k2-caseB-wt5/mlda_k2B_wt5_veripb_manifest.txt` + `mlda_k2B_wt5_bundle_sha256.txt` (`tier5_s90_k2B_wt5_veripb_bundle.tar.zst`, 12 MB on MLDA)
- Private manuscript & compiled PDF: `projects/degree-sensitivity/paper/main.tex`, `projects/degree-sensitivity/paper/references.bib`, `projects/degree-sensitivity/paper/main.pdf`
- Tier-5 report: `projects/degree-sensitivity/outputs/tier5-clean-pair-and-trackB-report.md`
- Tier-5 scripts & tests: `experiments/audit_tier5_trackA_and_trackB.py`, `experiments/audit_tier5_trackB_nogo_and_scan.py`, `experiments/audit_tier5_exact_identities.py`, `experiments/certify_tier5_s90_k2_clean_coord.py`, `experiments/certify_tier5_s90_k2B_wt5.py`, `experiments/audit_tier5_trackB_live_and_s91_perturbation.py`, `experiments/audit_tier5_trackB_exact_milp_scan.py`, `experiments/audit_tier5_clean_pair_aeven_lp.py`, `tests/test_tier5_clean_pair_and_trackB.py`

---

## 3. Tier-6 Next Actions
1. **P0 — Attack $S_2 = 90$ ($K_2, R = 16$) via Single-Anomaly Coordinates ($R_i = 2$) & Clean Pair Coupling**:
   - Since ALL 14 coordinates have $R_i \ge 2$ (`M2`) and an isolated Clean Pair $\{i, j\}$ exists (`M4`), classify $R_i = 2$ (single anomalous odd coefficient containing $i$) + Clean Pair degree-4 even completion $A^{\text{even}}$ with integer Parseval/2-adic cuts to eliminate $S_2 = 90$!
2. **P0 — Formalize Universal Weighted Euler Identity (`M4`) & 7-Manifold Link Classification in Lean 4**:
   - Upgrade Remark~\ref{rem:univ-euler} to a 3-kernel `M4` theorem in `CleanPairRigidity.lean`, and begin formalizing the 7-manifold link classification ($d_t \le 2$, $2n_4 + n_5 = 12$) to narrow the `M2 → M4` semantic bridge.
3. **P1 — Track B Exact Spectral Audit & Bounded Search on the 5 Remaining 2-Block Candidates**:
   - Focus on `D = 6, w = (2^3, 1^10)` ($\alpha^* = 1.656627$) and `D = 8, w = (2^8, 1^5)` ($\alpha^* = 1.632469$) using coupled slice Parseval + exact PB/GPU-RRR probes, plus exact rational certificate for `D = 12, w = (3^5, 2^9)`.
