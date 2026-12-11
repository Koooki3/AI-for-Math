# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-12 (Tier-12 Complete — **All 50 Exported Lean 4 Theorems 3-Kernel `M4` Verified** [`con-ron` `26,070` decls + `nanoda` + Lean 4.35], **Branch~(B) Anomaly-Coverage Irreducibility ($n_1=p=0, n_3 \le 1$ Unconditionally) & FAC-Conditional Unique Spectrum `(0, 0, 8)` (`|C_5^odd| = 122, N_2^I \ge 47`)**, **Complete $R_{ij} = 2$ Complex Theory with Exhaustion-Free SNTC Collapse $\chi(K) \in \{1, 2\}$**, **Exact Fourier Booleanity Convolution & Weight-10 Hitting-Set Corollary**, and **3-Kernel `M4` Upgrade of Orbit #41 High-Walsh Farkas Lift Impossibility `8136 > 5080`** + Paper B Appendix D)
- **Active Stage**: Tier-12 Complete (`TIER12_3KERNEL_ALL_50_PASSED`), Ready for Tier-13 Global Coupling Attack on $B_5 \in \{13, 14\}$ (Branch B unique `(0, 0, 8)` global SNTC + Fourier Booleanity convolution coupling; Branch A 51 intersecting clean-pair relative embeddings; $S_2 = 91$ low-anomaly star coupling) and Beyond-Two-Block Track B Exploration
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`) — **50 / 50 `M4` Theorems**
All **50** exported theorems in `lean-m4/Challenge.lean` & `Solution.lean` pass independent 3-kernel verification (`con-ron` [`26,070` decls `--verified`] + `nanoda` + `Lean v4.35.0-rc2` via Palomar `lake comparator`), with zero `sorry`, zero `native_decide`, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]` (`work/tier12-lean/mlda_3kernel_tier12.log`, `TIER12_3KERNEL_ALL_50_PASSED`):
- **Tier-1–11 Core Suite (44 theorems)**: Unconditional $(14, 5)$ Self-Dualization Reduction, Clean Pair & Multi-Pair Rigidity, Exhaustion-Free $R_{ij}=2$ No-$(+2)$ Obstruction, Universal Subcube Congruence Rigidity (mod $3, 5, 7, 14$), Heterogeneous Recursive Separation, Support-Extension Fourier Granularity, and end-to-end `M4` closures of `D=8 (2^9,1^k)`, `D=12 (3^9,1^k)`, `D=6 (2^3,1^{10})`, `D=6 (3^1,1^{13})`, `D=12 (3^6,2^7)`, `D=8 (2^8,1^k)` ($\forall k \ge 5$), and `D=12 (3^a,2^b)` ($\forall a \ge 5, b \ge 9$).
- **Tier-12 New `M4` Theorems (+6 theorems across 3 new modules)**:
  45. `s2_eq_90_branchB_irreducibility_and_unconditional_bounds` (`BranchBUniqueSpectrumAndConvolution.lean`): Every anomaly support $P \in \mathcal{A}$ in $S_2 = 90$ Branch~(B) contains a Private Isolated Pair $\{i, j\} \subseteq P \cap I$ ($R_{ij} = 2$), forcing unconditionally (without FAC!) **$n_1 = 0, p = 0, n_3 \le 1, q \ge 7$** (refuting $n_3 = 2, q = 6$ via the $C_6$ bipartite perfect-matching pigeonhole argument).
  46. `s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners` (`BranchBUniqueSpectrumAndConvolution.lean`): Under explicit Full Anomaly Coverage ($\forall v \in [14],\; R_v \ge 2$), refutes $n_3 = 1, q = 7$, locking Branch~(B) to the **unique** spectrum $(n_3, p, q) = (0, 0, 8)$ with exact global Fourier distribution (`10*(+1), 4*(+2)` at deg 1; `108*(-1)` at deg 3; `8*(-1), 114*(+1)` at deg 5, $|C_5^{\mathrm{odd}}| = 122$), **$N_2^I \ge 47$**, and $\ge 10$ isolated coordinates each having $\ge 8$ isolated $R_{ij} = 2$ partners.
  47. `fourier_booleanity_convolution_exact_and_mod2_parity` (`BranchBUniqueSpectrumAndConvolution.lean`): For any $\deg(f) \le 5$ Boolean function on $\{0,1\}^{14}$ and any $U \ne \varnothing$, $\sum_{|T|\le 5,\, |T\triangle U|\le 5} z_T z_{T\triangle U} = 0$, the count of unordered odd-coefficient pairs $\{A, B\}$ with $A \triangle B = U$ is even, and when $|U| = 10$, $\sum_{A \in \binom{U}{5}} z_A z_{U\setminus A} = 0$, unordered disjoint odd $5$-partitions are even, and $z_A \ge 0$ on $\binom{U}{5}$ forces every $A$ to have $z_A = 0$ or $z_{U\setminus A} = 0$ (Hitting-Set Intersecting Corollary!).
  48. `isolated_r2_single_negative_triangle_complex_structure` (`SingleNegativeTriangleComplex.lean`): Complete SNTC structure ($t^* \in K, |K| = 10 + |Q|$ even, vertex/edge degree laws, $2v_4 + v_5 + 3u_6 + 2u_7 = 15$, $\chi(K) = 1 + u_3 + E_4$) AND **original exhaustion-free topological collapse $u_3 \le 1 \land E_4 \le 1 \land u_3 + E_4 \le 1 \implies \chi(K) \in \{1, 2\}$**, eliminating all $\chi \in \{3, 4\}$ profiles without exhaustive search.
  49. `isolated_r2_deg3_anomaly_complex_structure` (`SingleNegativeTriangleComplex.lean`): Complete closed $2$-manifold structure for both degree-$3$ $R_{ij} = 2$ anomalies $q_c \in \{+1, -2\}$ (every active edge deg 2, even $|K|$, $\chi(K) = 2$, exact degree equations $(3, 7+v_5, 9)$ for $q_c=+1$ and $(6, 10+v_5, 12)$ for $q_c=-2$).
  50. `d5_orbit41_unique_delta_no_deg5_boolean_lift` (`Orbit41HighWalshNoLift.lean`): Upgrades the Orbit #41 High-Walsh Farkas lift impossibility (`8136 > 5080` over $\{0,1\}^{11}$, `4068 > 2540` half-cube) for $D = 5, w = (2^1, 1^{11})$ from `M2` to 3-kernel Lean 4 `M4` via an $11$-stage `BitTree` FWHT!

### B. Track B Status — Only 74 `VeriPB` Proofs Remain at `M2` Across the Entire Two-Block Catalog
- **3-Kernel Lean 4 `M4`**: `D=8 (2^9,1^k)`, `D=12 (3^9,1^k)`, `D=6 (2^3,1^{10})`, `D=6 (3^1,1^{13})`, `D=12 (3^6,2^7)`, `D=8 (2^8,1^k)` ($\forall k \ge 5$), `D=12 (3^a, 2^b)` ($\forall a \ge 5, b \ge 9$), PLUS all NAE₃ reductions AND the Orbit #41 High-Walsh Farkas lift impossibility (`8136 > 5080`) of `D=5 (2^1, 1^{11})`.
- **Hybrid `M4`+`M2`**: `D=5 (2^1,1^{11})` — ONLY the 74 `VeriPB 3.0.2` cubic-$\Delta$ proofs remain at `M2`.
- **Exploratory `M1` (3-block catalog only)**: `2,183` three-block configs (HiGHS LP screened).
- **Strict Epistemic Boundary**: Closing this finite two-block catalog does **NOT** prove Kushilevitz's exponent $\log_3 6$ globally optimal across arbitrary degrees, multi-block weight profiles, or non-composed Boolean functions.

### C. Track A ($B_5 \in \{13, 14\}$ — OPEN) Tier-12 Advances & Negative Findings
- **Positive Structural Breakthroughs (`M4`)**:
  - Unconditionally eliminated $n_1 > 0$, $p > 0$, and $n_3 = 2$ on $S_2 = 90$ Branch~(B), and collapsed FAC Branch~(B) from 5 parameterizations down to the **unique** spectrum $(0, 0, 8)$ (`|C_5^odd| = 122`, $N_2^I \ge 47$, $\ge 10$ isolated coords each with $\ge 8$ isolated $R_{ij} = 2$ partners).
  - Established complete $R_{ij} = 2$ complex theory, including the original exhaustion-free SNTC topological collapse $\chi(K) \in \{1, 2\}$ (refuting all $\chi \in \{3, 4\}$ profiles) and exact Fourier Booleanity convolution / weight-10 hitting-set intersecting corollary.
- **Preserved Negative Findings**:
  - Abstract 8-block covering models for Branch~(B) (`work/tier12-branchB-cover/cover_5x6_4x2_sum38.opb`, `cover_5x7_3_sum38.opb`, `cover_5x8_sum40.opb`) are **SAT** (`RoundingSat`), proving pure set-covering constraints alone cannot kill Branch~(B).
  - Local SNTC realizations DO exist as isolated 12-vertex complexes on $\chi \in \{1, 2\}$ (`work/tier12-discovery/tier12_sntc_existence.json`), confirming that killing Branch~(B) requires **global multi-pair coupling** (coupling the $\ge 47$ SNTCs + weight-10 Fourier Booleanity convolution + $\partial_4 C_5^{\mathrm{odd}} = 0$).

### D. Manuscripts Revised & Recompiled
- **Paper A (`paper-A/main.pdf`)**: Added Theorems `thm:branchB-irreducibility`, `thm:sntc-collapse`, `thm:deg3-r2-complex`, and `thm:fourier-conv`; updated Abstract, Intro (`29` Paper A / `50` total), Remark 5.4, Conclusion, and Appendix B (`con-ron` `26,070` decls). Clean MLDA `tectonic` build, zero `xdvipdfmx` warnings.
- **Paper B (`paper-B/main.pdf`)**: Upgraded Orbit #41 High-Walsh Farkas lift impossibility (`8136 > 5080`) from `M2` to `M4`, added Appendix D (`generated_d12_3x5_2x9_appendix.tex`) containing all 4 exact cleared integer dual weight tables for $D = 12, w = (3^5, 2^9)$, clarified solver-free verification phrasing, updated Appendix A (`21` Paper B / `50` total, `con-ron` `26,070` decls). Clean MLDA `tectonic` build, zero `xdvipdfmx` warnings.

---

## 2. Recovery Points & Key Files
- **Lean 4 50-Theorem Suite & MLDA 3-Kernel Log**:
  - `lean-m4/DegreeSensitivity/BranchBUniqueSpectrumAndConvolution.lean`, `SingleNegativeTriangleComplex.lean`, `Orbit41HighWalshNoLift.lean`
  - `lean-m4/Challenge.lean`, `Solution.lean`, `DegreeSensitivity.lean`, `comparator.json`
  - `work/tier12-lean/mlda_3kernel_tier12.log` (`TIER12_3KERNEL_ALL_50_PASSED`, `con-ron` `26,070` decls)
- **Tier-12 Discovery & Cover Artifacts**:
  - `work/tier12-discovery/tier12_sntc_and_branchB.json`, `tier12_convolution_and_sntc.json`, `tier12_sntc_existence.json`, `tier12_sntc_resolved9.json`, `tier12_branchB_kill_probe.json`
  - `work/tier12-branchB-cover/cover_5x6_4x2_sum38.opb`, `cover_5x7_3_sum38.opb`, `cover_5x8_sum40.opb`
- **Tier-12 Report, Generators & Tests**: `outputs/tier12-branchB-sntc-and-orbit41-report.md`, `experiments/gen_orbit41_high_walsh_m4_lean.py`, `experiments/gen_paperB_appD_d12_weights.py`, `tests/test_tier12_branchB_sntc_and_orbit41.py`, `docs/paper-to-lean-correspondence.md`.

---

## 3. Immediate Next Actions (Tier-13 Research Agenda)
1. **Track A ($B_5 \in \{13, 14\}$ — Primary Focus)**:
   - **Branch B (`S_2 = 90`, Unique FAC Spectrum `(0, 0, 8)`)**: Couple the **$\ge 47$ SNTCs ($\chi \in \{1, 2\}$)** with the **Weight-10 Hitting-Set Intersecting Corollary** (`fourier_booleanity_convolution_exact_and_mod2_parity`), the exact 10-element / 4-element degree-1 split, and the 2-adic boundary $\partial_4 C_5^{\mathrm{odd}} = 0$ (`|C_5^odd| = 122`) to either derive a global structural obstruction killing Branch~(B) or construct a witness.
   - **Branch A (`S_2 = 90`)**: Execute exact relative-embedding + local-Parseval-energy ($E_{ij} + E_{ik} - E_{ijk} \le E_i - p_i^2$) and weight-10 Fourier convolution pruning on the 51 link-compatible intersecting clean-pair manifold types.
   - **`S_2 = 91`**: Combine our complete $R_{ij} = 2$ local complex theory (no-$(+2)$ + SNTC $\chi \in \{1, 2\}$ + deg-3 $\chi = 2$) with $2N_0 + N_2 \ge 42$ and weight-10 convolution to constrain the $N_0 = 0$ star regime.
2. **Track B (Secondary Focus)**:
   - Constructive search on genuine multi-block ($3+$ blocks) and non-symmetric outer functions ($D \in \{7, 9, 10, 11\}$) or direct $(14, 5)$ / $(19, 6)$ structured witnesses.
   - Optional: formalize the remaining 74 cubic-$\Delta$ PB cases (or replace them by a compact structural argument) to achieve a 100% `M4` closure of the entire registered two-block catalog.
