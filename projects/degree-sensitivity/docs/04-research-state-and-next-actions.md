# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-11 (Tier-9 Complete — **All 32 Exported Lean 4 Theorems 3-Kernel `M4` Verified** [`con-ron` 24,316 decls + `nanoda` + Lean 4.35], **End-to-End `M4` `D = 8, w = (2^8, 1^5)` Three-Profile Reduction [$S_2(F_0) = 28$]** + `P1` `VeriPB 3.0.2` UNSAT (`M2`) + `P3` Explicit 8-Var Witness $F_0^*$, **General Support-Extension Fourier Granularity (`M4`)**, **Track A Multi-Pair Clean Rigidity Suite (`M4`)** & Branch B Abstract Covering SAT Finding, Paper A & Paper B Revised & Recompiled)
- **Active Stage**: Tier-9 Complete (`TIER9_3KERNEL_ALL_32_PASSED`), Ready for Tier-10 Attack on Final 2-Profile `D = 8, w = (2^8, 1^5)` Frontier (`P2` 8-cube + `P3` Branch E 5-light-var extension) & Track A Multi-Pair Coupling (`S_2 = 90` Branch A/B + `S_2 = 91`)
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`) — **32 / 32 `M4` Theorems**
All **32** exported theorems in `lean-m4/Challenge.lean` & `Solution.lean` pass independent 3-kernel verification (`con-ron` [24,316 decls `--verified`] + `nanoda` + `Lean v4.35.0-rc2` via Palomar `lake comparator`), with zero `sorry`, zero `native_decide`, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]` (`work/tier9-lean/mlda_3kernel_tier9.log`, `TIER9_3KERNEL_ALL_32_PASSED`):
- **Tier-1–8 Core Suite (26 theorems)**: Unconditional $(14, 5)$ Self-Dualization Reduction (`ForcedAntipode`, `AntipodalSpectralRigidity`, `KasamiTokuraRM`, `ConstantWeightAffine`, `P19Elimination`), Clean Pair Rigidity (`CleanPairRigidity`), Heterogeneous Recursive Separation & No-Go (`WeightedNoGoAndRecursive`, `WeightedGranularNoGo`, `WeightedSelfDualAndNAE`, `WeightedEvenizationAndD6NoGo`, `WeightedD12FarkasNoGo`).
- **Tier-9 New `M4` Theorems (+6 theorems)**:
  27. `s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies` (`MultiPairCleanRigidity.lean`): Unconditional $S_2 = 90$ dichotomy — either **Branch A** (3 distinct isolated coords $i,j,k \in I$ with $R_{ij} = R_{ik} = 0$) or **Branch B** ($|\mathcal{A}|=8, r_T=2, \sum|T\cap I|\ge 36, 2n_1+n_3\le 2$), plus conditional Full-Anomaly-Coverage corollary ($n_1=0, n_3\le 1, n_5\ge 7$).
  28. `intersecting_clean_pair_link_compatibility` (`MultiPairCleanRigidity.lean`): For intersecting clean pairs $(i,j),(i,k)$, exact link equality $\operatorname{link}_{K_{ij}}(k) = \operatorname{link}_{K_{ik}}(j)$, $|E| \in \{0,4,5\}$, every vertex degree $\in \{0,2\}$ ($\varnothing, C_4, C_5$).
  29. `s2_eq_91_low_anomaly_pair_count` (`MultiPairCleanRigidity.lean`): Unconditional $2N_0 + N_2 \ge 42$, $N_0 + N_2 \ge 21$, $\exists$ coord with $\ge 3$ low-anomaly partners, and $N_0=0 \implies \exists$ coord with $\ge 6$ $R_{ij}=2$ partners.
  30. `support_extension_fourier_granularity` (`SupportExtensionAndD8Reduction.lean`): General Support-Extension Fourier Granularity $2^{n+1-m(T)} \mid \sum_x h(x)\chi_T(x)$ for arbitrary $n, D, m$, weights $w : \operatorname{Fin} n \to \mathbb{N}$, and real weighted-degree-$\le D$ polynomial $P$.
  31. `d8_2x8_1x5_forced_layer_bounds` (`SupportExtensionAndD8Reduction.lean`): End-to-end 17-weight bi-graded Krawtchouk–Farkas bounds $S_2(F_0) \ge 26$ and $\sum_{i,j} F(e_i, e_j) \ge 34$ for $D = 8, w = (2^8, 1^5)$.
  32. `d8_2x8_1x5_three_profile_reduction` (`SupportExtensionAndD8Reduction.lean`): End-to-end zero-enumeration proof (using 33 compact integer Farkas certificates, `max |v| = 507`, plus 4 universal Parseval tangents + light-only evenization) establishing **$S_2(F_0) = 28$**, base slice $\in \{P_1, P_2, P_3\}$, and $P_3$ forces a light-evenization coordinate (Branch E only).

### B. Track B Master Target (`D = 8, w = (2^8, 1^5)`) — Collapsed from 30 → 28 → 19 → 3 (`M4`) → **2 Profiles / 3 Branches (`M2`)**
- **Exact 8-Cube Certification (`work/tier9-d8/`)**:
  - **`P1` (`R = 2`)**: Pure-integer unary-thermometer OPB `p1_exact_r2.opb` (`742` vars, `631` constraints) certified **UNSATISFIABLE** on MLDA by `RoundingSat + VeriPB 3.0.2` (`p1_exact_r2.vpb.log`: `s VERIFIED UNSATISFIABLE`, evidence level **`M2`** pending Lean semantic bridging). Eliminates BOTH `P1 Branch E` and `P1 Branch N`!
  - **`P3` (`R = 16`, Branch E only)**: Explicit 8-variable degree-4 Boolean witness $F_0^*$ constructed & exact-FWHT verified (`tier9_d8_slice_profile_and_p123_audit.json`), with antipodal cubic-difference slice $F_1(x) = F_0^*(\mathbf{1}^8 - x)$ satisfying $F_1(0)=1$, $\deg(F_1-F_0^*)\le 3$, $S_1(F_1)=7$ (`tier9_p3_witness_extension.json`). Full 5-light-variable Branch E extension remains **OPEN** (genuine constructive breakthrough candidate OR target for multi-slice refutation!).
  - **`P2` (`R = 6`, Branches E & N)**: `p2_exact_r6.opb` (`1066` vars, `955` constraints) timed out at 180s on MLDA `RoundingSat` — **OPEN**.
- **Support-Extension LP Check**: Steps `4, 4, 4, 8, 16` give `69.71% / 71.45% / 72.19%` on `(2^8, 1^5)` (below 100%, confirming single-step global energy alone does not refute `(2^8, 1^5)`).

### C. Track A ($B_5 \in \{13, 14\}$ — OPEN) Multi-Pair Rigidity & Branch B Negative Finding
- **Branch A (`S_2 = 90`)**: Link compatibility $\operatorname{link}_{K_{ij}}(k) = \operatorname{link}_{K_{ik}}(j) \in \{\varnothing, C_4, C_5\}$ restricts the 7 closed 2-manifolds to `{empty: 15, C4: 15, C5: 21}` unordered pairs (`work/tier9-trackA/tier9_trackA_multipair_audit.json`).
- **Branch B (`S_2 = 90`, Negative Combinatorial Finding)**: Both unconditional `(5^8)` and conditional full-anomaly-coverage `cond_n3eq0_D_sep_44555555` (`[4,4,5^6]`) are **SATISFIABLE** as abstract covering hypergraphs on $I$ (`work/tier9-trackA/tier9_trackA_branchB_mlda_summary.json`), proving Branch B cannot be ruled out by block-size covering combinatorics alone and requires $2$-adic Fourier parity ($\partial_4 C = 0$).

### D. Manuscripts Revised & Recompiled
- **Paper A (`paper-A/main.pdf`, 203 KiB)**: Revised Remark 5.3 (exploratory `M1` scope on 7 selected orbits, no overclaim), expanded Forced Antipode §2 proof outline, added §5.1 Multi-Pair Clean Rigidity & Link Compatibility (Theorems 5.3–5.5 + Branch B negative remark), updated Appendix B to **32 theorems / `con-ron` 24,316 declarations**.
- **Paper B (`paper-B/main.pdf`, 211 KiB)**: Added Support-Extension Fourier Granularity (`M4`), added explicit `20 + 19` integer weight table for `D=12, w=(3^6, 2^7)` in Appendix C, qualified finite two-block catalog & added explicit disclaimer that finite exclusions do not prove $\log_3 6$ optimal, added §7.1 `D = 8, w = (2^8, 1^5)` Three-Profile Reduction (`M4`) + `P1` VeriPB UNSAT (`M2`) + `P3` witness $F_0^*$, regenerated `generated_landscape_table.tex`, updated Appendix A to **32 theorems / `con-ron` 24,316 declarations**.

---

## 2. Recovery Points & Key Files
- **Compiled Split Manuscripts**: `paper-A/main.tex` & `main.pdf`; `paper-B/main.tex`, `generated_landscape_table.tex` & `main.pdf`.
- **Lean 4 32-Theorem Suite & MLDA 3-Kernel Log**:
  - `lean-m4/` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `DegreeSensitivity/MultiPairCleanRigidity.lean`, `DegreeSensitivity/SupportExtensionAndD8Reduction.lean`)
  - `work/tier9-lean/mlda_3kernel_tier9.log` (`TIER9_3KERNEL_ALL_32_PASSED`, `con-ron` 24,316 decls)
- **Tier-9 Audits & Exact Certificates**:
  - `work/tier9-d8/tier9_d8_slice_profile_and_p123_audit.json`, `tier9_d8_compact_farkas_33.json`, `tier9_p3_witness_extension.json`, `p1_exact_r2.opb`, `p1_exact_r2.vpb.log`, `p1_exact_r2.pbp.gz`, `build_lean_d8_module.py`
  - `work/tier9-trackA/tier9_trackA_multipair_audit.json`, `tier9_trackA_branchB_exact.json`, `tier9_trackA_branchB_mlda_summary.json`
- **Tier-9 Report & Tests**: `outputs/tier9-d8-and-multipair-report.md`, `tests/test_tier9_d8_multipair_and_m4.py`, `docs/paper-to-lean-correspondence.md`.

---

## 3. Immediate Next Actions (Tier-10 Research Agenda)
1. **Track B Master Target (`D = 8, w = (2^8, 1^5)` — Only `P2 [E,N]` & `P3 [E]` Left!)**:
   - **Attack `P2` (`R = 6`) on $\{0,1\}^8$**: Symmetry-breaking + anomaly-pattern case-splitting on `p2_exact_r6.opb` (just like `D = 5` `R_\Delta \le 6`!) on MLDA/ROSE Cluster to certify `P2` UNSAT (`VeriPB`) or find an 8-cube witness.
   - **Attack `P3` Branch E (Constructive + Refutation Dual Track)**: Since $F_0^*$ exists on $\{0,1\}^8$ and $F_1(x) = F_0^*(\mathbf{1}^8 - x)$ is already cubic-difference compatible, test whether a full 5-light-variable light-evenized function ($F_y$ for $|y| \in \{0, 1, 2\}$, only 16 distinct slices!) exists via SAT/PB/GPU-RRR (potential Kushilevitz breakthrough $\alpha^* \approx 1.632469 > 1.630930$!) OR derive a 2nd-order slice-coupling obstruction (exact $z$-level Parseval + shared $M_4 = -14$ across 16 slices) to close Track B's entire registered two-block catalog!
2. **Track A (`S_2 = 90` Branch A/B & `S_2 = 91`)**:
   - **Branch A**: Couple intersecting link-compatible manifolds $(K_{ij}, K_{ik})$ across the 51 compatible pairs (`15 + 15 + 21`) with shared 5-tuples $z_{\{i,j,k,a,b\}}$ and 4-variable Euler derivative locks.
   - **Branch B**: Combine the 8-block covering hypergraph structure (`n_1 = 0, n_3 ≤ 1, n_5 ≥ 7`) with $2$-adic boundary parity ($\partial_4 C = 0$ on the 8 minimal anomalies!) to test whether Branch B collapses algebraically without massive search.
3. **Selective `M2 → M4` Promotion**: Internalize `P1` (`R = 2`, 8-cube) and Orbit #41 High-Walsh Farkas (`nnz = 336`, `2558 > 2376`) directly in Lean 4 to further reduce `M2` dependencies.
