# Project A — DegreeSensitivity: Tier-9 Research Delivery Report

- **Date**: 2026-12-11
- **Baseline Commit**: `5d7a4805a136ba54e8bba249835b3d4ce7414916` (Tier-8: 26 `M4` theorems, 50/50 tests)
- **Privacy Boundary**: Strictly private local repository (no public push, no remote sync, no submission)
- **Compute Used**: MLDA (`gpu51` — Lean 4.35 + Palomar 3-kernel verification, `RoundingSat` + `VeriPB 3.0.2`, Tectonic LaTeX PDF compilation) + Local Windows/WSL2 (Python arbitrary-precision integer/Fraction verification, `HiGHS` LP/MILP, `pytest`, `ruff`, `ewk`)

---

## 1. Executive Summary (`E / M / N` Orthogonal Verification Matrix)

Tier-9 converged both research tracks onto compact, formally verified mathematical structures, promoting **+6 new theorems to end-to-end 3-kernel Lean 4 `M4`** (**26 → 32 exported theorems**, `con-ron` **24,316 declarations** `--verified`, `nanoda`, and Lean `v4.35.0-rc2`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), collapsing Track B's master problem `D = 8, w = (2^8, 1^5)` to **2 profiles / 3 branches**, establishing a sharp **negative combinatorial boundary** on Track A Branch B, and closing all P0/P1 manuscript audit findings in both Paper A and Paper B.

| Result / Deliverable | E (Eng.) | M (Math.) | N (Novelty / Status) | Primary Verification Evidence |
| :--- | :---: | :---: | :--- | :--- |
| **General Support-Extension Fourier Granularity** ($2^{n+1-m(T)} \mid \sum h\chi_T$) | E3 | **`M4`** | Candidate original unification | `SupportExtensionAndD8Reduction.lean` (`support_extension_fourier_granularity`), 3-kernel passed |
| **`D = 8, w = (2^8, 1^5)` Forced Bi-Graded Layer Bounds** ($S_2(F_0)\ge 26$, $S_{1,1}\ge 34$) | E3 | **`M4`** | Promoted `M2 → M4` | `SupportExtensionAndD8Reduction.lean` (`d8_2x8_1x5_forced_layer_bounds`), 3-kernel passed |
| **`D = 8, w = (2^8, 1^5)` Three-Profile Reduction** ($S_2(F_0) = 28$, $\{P_1, P_2, P_3\}$, $P_3$ Branch E only) | E3 | **`M4`** | Candidate original structural reduction | `SupportExtensionAndD8Reduction.lean` (`d8_2x8_1x5_three_profile_reduction`), 33 compact integer Farkas certs (`max |v| = 507`), 3-kernel passed |
| **`P1` (`R = 2`) Exact 8-Cube Exclusion** (`742` vars, `631` constraints) | E3 | **`M2`** | Certified exclusion (semantic bridge open) | `work/tier9-d8/p1_exact_r2.vpb.log` (`s VERIFIED UNSATISFIABLE` via `VeriPB 3.0.2`) |
| **`P3` (`R = 16`) Explicit 8-Var Degree-4 Witness $F_0^*$ & Antipodal Slice $F_1$** | E3 | **`M2`** | Constructive 8-cube witness (5-light-var extension OPEN) | `work/tier9-d8/tier9_d8_slice_profile_and_p123_audit.json`, `tier9_p3_witness_extension.json` (exact FWHT verified) |
| **`S_2 = 90` Intersecting Clean-Pair Dichotomy** (Branch A vs Branch B + Full-Coverage corollary) | E3 | **`M4`** | Candidate original Track A reduction | `MultiPairCleanRigidity.lean` (`s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies`), 3-kernel passed |
| **Intersecting Clean-Pair Link Compatibility** ($\operatorname{link}_{K_{ij}}(k) = \operatorname{link}_{K_{ik}}(j) \in \{\varnothing, C_4, C_5\}$) | E3 | **`M4`** | Candidate original topological coupling | `MultiPairCleanRigidity.lean` (`intersecting_clean_pair_link_compatibility`), 3-kernel passed |
| **`S_2 = 91` Low-Anomaly Pair Count Bounds** ($2N_0 + N_2 \ge 42$, $N_0 + N_2 \ge 21$, degree bounds) | E3 | **`M4`** | Candidate original Track A bound | `MultiPairCleanRigidity.lean` (`s2_eq_91_low_anomaly_pair_count`), 3-kernel passed |
| **Track A Branch B Abstract Covering Hypergraph SAT Finding** (`(5^8)` & `[4,4,5^6]`) | E3 | **`M2`** | Important negative structural finding | `work/tier9-trackA/tier9_trackA_branchB_mlda_summary.json` (`RoundingSat` SAT) |
| **Paper A & Paper B Revisions + PDF Compilation** | E3 | Draft | Private working manuscripts (no peer review claimed) | `paper-A/main.pdf` (203 KiB), `paper-B/main.pdf` (211 KiB) |
| **$B_5 \in \{13, 14\}$**, **`D = 8, w = (2^8, 1^5)` (`P2`, `P3` Branch E)**, **Kushilevitz $\log_3 6$** | — | **OPEN** | Explicitly open; no breakthrough or optimality claimed | — |

---

## 2. Track B (`D = 8, w = (2^8, 1^5)`) — Complete Structural Reduction & 8-Cube Attack

### 2.1 End-to-End 3-Kernel `M4` Proof of `30 → 28 → 19 → 3` (`S_2(F_0) = 28`)
1. **Independent Audit & Compact Certificate Compression**: Independently reproduced the `30 → 28 → 19 → 3` base-slice reduction and all 33/38 exact integer Farkas exclusions (`experiments/audit_tier9_d8_slice_profiles_and_p123.py`). Using `work/tier9-d8/extract_lean_d8_duals.py`, compressed all 33 integer Farkas duals to `max |v_i| = 507` with **`lam = 0` everywhere** (showing $S_{1,1} \ge 34$ is not even needed for any of the 33 exclusions!).
2. **Zero-Enumeration Lean 4 Formalization**: Discovered that 4 universal linear Parseval tangents (combined with the 9 box bounds $0 \le S_k \le \binom{8}{k}$) characterize all Parseval-valid 8-variable degree-$\le 4$ slices identically across $M_4 \in \{-22, \dots, -12\}$ (`0` false positives!). Consequently, `lean-m4/DegreeSensitivity/SupportExtensionAndD8Reduction.lean` (5,023 lines, generated from `work/tier9-d8/build_lean_d8_module.py`) proves end-to-end — with **zero profile-catalog enumeration, zero `native_decide`, zero `sorry`** — that:
   - $S_2(F_0) = 28$ (empty heavy-slice defect graph on all 8 heavy variables),
   - $(S_0(F_0), \dots, S_8(F_0)) \in \{P_1, P_2, P_3\}$, and
   - in case $P_3$, Branch N is refuted so $\exists k \in \operatorname{Fin} 5 : F(0, \mathbf{1}^5 \oplus e_k) = \mathrm{true}$ (forcing lossless light-only evenization).
3. **Support-Extension Fourier Granularity (`M4`)**: Formalized the general theorem `support_extension_fourier_granularity` for arbitrary $(n, D, m, w)$. On $D = 8, w = (2^8, 1^5)$, this yields sharper steps `4, 4, 4, 8, 16` by heavy order $a \in \{0,\dots,4\}$ (improving `a = 0, 1, 2` from `2, 2, 4` to `4, 4, 4`) and tightens the global granular Parseval LP ratios to `69.71%` (unrestricted), `71.45%` (Branch E), and `72.19%` (Branch N).

### 2.2 Exact 8-Cube Attack on $P_1, P_2, P_3$ (`M2` / Open Frontier)
- **`P1` (`R = 2`) Certified UNSAT (`M2`)**: Pure-integer unary-thermometer OPB `work/tier9-d8/p1_exact_r2.opb` (`742` binary variables, `631` constraints) was solved and independently proof-checked on MLDA by `RoundingSat + VeriPB 3.0.2` (`work/tier9-d8/p1_exact_r2.vpb.log`: `s VERIFIED UNSATISFIABLE`, proof archived in `p1_exact_r2.pbp.gz`). This eliminates BOTH `P1 Branch E` and `P1 Branch N`, leaving at most **3 branches across 2 profiles**: `P2 [E, N]` and `P3 [E]`.
- **`P3` (`R = 16`, Branch E) Constructive 8-Cube Witness $F_0^*$**: Found and exact-FWHT verified an explicit 8-variable degree-4 Boolean function $F_0^*$ realizing $P_3 = (0, 8, 28, 35, 21, 14, 14, 7, 1)$ (`work/tier9-d8/tier9_d8_slice_profile_and_p123_audit.json`). Moreover, its antipodal slice $F_1(x) := F_0^*(\mathbf{1}^8 - x)$ satisfies $F_1(0) = 1$, $S(F_1) = (1, 7, 14, 14, 21, 35, 28, 8, 0)$, $\deg(F_1 - F_0^*) \le 3$, and $S_1(F_1) = 7$ (`work/tier9-d8/tier9_p3_witness_extension.json`). Full 5-light-variable Branch E extension remains OPEN.
- **`P2` (`R = 6`, Branches E & N)**: `p2_exact_r6.opb` (`1066` vars, `955` constraints) timed out at 180s on MLDA `RoundingSat` — remains OPEN.

---

## 3. Track A ($B_5 \in \{13, 14\}$) — Multi-Pair Clean Rigidity (`M4`) & Branch B Boundary

1. **Three New 3-Kernel `M4` Theorems (`MultiPairCleanRigidity.lean`)**:
   - `s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies`: Unconditional $S_2 = 90$ dichotomy separating **Branch A** (intersecting clean pairs $R_{ij} = R_{ik} = 0$ on isolated vertices $I$) from **Branch B** ($|\mathcal{A}| = 8, r_T = 2, \sum |T \cap I| \ge 36, 2n_1 + n_3 \le 2$), plus the conditional Full-Anomaly-Coverage strengthening ($n_1 = 0, n_3 \le 1, n_5 \ge 7$).
   - `intersecting_clean_pair_link_compatibility`: Exact link equality $\operatorname{link}_{K_{ij}}(k) = \operatorname{link}_{K_{ik}}(j)$ with $|E| \in \{0, 4, 5\}$ and every vertex degree $\in \{0, 2\}$ ($\varnothing, C_4, C_5$), restricting the 7 closed 2-manifolds to `{empty: 15, C4: 15, C5: 21}` unordered pairs (`work/tier9-trackA/tier9_trackA_multipair_audit.json`).
   - `s2_eq_91_low_anomaly_pair_count`: Unconditional $2N_0 + N_2 \ge 42$, $N_0 + N_2 \ge 21$, $\exists$ coordinate with $\ge 3$ low-anomaly partners, and $N_0 = 0 \implies \exists$ coordinate with $\ge 6$ $R_{ij} = 2$ partners.
2. **Important Negative Combinatorial Finding on Branch B**: Exact `RoundingSat` PB solving (`experiments/export_tier9_branchB_opb.py`, `work/tier9-trackA/tier9_trackA_branchB_mlda_summary.json`) proved that BOTH unconditional `(5^8)` and conditional full-anomaly-coverage `cond_n3eq0_D_sep_44555555` (`[4,4,5,5,5,5,5,5]` on $I$) are **SATISFIABLE** as abstract covering hypergraphs. Therefore, eliminating Branch B requires $2$-adic Fourier parity ($\partial_4 C = 0$), not block-size covering combinatorics alone.

---

## 4. Three-Kernel Verification, Manuscript Revisions, and Engineering Quality

- **Lean 4 3-Kernel Verification (`work/tier9-lean/mlda_3kernel_tier9.log`)**:
  - **32 / 32 exported theorems** in `lean-m4/Challenge.lean`, `Solution.lean`, `comparator.json`.
  - **`con-ron`**: `accepted 24316 declarations (--verified)` → `con-ron kernel accepts the solution`.
  - **`nanoda`**: `nanoda kernel accepts the solution`.
  - **Lean `v4.35.0-rc2` default kernel**: `Lean default kernel accepts the solution` → `Your solution is okay!` (`TIER9_3KERNEL_ALL_32_PASSED`).
  - **Axiom Audit**: Every theorem depends solely on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).
- **Paper A & Paper B Revisions (All Tier-8 P0/P1 Audit Items Closed)**:
  - `paper-A/main.pdf` (203 KiB): Revised Remark 5.3 (exploratory `M1` scope on 7 selected orbits), expanded Forced Antipode §2 proof outline, added §5.1 Multi-Pair Clean Rigidity (Theorems 5.3–5.5 + Branch B negative remark), updated Appendix B to 32 theorems / `con-ron` 24,316 decls.
  - `paper-B/main.pdf` (211 KiB): Added Support-Extension Fourier Granularity (`M4`), added explicit `20 + 19` cleared integer dual weight table for `D=12, w=(3^6, 2^7)` in Appendix C, qualified finite two-block catalog & added explicit disclaimer that finite exclusions do not prove $\log_3 6$ optimal, added §7.1 `D = 8, w = (2^8, 1^5)` Three-Profile Reduction (`M4`) + `P1` VeriPB UNSAT (`M2`) + `P3` witness $F_0^*$, regenerated `generated_landscape_table.tex`, updated Appendix A to 32 theorems / `con-ron` 24,316 decls.

---

## 5. Recommended Tier-10 Priorities

1. **Track B (`D = 8, w = (2^8, 1^5)`) — Final 2-Profile Attack**:
   - Symmetry-break & anomaly-pattern-split `P2` (`R = 6`) on $\{0,1\}^8$ to certify UNSAT (`VeriPB`) or locate a witness.
   - Launch a dual constructive + obstruction attack on `P3` Branch E (only 16 distinct slices $|y| \in \{0, 1, 2\}$ with shared $M_4 = -14$ and verified base witness $F_0^*$): either construct a Kushilevitz-breaking $(2^8, 1^5)$ function ($\alpha^* \approx 1.632469$) or derive a multi-slice obstruction closing Track B's entire registered two-block catalog.
2. **Track A (`S_2 = 90` & `S_2 = 91`)**:
   - Branch A: Couple link-compatible intersecting manifold pairs $(K_{ij}, K_{ik})$ across the 51 compatible pairs (`15 + 15 + 21`).
   - Branch B: Combine the 8 minimal anomalies (`n_1 = 0, n_3 ≤ 1, n_5 ≥ 7`) with $2$-adic boundary parity ($\partial_4 C = 0$).
3. **Selective `M2 → M4` Promotion**: Internalize `P1` (`R = 2`) and Orbit #41 High-Walsh Farkas (`nnz = 336`) in Lean 4 where clean and compact.
