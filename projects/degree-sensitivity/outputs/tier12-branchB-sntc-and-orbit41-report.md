# Project A — DegreeSensitivity: Tier-12 Autonomous Research Delivery Report

- **Date**: 2026-12-12
- **Stage**: Tier-12 Complete — **50 / 50 Exported Lean 4 Theorems 3-Kernel `M4` Verified** (`Lean v4.35.0-rc2` + `nanoda_bin` + `con-ron` [`26,070` declarations accepted `--verified`])
- **Privacy Boundary**: Strictly private local repository (no public push, no remote sync, no submission)

---

## 1. Executive Summary (`E, M, N` Orthogonal Evidence)

Tier-12 concentrated primary mathematical effort on **Track A ($B_5 \in \{13, 14\}$)** while closing the remaining non-PB formalization gap in **Track B** and making Paper B self-contained for independent mathematical audit:

1. **Track A — Branch~(B) Anomaly-Coverage Irreducibility & FAC-Conditional Unique Spectrum `(0, 0, 8)` (`M4`)**:
   - Proved unconditionally (without assuming Full Anomaly Coverage!) that every anomaly support $P \in \mathcal{A}$ in $S_2 = 90$ Branch~(B) contains a **Private Isolated Pair** $\{i, j\} \subseteq P \cap I$ ($R_{ij} = 2$), immediately eliminating all degree-1 ($n_1 = 0$) and degree-5 $(+2)$ anomalies ($p = 0$) unconditionally, and eliminating $n_3 = 2, q = 6$ via the $C_6$ bipartite perfect-matching pigeonhole argument ($n_3 \le 1, q \ge 7$ unconditionally; `s2_eq_90_branchB_irreducibility_and_unconditional_bounds`).
   - Under explicit Full Anomaly Coverage ($\forall v \in [14],\; R_v \ge 2$), eliminated $n_3 = 1, q = 7$, collapsing Branch~(B) from 5 parameterizations down to the **unique** spectral type $(n_3, p, q) = (0, 0, 8)$ with locked global Fourier distribution (`10*(+1), 4*(+2)` at deg 1; `108*(-1)` at deg 3; `8*(-1), 114*(+1)` at deg 5, $|C_5^{\mathrm{odd}}| = 122$), $N_2^I \ge 47$, and $\ge 10$ isolated coordinates each having $\ge 8$ isolated $R_{ij} = 2$ partners (`s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners`).
2. **Track A — Complete $R_{ij} = 2$ Complex Theory & Original Exhaustion-Free SNTC Topological Collapse (`M4`)**:
   - Formalized the complete local structure of Single-Negative-Triangle Complexes (SNTCs, $z_{T^*} = -1$ on isolated $R_{ij} = 2$ pairs): $t^* \in K$, $|K| = 10 + |Q|$ even, $d_K(k) \in \{3, 6, 7\}$ on $t^*$, $d_K(k) \in \{0, 4, 5\}$ outside $t^*$, active edges outside $t^*$ have degree 2, edges inside $t^*$ have degree $\in \{2, 4\}$, $2v_4 + v_5 + 3u_6 + 2u_7 = 15$, $\chi(K) = 1 + u_3 + E_4$, AND proved **without exhaustive search** that $u_3 \le 1$, $E_4 \le 1$, and $u_3 + E_4 \le 1$, forcing **$\chi(K) \in \{1, 2\}$** and eliminating all $\chi \in \{3, 4\}$ profiles (`isolated_r2_single_negative_triangle_complex_structure`).
   - Formalized the companion degree-$3$ $R_{ij} = 2$ anomaly complex structure (`isolated_r2_deg3_anomaly_complex_structure`): closed $2$-manifold with every active edge of degree 2, even $|K|$, $\chi(K) = 2$, and exact degree identities $(d_K(c), |K|, 2v_4 + v_5) = (3, 7+v_5, 9)$ for $q_c = +1$ (unique stellated-octahedron profile $V=7, F=10$) and $(6, 10+v_5, 12)$ for $q_c = -2$.
3. **Track A — Exact Integer Fourier Booleanity Convolution & Weight-10 Hitting-Set Intersecting Corollary (`M4`)**:
   - Formalized $\sum_{|T|\le 5, |T\triangle U|\le 5} z_T z_{T\triangle U} = 0$, mod-2 unordered-pair parity, and for $|U| = 10$: $\sum_{A \in \binom{U}{5}} z_A z_{U\setminus A} = 0$, even disjoint odd-5 partitions, and the **Hitting-Set Intersecting Corollary** ($z_A \ge 0$ on $\binom{U}{5} \implies \forall A,\; z_A = 0 \lor z_{U\setminus A} = 0$; `fourier_booleanity_convolution_exact_and_mod2_parity`).
4. **Track B — Orbit #41 High-Walsh Farkas Lift Impossibility Upgraded `M2 → M4` & Paper B Appendix D**:
   - Formalized the Orbit #41 High-Walsh Farkas lift impossibility (`8136 > 5080` over $\{0,1\}^{11}$, `4068 > 2540` half-cube) via an 11-stage binary-tree FWHT in Lean 4 (`Orbit41HighWalshNoLift.lean`, `d5_orbit41_unique_delta_no_deg5_boolean_lift`), passing all 3 independent kernels! Only the 74 `VeriPB 3.0.2` cubic-$\Delta$ proofs remain at `M2` across the entire registered two-block catalog.
   - Embedded all 4 exact cleared integer dual weight tables for $D = 12, w = (3^5, 2^9)$ directly into Paper B as **Appendix D** (`paper-B/generated_d12_3x5_2x9_appendix.tex`, with granularity step $g_{a,b} = 2^{6 - m(a,b)}$ verified against `WeightedD12No3x5_2x9.lean`) and clarified "solver-free" accurately ("verification requires no trusted solver judgment; LP/MILP solvers assisted dual discovery").

---

## 2. Three-Kernel Lean 4 `M4` Verification Summary (**50 / 50**)

- **Command**: `wsl -- bash "/mnt/d/AI for Math/projects/degree-sensitivity/work/tier12-lean/run_mlda_lean12.sh"`
- **Log**: `work/tier12-lean/mlda_3kernel_tier12.log`
- **Result**:
  - `lake build Challenge Solution`: `Build completed successfully (2119 jobs)` — zero `sorry` in `Solution.lean`, zero `native_decide`.
  - `#print axioms` on all 50 theorems: strictly `[propext, Classical.choice, Quot.sound]`.
  - Palomar `lake comparator`:
    - `con-ron`: **`accepted 26070 declarations (--verified)`** (`+793` over Tier-11's `25,277`)
    - `nanoda`: **`nanoda kernel accepts the solution`**
    - `Lean 4.35.0-rc2` default kernel: **`Lean default kernel accepts the solution`**
    - Final verdict: **`Your solution is okay!`** / **`TIER12_3KERNEL_ALL_50_PASSED`**.

| # | New Tier-12 Exported Theorem | Module | Track | Evidence |
| :-: | :--- | :--- | :---: | :---: |
| 45 | `s2_eq_90_branchB_irreducibility_and_unconditional_bounds` | `BranchBUniqueSpectrumAndConvolution.lean` | A | `M4` |
| 46 | `s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners` | `BranchBUniqueSpectrumAndConvolution.lean` | A | `M4` |
| 47 | `fourier_booleanity_convolution_exact_and_mod2_parity` | `BranchBUniqueSpectrumAndConvolution.lean` | A | `M4` |
| 48 | `isolated_r2_single_negative_triangle_complex_structure` | `SingleNegativeTriangleComplex.lean` | A | `M4` |
| 49 | `isolated_r2_deg3_anomaly_complex_structure` | `SingleNegativeTriangleComplex.lean` | A | `M4` |
| 50 | `d5_orbit41_unique_delta_no_deg5_boolean_lift` | `Orbit41HighWalshNoLift.lean` | B | `M4` |

---

## 3. Preserved Negative Results & Strict Epistemic Boundaries

- **Abstract Branch~(B) Covering Models Are SAT (`M2` Negative Finding)**: Exact PB solving (`RoundingSat`) on `work/tier12-branchB-cover/cover_5x6_4x2_sum38.opb`, `cover_5x7_3_sum38.opb`, and `cover_5x8_sum40.opb` confirmed that abstract 8-block covering hypergraphs exist; eliminating Branch~(B) requires coupling the unique $(0,0,8)$ spectrum with SNTC topology, $\partial_4 C_5^{\mathrm{odd}} = 0$, and Fourier Booleanity convolution.
- **Local SNTC Realizations Exist on $\chi \in \{1, 2\}$**: Exhaustive local searches (`work/tier12-discovery/tier12_sntc_existence.json`) found valid 12-vertex SNTC realizations at $\chi \in \{1, 2\}$ (while our new `M4` collapse theorem proves zero realizations exist at $\chi \in \{3, 4\}$), showing local single-pair topology alone cannot kill Branch~(B).
- **Retained Epistemic Boundaries**:
  - `B_5 ∈ {13, 14}` remains **OPEN** (specifically the FAC regime $\forall i : R_i \ge 2$ on $S_2 \in \{90, 91\}$).
  - Global optimality of Kushilevitz's exponent $\log_3 6$ remains **OPEN**.
  - FAC remains an explicit hypothesis in `s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners`; the `746` Track A `VeriPB` proofs and `74` Track B $D=5$ cubic-$\Delta$ `VeriPB` proofs remain `M2` (OPB-to-Lean semantic bridge not yet formalized); the `2,183` three-block configs remain `M1`-screened.

---

## 4. Revised Companion Manuscripts (`tectonic` on MLDA, Zero `xdvipdfmx` Warnings)

- **Paper A (`paper-A/main.pdf`)**: **22 pages** (`272,787` bytes), **29** exported `M4` theorems (`50` total), `con-ron` `26,070` declarations, Theorems `thm:branchB-irreducibility`, `thm:sntc-collapse`, `thm:deg3-r2-complex`, and `thm:fourier-conv` integrated with complete proofs.
- **Paper B (`paper-B/main.pdf`)**: **19 pages** (`241,294` bytes), **21** exported `M4` theorems (`50` total), `con-ron` `26,070` declarations, Orbit #41 upgraded `M2 → M4`, Appendix D (`app:d12-3x5-2x9`) added with all 4 exact cleared integer dual weight tables for $D = 12, w = (3^5, 2^9)$, and accurate solver-free verification wording.
- **Compile Log**: `work/tier12-papers/compile_papers_tier12.log` (`TIER12_BOTH_PAPERS_COMPILED_AND_FETCHED`, zero `xdvipdfmx` warnings).
