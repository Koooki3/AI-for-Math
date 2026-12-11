# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-11 (Tier-10 Complete — **All 36 Exported Lean 4 Theorems 3-Kernel `M4` Verified** [`con-ron` 24,603 decls + `nanoda` + Lean 4.35], **100% Solver-Free End-to-End `M4` Closure of `D = 8, w = (2^8, 1^k)` ($\forall k \ge 5$)** via Two 3-Line 7-Subcube Mod-3 Obstructions + Quadratic $M_3$ Forcing, **Closing the Entire Registered Finite Two-Block Weighted Catalog**, plus Track A Multi-Pair Relative-Embedding Audit, Full-Odd-Spectrum Branch B Accounting & Isolated $R_{ij} = 2$ No-$(+2)$ Topological Obstruction, Paper A & Paper B Revised & Recompiled)
- **Active Stage**: Tier-10 Complete (`TIER10_3KERNEL_ALL_36_PASSED`), Ready for Tier-11 Focused Attack on Track A ($B_5 \in \{13, 14\}$: $S_2 = 90$ Branch A/B & $S_2 = 91$, plus formalizing the new $R_{ij} = 2$ no-$(+2)$ obstruction) and Beyond-Two-Block / Higher-Degree Track B Exploration
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`) — **36 / 36 `M4` Theorems**
All **36** exported theorems in `lean-m4/Challenge.lean` & `Solution.lean` pass independent 3-kernel verification (`con-ron` [24,603 decls `--verified`] + `nanoda` + `Lean v4.35.0-rc2` via Palomar `lake comparator`), with zero `sorry`, zero `native_decide`, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]` (`work/tier10-lean/mlda_3kernel_tier10.log`, `TIER10_3KERNEL_ALL_36_PASSED`):
- **Tier-1–9 Core Suite (32 theorems)**: Unconditional $(14, 5)$ Self-Dualization Reduction, Clean Pair & Multi-Pair Rigidity (`CleanPairRigidity`, `MultiPairCleanRigidity`), Heterogeneous Recursive Separation, Support-Extension Fourier Granularity, `D=6 (2^3,1^{10})`, `D=5 (2,1^{11})` NAE₃ Rigidity, `D=6 (3,1^{13})`, `D=12 (3^6,2^7)`, and `D=8 (2^8,1^5)` Three-Profile Reduction.
- **Tier-10 New `M4` Theorems (+4 theorems in `DegreeSensitivity/D8UnifiedClosure.lean`, 100% Solver-Free!)**:
  33. `no_deg4_dim8_u_slice`: No degree-$\le 4$ Boolean function on $\{0,1\}^8$ satisfies $S_1 = 8, S_4 = 1$ (3-line proof: restrict $x_i = 0$ for $i \in \operatorname{supp}(x^*)$ and complement $\implies S_7(f_7) \equiv 35 \equiv 2 \pmod 3$, contradicting $S_7 \in \{0, 1\}$). Completely supersedes `u_exact_full.pbp` (`65,087` VeriPB lines)!
  34. `no_deg4_dim8_p1_slice`: No degree-$\le 4$ Boolean function on $\{0,1\}^8$ satisfies $S_0 = 0, S_1 = 8, S_2 = 28, S_5 \in \{1, 2\}$ (3-line proof: for every $i \in [8]$, $S_5(g|_{x_i=0}) \equiv 105 \equiv 0 \pmod 3$ and $\le 2 \implies S_5(g|_{x_i=0}) = 0 \implies 3 S_5(g) = 0$, contradicting $S_5 \ge 1$). Completely supersedes `p1_exact_r2.pbp` (`287,642` VeriPB lines)!
  35. `d8_2x8_1x5_p2_p3_forces_u_slice`: Exact quadratic $M_3$ identity $M_3(\mathbf{1}^5) = 6 M_3(0) - 3 \sum_{|y|=1} M_3(y) + \sum_{|y|=2} M_3(y)$ (from $K_3^5 + 2 K_4^5 + 4 K_5^5$) + `ValidSlice8` at $M_4 = -14$ ($20 \le M_3 \le 36$, $M_0 = 1 \implies M_3 \le 25$, unique $U$ at $M_3 = 25$, unique $V$ at $M_3 = 20$) forces $\ge 3$ unit slices $= U$ in $P_2$ and all $5$ unit slices $= U$ in $P_3$.
  36. **`weighted_d8_no_2_8_1_k_poly`**: End-to-end unconditional `M4` closure: for **every** $k \ge 5$, no normalized, origin-sensitive Boolean function on $\{0,1\}^{8+k}$ has weighted degree $\le 8$ under $w = (2^8, 1^k)$.

### B. Track B Status — Registered Finite Two-Block Weighted Catalog CLOSED (Global $\log_3 6$ Optimality Remains OPEN!)
- Every candidate in our registered finite two-block weighted catalog is now eliminated:
  - `M4` (3-kernel Lean 4, solver-free): `D=8 (2^9,1^k)`, `D=12 (3^9,1^k)`, `D=6 (2^3,1^{10})`, `D=6 (3^1,1^{13})`, `D=12 (3^6,2^7)`, and now **`D=8 (2^8,1^k)` for ALL $k \ge 5$**!
  - `M4 + M2` (Hybrid): `D=5 (2^1,1^{11})` (74 VeriPB proofs + High-Walsh Farkas `4068 > 2540`).
  - `M1` (Screened out, not `M4`): `D=12 (3^5,2^9)` (HiGHS MILP), `2,183` three-block configs (HiGHS LP).
- Independent `VeriPB 3.0.2` (`M2`) proofs also archived for `u_exact_full` (`65,087` lines), `u_minimal_w1_w4` (`814,354` lines), and `u_minimal_w1R_w4` (`1,496,947` lines) in `work/tier10-d8/` (now superseded by the 3-line `M4` theorem `no_deg4_dim8_u_slice`).
- **Strict Epistemic Boundary**: Closing this finite two-block catalog does **NOT** prove Kushilevitz's exponent $\log_3 6$ globally optimal across arbitrary degrees, multi-block weight profiles, or non-composed Boolean functions.

### C. Track A ($B_5 \in \{13, 14\}$ — OPEN) Tier-10 Advances
- **Branch A (`S_2 = 90`)**: Exact automorphism-orbit audit (`work/tier10-trackA/tier10_trackA_audit.json`) confirms `51` abstract link-compatible manifold-type pairs coincide with `51` distinct vertex-orbit pairs, while quantifying the remaining relative-embedding degrees of freedom (link cycle gluing mod vertex stabilizers + remaining-vertex overlaps + local Parseval union energy $E_{ij} + E_{ik} - E_{ijk} \le 58$ on $v = 12$ pairs).
- **Branch B (`S_2 = 90`) & `S_2 = 91` (`N_0 = 0`)**:
  - Corrected full-odd-spectrum accounting (`17` exact parameterizations with $|C_5^{\mathrm{odd}}| = 90 + 4 k_{-1}$ or $92 + 4 k_{-1}$, separating odd $z_T = -1$ from even $z_T = +2$ anomalies).
  - **New Topological Obstruction (`M3`, computationally verified)**: Under `universal_weighted_euler_derivative_identity`, NO isolated coordinate pair $\{i, j\}$ with $R_{ij} = 2$ can have its unique anomaly be a degree-5 coefficient $z_{T^*} = +2$ (because removing $t^*$ yields a closed 2-manifold $K_0$ with $\chi(K_0) = 3, n_3 = 3, v \le 12$, whose only topological candidate $S^2 \sqcup \mathbb{R}P^2_6$ requires a 5-vertex $(3,3,3,4,5)$ or 6-vertex $(3,3,3,5,5,5)$ sphere triangulation, neither of which exists!). Hence every $z_{T^*} = +2$ anomaly must have every pair inside $T^* \cap I$ co-covered by at least one additional anomaly ($R_{ij} \ge 4$).

### D. Manuscripts Revised & Recompiled
- **Paper A (`paper-A/main.pdf`)**: Fixed Intro (`16` core / `36` exported theorems), softened & enriched Branch B remark (full odd-spectrum coupling + isolated $R_{ij} = 2$ no-$(+2)$ obstruction), distinguished 51 abstract/orbit pairs from full relative embeddings, updated Appendix B (`36` theorems, `con-ron` `24,603` declarations).
- **Paper B (`paper-B/main.pdf`)**: Fixed Support-Extension LP comparison (`66.87% / 69.12% / 69.59%` $\to$ `69.71% / 71.45% / 72.19%`), replaced §6.1 with full `M4` closure of `D = 8, w = (2^8, 1^k)` ($k \ge 5$) (`thm:d8-p2p3-u`, `thm:d8-mod3`, `thm:d8-closure`), regenerated `generated_landscape_table.tex`, updated Appendix A (`36` theorems, `con-ron` `24,603` declarations).

---

## 2. Recovery Points & Key Files
- **Lean 4 36-Theorem Suite & MLDA 3-Kernel Log**:
  - `lean-m4/DegreeSensitivity/D8UnifiedClosure.lean`, `Challenge.lean`, `Solution.lean`, `comparator.json`
  - `work/tier10-lean/mlda_3kernel_tier10.log` (`TIER10_3KERNEL_ALL_36_PASSED`, `con-ron` `24,603` decls)
- **Tier-10 Audits & Certificates**:
  - `work/tier10-d8/tier10_u_and_p1_anatomy.json`, `tier10_u_opb_and_p1_zeroslack.json`, `u_exact_full.vpb.log`, `u_minimal_w1_w4.vpb.log`, `u_minimal_w1R_w4.vpb.log`
  - `work/tier10-trackA/tier10_trackA_audit.json`
- **Tier-10 Report & Tests**: `outputs/tier10-d8-closure-and-trackA-report.md`, `tests/test_tier10_d8_closure_and_trackA.py`, `docs/paper-to-lean-correspondence.md`.

---

## 3. Immediate Next Actions (Tier-11 Research Agenda)
1. **Track A (`B_5 ∈ {13, 14}`) — Primary Focus**:
   - Formalize the new **isolated $R_{ij} = 2$ no-$(+2)$ topological obstruction** in Lean 4 (`M3 → M4`), and compute its exact covering consequence for BOTH $S_2 = 90$ Branch B (forcing $k_{+2} = 0$ or tightening $8$-block double coverage) AND $S_2 = 91$ ($N_0 = 0$).
   - Extend the `7-subcube mod-3` insight to $(14, 5)$: check whether lower-dimensional subcube mod-$p$ / Krawtchouk integrality obstructions constrain the remaining $S_2 \in \{90, 91\}$ Branch A / Branch B / $S_2 = 91$ structures!
   - Complete the relative-embedding + local-Parseval-energy pruning on $S_2 = 90$ Branch A (`v_1 = v_2 = 12` pairs have $E_{\mathrm{union}} = 58$ out of $59 + R_i$!).
2. **Track B — Beyond Registered Two-Block Catalog & Polishing**:
   - Promote `D = 5, w = (2^1, 1^{11})` Orbit #41 High-Walsh Farkas (`nnz = 336`) and/or `D = 12, w = (3^5, 2^9)` (`M1 → M4` via exact dual or slice reduction) so Paper B has minimal non-`M4` gaps.
   - Explore genuine higher-degree / multi-block / non-two-block outer function classes (e.g., $D = 7, 9, 10$ or symmetric-group / Reed–Muller-inspired outer functions) for a true Kushilevitz breakthrough.
