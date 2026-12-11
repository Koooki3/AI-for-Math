# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-12 (Tier-11 Complete — **All 44 Exported Lean 4 Theorems 3-Kernel `M4` Verified** [`con-ron` `25,277` decls + `nanoda` + Lean 4.35], **Exhaustion-Free Track A $R_{ij} = 2$ No-$(+2)$ Obstruction & Sharpened Branch B ($p + n_3 \le 2, q \ge 6, |C_5^{\mathrm{odd}}| \ge 114$ under explicit FAC) / $S_2 = 91$ ($p \le 9$) Bounds**, **Universal Subcube Möbius–Krawtchouk Congruence Rigidity (mod $3, 5, 7, 14$)**, and **Pure-Integer 4-Dual `M4` Upgrade of `D = 12, w = (3^a, 2^b)` ($a \ge 5, b \ge 9$) Eliminating the Last `M1` Two-Block Entry**, Paper A & Paper B Revised & Cleanly Recompiled)
- **Active Stage**: Tier-11 Complete (`TIER11_3KERNEL_ALL_44_PASSED`), Ready for Tier-12 Deep Attack on $B_5 \in \{13, 14\}$ ($S_2 = 90$ Branch A relative embeddings & Branch B 5 surviving `(n_3, p, q)` families; $S_2 = 91$ star coupling + subcube congruences) and Beyond-Two-Block Track B Exploration
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`) — **44 / 44 `M4` Theorems**
All **44** exported theorems in `lean-m4/Challenge.lean` & `Solution.lean` pass independent 3-kernel verification (`con-ron` [`25,277` decls `--verified`] + `nanoda` + `Lean v4.35.0-rc2` via Palomar `lake comparator`), with zero `sorry`, zero `native_decide`, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]` (`work/tier11-lean/mlda_3kernel_tier11.log`, `TIER11_3KERNEL_ALL_44_PASSED`):
- **Tier-1–10 Core Suite (36 theorems)**: Unconditional $(14, 5)$ Self-Dualization Reduction, Clean Pair & Multi-Pair Rigidity, Heterogeneous Recursive Separation, Support-Extension Fourier Granularity, `D=6 (2^3,1^{10})`, `D=5 (2,1^{11})` NAE₃ Rigidity, `D=6 (3,1^{13})`, `D=12 (3^6,2^7)`, and solver-free end-to-end closure of `D=8 (2^8,1^k)` ($\forall k \ge 5$).
- **Tier-11 New `M4` Theorems (+8 theorems across 3 new modules, 100% Solver-Free!)**:
  37. `subcube_layer_r_mobius_identity` (`SubcubeCongruenceRigidity.lean`): Universal degree-$\le d$ layer-$r$ identity ($d < r \le m$) via elementary telescoping binomial induction.
  38. `subcube_top_eval_mobius_layer_identity` (`SubcubeCongruenceRigidity.lean`): Universal degree-$\le d$ top-evaluation identity $g(\mathbf{1}^m) = \sum_{k=0}^d (-1)^{d-k}\binom{m-k-1}{d-k} S_k(g)$.
  39. `self_dual_deg5_dim14_subcube_congruences` (`SubcubeCongruenceRigidity.lean`): Exact mod-$3$ ($m \in \{8, 11, 13, 14\}$), mod-$5$ ($|J|=10$: $S_5 \equiv f(\mathbf{1}_J), 5 \mid S_6$), mod-$7$ ($|J|=12$: $7 \mid S_6, 7 \mid S_7, S_8 \equiv 5, S_9 \equiv 3 - e(J)$), and mod-$14$ ($|J|=13$: $14 \mid S_7, S_8 \equiv 6, S_9 \equiv 1 + 6 e(J)$) divisibilities for every self-dual $(14, 5)$ function.
  40. `weighted_d12_no_3_5_2_9_poly` (`WeightedD12No3x5_2x9.lean`): Pure-integer 4-dual Support-Extension Granular Parseval refutation of $D = 12, w = (3^5, 2^9)$ (`Dual 1: S_{3,0} ≤ 9`, `Dual 2: S_{0,2} ≤ 35 ⇒ 131072 ≥ 135356`, `Dual 3: S_{1,9} ≤ 2 ⇒ 1048576 ≥ 1050773`, `Dual 4: 262144 ≥ 268798`), upgrading the final formerly `M1` two-block catalog entry to `M4`.
  41. `weighted_d12_no_3_a_2_b_poly` (`WeightedD12No3x5_2x9.lean`): Infinite parametric family extension to ALL $a \ge 5, b \ge 9$ via coordinate restriction.
  42. `isolated_r2_pair_no_deg5_pos2_anomaly` (`TrackAPos2ObstructionAndBounds.lean`): Completely exhaustion-free, pure-combinatorial spanning-tree/bridge-parity proof of $\chi(C) \le 2$ and refutation of any $z_{T^*} = +2$ degree-5 anomaly on an isolated $R_{ij} = 2$ pair (zero graph enumeration, zero topology imports).
  43. `s2_eq_90_branchB_anomaly_count_bounds` (`TrackAPos2ObstructionAndBounds.lean`): Sharpened Branch B ($S_2 = 90$) bounds via exact double-coverage ($f(2) \le 6, f(3) \le 12, f_{\mathrm{FAC}}(3) \le 9$): unconditionally $p + q + n_3 + n_1 = 8$, $5p + 7n_3 + 10n_1 \le 20$, and $n_1 = 0 \wedge n_3 = 1 \Rightarrow p \le 1 \wedge q \ge 6$; conditionally under explicit Full Anomaly Coverage ($\forall v, \exists T \in \mathcal{A}, v \in T$): **$p + n_3 \le 2 \wedge q \ge 6 \wedge |C_5^{\mathrm{odd}}| \ge 114$** (collapsing Branch B from 17 parameterizations down to 5!).
  44. `s2_eq_91_no_clean_pair_pos2_le_nine` (`TrackAPos2ObstructionAndBounds.lean`): Unconditional $S_2 = 91$ ($N_0 = 0$) cap **$p \le 9$** ($182 \le 280 - 10 p$).

### B. Track B Status — Zero `M1` Two-Block Entries Remaining (Global $\log_3 6$ Optimality Remains OPEN!)
- Every candidate in our registered finite two-block weighted catalog is now excluded with **zero `M1` entries remaining**:
  - **3-Kernel Lean 4 `M4` (100% solver-free)**: `D=8 (2^9,1^k)`, `D=12 (3^9,1^k)`, `D=6 (2^3,1^{10})`, `D=6 (3^1,1^{13})`, `D=12 (3^6,2^7)`, `D=8 (2^8,1^k)` ($\forall k \ge 5$), and now **`D=12 (3^a, 2^b)` ($\forall a \ge 5, b \ge 9$)**!
  - **Hybrid `M4`+`M2`**: `D=5 (2^1,1^{11})` (3-kernel `M4` NAE₃ reduction + 74 `VeriPB 3.0.2` proofs + exact integer High-Walsh Farkas `4068 > 2540`).
  - **Exploratory `M1` (3-block catalog only)**: `2,183` three-block configs (HiGHS LP screened).
- **Strict Epistemic Boundary**: Closing this finite two-block catalog does **NOT** prove Kushilevitz's exponent $\log_3 6$ globally optimal across arbitrary degrees, multi-block weight profiles, or non-composed Boolean functions.

### C. Track A ($B_5 \in \{13, 14\}$ — OPEN) Tier-11 Advances
- Eliminated all graph-enumeration dependence in the isolated $R_{ij} = 2$ no-$(+2)$ obstruction (`M3 → M4`) via a self-contained spanning-tree / bridge-parity proof of $\chi(C) \le 2$.
- Sharpened Branch B ($S_2 = 90$) a full step beyond the linear bound (`p + n_3 ≤ 3, q ≥ 5, |C_5^odd| ≥ 110`) to **`p + n_3 ≤ 2, q ≥ 6, |C_5^odd| ≥ 114`** under explicit Full Anomaly Coverage (only 5 surviving `(n_3, p, q)` triples: `(0,0,8), (0,1,7), (0,2,6), (1,0,7), (1,1,6)`), and proved unconditionally **`p ≤ 9`** on $S_2 = 91$ ($N_0 = 0$).
- Established exact mod-$3, 5, 7, 14$ Subcube Congruence Rigidity across all coordinate subcubes $|J| \in \{8, 10, 11, 12, 13, 14\}$.

### D. Manuscripts Revised & Recompiled
- **Paper A (`paper-A/main.pdf`)**: Promoted isolated $R_{ij}=2$ no-$(+2)$ obstruction to Theorem `thm:r2-no-pos2` (`M4`, zero enumeration), added Theorem `thm:branchB-sharpened` (`M4`), added Section 6 (`Subcube Möbius--Krawtchouk Congruence Rigidity`, Theorems `thm:universal-subcube` & `thm:subcube-congruences`), updated Abstract/Intro/Conclusion/Appendix B (`24` Paper A / `44` total, `con-ron` `25,277` decls).
- **Paper B (`paper-B/main.pdf`)**: Resolved P0 (precise evidence-tier qualification + upgraded `D=12, w=(3^a, 2^b)` to `M4`, zero `M1` two-block entries remain), P1 (retained explicit `0 < w_i < D` & tightened Abstract), and P2 (eliminated page-16 `xdvipdfmx` hyperlink warning with `xurl`, `breaklinks=true`, and clean bibliography page break).

---

## 2. Recovery Points & Key Files
- **Lean 4 44-Theorem Suite & MLDA 3-Kernel Log**:
  - `lean-m4/DegreeSensitivity/SubcubeCongruenceRigidity.lean`, `WeightedD12No3x5_2x9.lean`, `TrackAPos2ObstructionAndBounds.lean`
  - `lean-m4/Challenge.lean`, `Solution.lean`, `DegreeSensitivity.lean`, `comparator.json`
  - `work/tier11-lean/mlda_3kernel_tier11.log` (`TIER11_3KERNEL_ALL_44_PASSED`, `con-ron` `25,277` decls)
- **Tier-11 Audits & Certificates**:
  - `work/tier11-audit/tier11_audit.json`, `work/tier11-crack/tier11_crack.json`, `work/tier11-d12/d12_3x5_2x9_exact_4duals.json`
- **Tier-11 Report & Tests**: `outputs/tier11-subcube-congruence-and-trackA-report.md`, `tests/test_tier11_congruences_pos2_and_d12.py`, `docs/paper-to-lean-correspondence.md`.

---

## 3. Immediate Next Actions (Tier-12 Research Agenda)
1. **Track A ($B_5 \in \{13, 14\}$ — Primary Focus)**:
   - **Branch B (`S_2 = 90`)**: Attack the **5 surviving `(n_3, p, q)` triples** (`(0,0,8), (0,1,7), (0,2,6), (1,0,7), (1,1,6)`, all $|C_5^{\mathrm{odd}}| \ge 114$) by coupling the $2$-adic boundary $\partial_4 C_5^{\mathrm{odd}} = 0$ with $R_{ij} = 2$ local topology (not just $(+2)$, also $(-1)$ degree-5 & degree-3 anomalies!) and our new mod-$3/5/7/14$ subcube congruences.
   - **Branch A (`S_2 = 90`)**: Execute exact relative-embedding + local-Parseval-energy ($E_{ij} + E_{ik} - E_{ijk} \le E_i - p_i^2$) and subcube-congruence pruning on the 51 link-compatible intersecting clean-pair manifold types.
   - **`S_2 = 91`**: Extend the $R_{ij} = 2$ topology classification to degree-5 $(-1)$ and degree-3 anomalies to tighten $N_0 = 0$ (currently $p \le 9$, $N_2 \ge 42$, max $R_{ij}=2$ star degree $\ge 6$).
2. **Track B (Beyond Closed Two-Block Catalog — Secondary Focus)**:
   - Constructive search on genuine multi-block ($3+$ blocks) and non-symmetric outer functions ($D \in \{7, 9, 10, 11\}$) or direct $(14, 5)$ / $(19, 6)$ structured witnesses.
   - Optional: formalize the Orbit #41 High-Walsh Farkas lift check (`nnz = 336`) in Lean 4 to further shrink the sole remaining `M2` component of `D = 5, w = (2^1, 1^{11})`.
