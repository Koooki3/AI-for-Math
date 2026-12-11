# Project A — DegreeSensitivity: Tier-11 Research Report

**Date:** 2026-12-12
**Stage:** Tier-11 Complete (**44 / 44** 3-Kernel Lean 4 `M4` Theorems, Exhaustion-Free Track A $R_{ij} = 2$ No-$(+2)$ Obstruction & Sharpened Branch B / $S_2 = 91$ Bounds, Universal Subcube Congruence Rigidity, Pure-Integer 4-Dual `M4` Upgrade of `D = 12, w = (3^a, 2^b)` [$\forall a \ge 5, b \ge 9$], Paper A & Paper B Revised & Cleanly Recompiled)
**Privacy Boundary:** Strictly Private Local Repository (no push, no public release, no submission)

---

## 1. Executive Summary (`E, M, N` Orthogonal Evidence Status)

Tier-11 delivered **8 new end-to-end 3-kernel Lean 4 `M4` theorems** (expanding our formally verified suite from `36` to **`44` exported theorems**), resolved every P0/P1/P2 mathematical and compilation item across both manuscripts, eliminated the final formerly `M1` two-block catalog entry in Paper B, and sharpened Track A's Branch B anomaly bounds a full step beyond linear double-counting:

1. **Exhaustion-Free Track A $R_{ij} = 2$ No-$(+2)$ Obstruction & Sharpened Anomaly-Count Bounds (`TrackAPos2ObstructionAndBounds.lean`, +3 `M4` Theorems)**:
   - **`isolated_r2_pair_no_deg5_pos2_anomaly` (`M4`)**: Eliminates all graph-enumeration and topology-library dependence from the Tier-10 isolated $R_{ij} = 2$ no-$(+2)$ obstruction! Proves $\chi(C) \le 2$ for every closed connected combinatorial 2-manifold directly via a self-contained **spanning-tree / bridge-parity** argument (dual edges outside a spanning tree $T$ keep $F(C)$ connected, otherwise the cut-boundary $B \subseteq T$ is a nonempty forest of even-degree vertices — impossible), forces $K_0 = C_1 \sqcup C_2$ with $|C_1| = 6$ ($\chi = 1$, all degree 5) and $|C_2| \le 6$ ($\chi = 2$, containing all 3 degree-3 vertices of $t^*$), and refutes $|C_2| \in \{4, 5, 6\}$ purely combinatorially ($|C_2| = 6$ forces three triangles on an edge between two degree-5 vertices, contradicting $d(e) = 2$).
   - **`s2_eq_90_branchB_anomaly_count_bounds` (`M4`)**: Applies `isolated_r2_pair_no_deg5_pos2_anomaly` via exact double-coverage caps ($f(2) \le 6, f(3) \le 12, f_{\mathrm{FAC}}(3) \le 9$):
     - *Unconditionally*: $p + q + n_3 + n_1 = 8$, $5p + 7n_3 + 10n_1 \le 20$, and $n_1 = 0 \wedge n_3 = 1 \implies p \le 1 \wedge q \ge 6$.
     - *Conditionally under explicit Full Anomaly Coverage* ($\forall v \in [14], \exists T \in \mathcal{A}, v \in T$): **`p + n_3 ≤ 2 ∧ q ≥ 6 ∧ |C_5^odd| ≥ 114`** — sharpening the linear bound ($p + n_3 \le 3, q \ge 5, |C_5^{\mathrm{odd}}| \ge 110$) by a full step and collapsing Branch B from `17` parameterizations down to just **`5` surviving `(n_3, p, q)` triples**: `(0,0,8), (0,1,7), (0,2,6), (1,0,7), (1,1,6)`.
   - **`s2_eq_91_no_clean_pair_pos2_le_nine` (`M4`)**: Unconditional $S_2 = 91$ ($N_0 = 0$) bound **$p \le 9$** ($182 \le 10 R - 10 p = 280 - 10 p$).

2. **Universal Subcube Möbius–Krawtchouk Congruence Rigidity (`SubcubeCongruenceRigidity.lean`, +3 `M4` Theorems)**:
   - **`subcube_layer_r_mobius_identity` & `subcube_top_eval_mobius_layer_identity` (`M4`)**: Universal exact layer identities for arbitrary degree-$\le d$ Boolean functions on $\{0,1\}^m$ ($d < r \le m$), proved via an elementary telescoping binomial induction.
   - **`self_dual_deg5_dim14_subcube_congruences` (`M4`)**: Exact subcube arithmetic laws for every self-dual $(14, 5)$ Boolean function across all coordinate subsets $J \subseteq [14]$:
     - $m = 14$: $S_5(f) \equiv 1 \pmod 3$.
     - $|J| = 8$: $S_5(J) \equiv 2 - e(J) - f(\mathbf{1}_{J^c}) \pmod 3$; $|J| = 11$: $S_5(J) \equiv e(J) - f(\mathbf{1}_{J^c}) \pmod 3$.
     - $|J| = 13$: $S_4(J) + S_5(J) \equiv 0 \pmod 3$, **$14 \mid S_7(J)$**, **$S_8(J) \equiv 6 \pmod{14}$**, **$S_9(J) \equiv 1 + 6 e(J) \pmod{14}$**.
     - $|J| = 10$: $S_5(J) \equiv f(\mathbf{1}_J) \pmod 5$, **$5 \mid S_6(J)$**.
     - $|J| = 12$: **$7 \mid S_6(J)$**, **$7 \mid S_7(J)$**, **$S_8(J) \equiv 5 \pmod 7$**, **$S_9(J) \equiv 3 - e(J) \pmod 7$**.

3. **Pure-Integer 4-Dual `M4` Upgrade of `D = 12, w = (3^a, 2^b)` ($\forall a \ge 5, b \ge 9$) (`WeightedD12No3x5_2x9.lean`, +2 `M4` Theorems)**:
   - **`weighted_d12_no_3_5_2_9_poly` & `weighted_d12_no_3_a_2_b_poly` (`M4`)**: Eliminated the **final formerly `M1` two-block configuration** in Paper B (`D = 12, w = (3^5, 2^9)`, $\alpha^* \approx 1.634447$) AND its entire infinite parametric family `w = (3^a, 2^b)` ($\forall a \ge 5, b \ge 9$) using four cleared pure-integer bi-graded Krawtchouk–Farkas + Support-Extension Granular Parseval duals (`nnz = 20, 19, 18, 18`; lattice steps $g(a') \in \{1, 2, 2, 4, 4\}$ at scale 32, Parseval cap 1024):
     1. Dual 1 (`nnz = 20`): $S_{3,0} \le 9$ ($L(3,0) \ge -8$, exact bound $2972761 / 309566$).
     2. Dual 2 (`nnz = 19`, $D = 128$): $S_{0,2} \le 35 \implies 131{,}072 \ge 135{,}356$ (contradiction $\implies S_{0,2} = 36$).
     3. Dual 3 (`nnz = 18`, $D = 1024$): $S_{1,9} \le 2 \implies 1{,}048{,}576 \ge 1{,}050{,}773$ (contradiction $\implies S_{1,9} \ge 3$).
     4. Dual 4 (`nnz = 18`, $D = 256$): Final kill $262{,}144 \ge 268{,}798$!
   - **Strict Epistemic Boundary**: Zero `M1` entries remain among our registered finite two-block weighted catalog (all excluded at `M4`, except $D=5, w=(2^1, 1^{11})$ at hybrid `M4+M2`), while `2,183` three-block configurations remain `M1`-screened and global optimality of $\log_3 6$ remains **OPEN**.

4. **Manuscript Revisions & Clean PDF Compilation (`paper-A/main.pdf`, `paper-B/main.pdf`)**:
   - **Paper A**: Promoted Theorem `thm:r2-no-pos2` (`M4`), added Theorem `thm:branchB-sharpened` (`M4`) and Section 6 (`Subcube Möbius--Krawtchouk Congruence Rigidity`, Theorems `thm:universal-subcube` & `thm:subcube-congruences`), updated theorem counts (`24` Paper A / `44` total, `con-ron` `25,277` decls).
   - **Paper B**: Resolved all Tier-10 audit items — P0 (exact evidence-tier wording + Theorem `thm:granular-3-5-2-9` upgrading `D=12, w=(3^a, 2^b)` to `M4`, zero `M1` two-block entries), P1 (explicitly retained $0 < w_i < D$ and compressed Abstract), P2 (eliminated page-16 `xdvipdfmx` hyperlink warning via `xurl`, `breaklinks=true`, and clean bibliography page break).

---

## 2. Verification & Artifact Ledger

| Artifact / Gate | Status | Evidence Path |
| :--- | :---: | :--- |
| 3-Kernel Lean 4 Verification (`44` exported theorems, `con-ron` `25,277` decls) | **PASS (`M4`)** | `work/tier11-lean/mlda_3kernel_tier11.log` |
| Exact 4-Dual Integer Certificates for `D = 12, w = (3^5, 2^9)` | **PASS (`M4` internalized)** | `work/tier11-d12/d12_3x5_2x9_exact_4duals.json` |
| Subcube Congruences & Track A Double-Coverage Audits | **PASS (`M4` internalized)** | `work/tier11-audit/tier11_audit.json`, `work/tier11-crack/tier11_crack.json` |
| Paper A & Paper B PDFs Recompiled Cleanly on MLDA (zero `xdvipdfmx` warnings) | **PASS** | `paper-A/main.pdf`, `paper-B/main.pdf` |
| Engineering & Regression Tests (`pytest` + `ruff` + `ewk check`) | **Verified before commit** | `tests/test_tier11_congruences_pos2_and_d12.py` |

---

## 3. Open Frontier & Tier-12 Recommendations

1. **Track A ($B_5 \in \{13, 14\}$ — OPEN)**:
   - Couple the **5 surviving Branch B `(n_3, p, q)` triples** (`|C_5^odd| ≥ 114`) with $\partial_4 C_5^{\mathrm{odd}} = 0$, $R_{ij} = 2$ topology for $(-1)$ degree-5 & degree-3 anomalies, and our new mod-$3/5/7/14$ subcube congruences.
   - Complete relative-embedding + local-Parseval-energy ($E_{ij} + E_{ik} - E_{ijk} \le E_i - p_i^2$) pruning on Branch A ($51$ link-compatible manifold-type pairs) and $S_2 = 91$ ($N_0 = 0 \Rightarrow p \le 9, N_2 \ge 42$).
2. **Track B (Global Kushilevitz Problem — OPEN)**:
   - Constructive search beyond the closed finite two-block catalog (multi-block / non-symmetric outer functions at $D \in \{7, 9, 10, 11\}$).
   - Optional: formalize the Orbit #41 High-Walsh Farkas lift (`nnz = 336`) in Lean 4 to further reduce `M2` reliance in `D = 5, w = (2^1, 1^{11})`.
