# Project A — DegreeSensitivity: Tier-10 Research Report

**Date:** 2026-12-11
**Stage:** Tier-10 Complete (Solver-Free End-to-End `M4` Closure of `D = 8, w = (2^8, 1^k)` [$\forall k \ge 5$], **36 / 36** 3-Kernel Lean 4 Theorems, Track A Relative-Embedding & Isolated $R_{ij} = 2$ No-$(+2)$ Obstruction, Paper A & Paper B Revised & Recompiled)
**Privacy Boundary:** Strictly Private Local Repository (no push, no public release, no submission)

---

## 1. Executive Summary (`E, M, N` Orthogonal Evidence Status)

Tier-10 achieved a decisive pure-mathematics breakthrough on Track B while advancing Track A's multi-pair topological toolkit and resolving every manuscript review item from Tier-9:

1. **100% Solver-Free, 3-Kernel Lean 4 `M4` Closure of `D = 8, w = (2^8, 1^k)` for ALL $k \ge 5$**:
   - Independently verified the $M_4 = -14$ slice catalog (`28` profiles with $M_0=0$, `7` with $M_0=1$, unique $U = (1,8,16,9,1,10,14,5,0)$ at $M_3=25$, unique $V = (1,6,9,4,11,30,27,8,0)$ at $M_3=20$) and the exact quadratic identity $M_3(\mathbf{1}^5) = 6 M_3(0) - 3 \sum_{|y|=1} M_3(y) + \sum_{|y|=2} M_3(y)$, proving $P_2 \implies \ge 3$ unit slices equal $U$ and $P_3 \implies$ all $5$ unit slices equal $U$ (and under light-evenization, all $32$ slices of $P_3$ are locked to $(P_3, U, V)$).
   - Certified $U$ UNSAT via `RoundingSat + VeriPB 3.0.2` on MLDA across three progressively minimal OPB models (`u_exact_full`: `65,087` pbp lines; `u_minimal_w1_w4`: `814,354` lines; `u_minimal_w1R_w4`: `1,496,947` lines — all `s VERIFIED UNSATISFIABLE`, `M2`).
   - **Pure-Mathematics Discovery (Superseding ALL `VeriPB` Proofs for Both $U$ and $P_1$!)**: Discovered that BOTH $U$ and $P_1$ collapse in **3 lines of elementary algebra** via $7$-subcube degree-$\le 4$ modulo-$3$ identities on $\{0, 1\}^7$:
     - **`no_deg4_dim8_u_slice` (`M4`)**: Restricting $x_i = 0$ for $i \in \operatorname{supp}(x^*)$ (unique weight-4 one) and taking $h = 1 - g|_{x_i=0}$ gives $S_1(h) = 0, S_4(h) = 35$, whence $S_7(h) = 15 S_0 - 10 S_1 + 6 S_2 - 3 S_3 + S_4 \equiv 35 \equiv 2 \pmod 3$, contradicting $S_7(h) \in \{0, 1\}$.
     - **`no_deg4_dim8_p1_slice` (`M4`)**: For *every* $i \in [8]$, $h_i = g|_{x_i=0}$ has $S_0 = 0, S_1 = 7, S_2 = 21, 0 \le S_5(h_i) \le 2$, whence $S_5(h_i) = 21 S_0 - 15 S_1 + 10 S_2 - 6 S_3 + 3 S_4 \equiv 105 \equiv 0 \pmod 3 \implies S_5(h_i) = 0$ for all $i \in [8]$, contradicting $S_5(g) \ge 1$ (any weight-5 vector has 3 zero coordinates).
   - Formalized all four theorems end-to-end in `lean-m4/DegreeSensitivity/D8UnifiedClosure.lean` (`no_deg4_dim8_u_slice`, `no_deg4_dim8_p1_slice`, `d8_2x8_1x5_p2_p3_forces_u_slice`, **`weighted_d8_no_2_8_1_k_poly`**), verified across all **3 independent Lean 4 kernels** (`con-ron`: `24,603` declarations `--verified`, `nanoda`, Lean `v4.35.0-rc2`; standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`).
   - **Strict Epistemic Boundary**: This closes **every candidate in our registered finite two-block weighted catalog** (all at `M4`, except $D=5,(2^1,1^{11})$ at hybrid `M4+M2` and $D=12,(3^5,2^9)$ screened at `M1`), while explicitly **NOT** proving Kushilevitz's exponent $\log_3 6$ globally optimal across arbitrary degrees or higher-block compositions.

2. **Track A (`B_5 ∈ {13, 14}` — OPEN) Advances**:
   - **Branch A (`S_2 = 90`)**: Computed exact automorphism groups $\operatorname{Aut}(M)$ and vertex-stabilizer link actions for all 7 closed 2-manifolds (`work/tier10-trackA/tier10_trackA_audit.json`), confirming 51 abstract link-compatible manifold-type pairs coincide with 51 vertex-orbit pairs while explicitly quantifying the remaining relative-embedding parameters and local Parseval union energy ($E_{ij} + E_{ik} - E_{ijk} = 58$ on the three $v_1 = v_2 = 12$ pairs).
   - **Branch B (`S_2 = 90`) & `S_2 = 91` (`N_0 = 0`)**: Built exact full-odd-spectrum accounting (`17` families separating odd $z_T = -1$ from even $z_T = +2$ anomalies, $|C_5^{\mathrm{odd}}| = 90 + 4 k_{-1}$ or $92 + 4 k_{-1}$), and discovered a new topological obstruction (`M3`, verified exhaustively): under `universal_weighted_euler_derivative_identity`, **no isolated pair $\{i, j\}$ with $R_{ij} = 2$ can have its unique anomaly be a degree-5 coefficient $z_{T^*} = +2$** (removing $t^*$ yields a closed 2-manifold $K_0$ with $\chi(K_0) = 3, n_3 = 3, v \le 12$, whose only topological candidate $S^2 \sqcup \mathbb{R}P^2_6$ requires a $(3,3,3,4,5)$ or $(3,3,3,5,5,5)$ sphere triangulation, neither of which exists).

3. **Paper A & Paper B Tier-10 Revisions & Recompilation**:
   - Fixed every Tier-9 review item across both manuscripts: Paper A Introduction theorem counts (`16` core / `36` exported), Branch B remark softened and corrected for full odd-spectrum coupling + $R_{ij}=2$ no-$(+2)$ obstruction, 51 abstract/orbit pairs distinguished from full relative embeddings; Paper B Support-Extension LP comparison fixed (`66.87% / 69.12% / 69.59%` $\to$ `69.71% / 71.45% / 72.19%`), §6.1 upgraded to the complete `M4` closure of `D = 8, w = (2^8, 1^k)` ($k \ge 5$) with `P3` `(P3, U, V)` slice lock and revised $M_3=21$ antipodal slice remark, `generated_landscape_table.tex` regenerated, and both PDFs cleanly compiled on MLDA.

---

## 2. Verification & Artifact Ledger

| Artifact / Gate | Status | Evidence Path |
| :--- | :---: | :--- |
| 3-Kernel Lean 4 Verification (`36` exported theorems, `con-ron` `24,603` decls) | **PASS (`M4`)** | `work/tier10-lean/mlda_3kernel_tier10.log` |
| `RoundingSat + VeriPB 3.0.2` on `U` (`full`, `min_w1_w4`, `min_w1R_w4`) | **PASS (`M2`, superseded by `M4`)** | `work/tier10-d8/u_exact_full.vpb.log` (+ 2 minimal logs) |
| `M_4 = -14` Catalog, `P1` Zero-Slack Audit, & `U` Anatomy | **PASS (`M2/M3`)** | `work/tier10-d8/tier10_u_and_p1_anatomy.json`, `tier10_u_opb_and_p1_zeroslack.json` |
| Track A Relative-Embedding, Full-Odd-Spectrum & $R_{ij}=2$ No-$(+2)$ Audit | **PASS (`M2/M3`)** | `work/tier10-trackA/tier10_trackA_audit.json` |
| Paper A & Paper B PDFs Recompiled on MLDA | **PASS** | `paper-A/main.pdf`, `paper-B/main.pdf` |
| Engineering & Regression Tests (`pytest` + `ruff` + `ewk check`) | **Verified before commit** | `tests/test_tier10_d8_closure_and_trackA.py` |

---

## 3. Open Frontier & Tier-11 Recommendations

1. **Track A ($B_5 \in \{13, 14\}$ — OPEN)**:
   - Formalize the isolated $R_{ij} = 2$ no-$(+2)$ topological obstruction in Lean 4 (`M3 → M4`), and derive its exact covering impact on Branch B ($S_2 = 90$) and $N_0 = 0$ ($S_2 = 91$).
   - Investigate whether low-dimensional subcube modulo-$p$ / Krawtchouk integrality obstructions (analogous to our 7-subcube mod-3 breakthrough for $D=8$) yield direct new constraints on $(14, 5)$ self-dual profiles or intersecting clean-pair embeddings.
2. **Track B (Global Kushilevitz Problem — OPEN)**:
   - Optional `M2 → M4` cleanup of `D = 5, w = (2^1, 1^{11})` (Orbit #41 High-Walsh Farkas) and `D = 12, w = (3^5, 2^9)` (`M1 → M4`) for Paper B completeness.
   - Explore genuinely new outer-function classes beyond the closed finite two-block catalog.
