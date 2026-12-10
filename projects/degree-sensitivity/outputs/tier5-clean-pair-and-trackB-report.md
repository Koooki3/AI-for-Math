# Project A — DegreeSensitivity: Tier-5 Autonomous Research Report

- **Date**: 2026-12-10
- **Stage**: Tier-5 Complete (Two-Track Research: Track A Exact Extremal Bound $B_5 \in \{13, 14\}$ + Track B Heterogeneous Self-Recursive Weighted Composition)
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Orthogonal Evidence Governance**: `(E, M, N)` strictly separated (`M4_KERNEL_VERIFIED` vs. `M2_CERTIFIED` vs. `M1` vs. `OPEN`). Neither $B_5 = 13$ nor surpassing $\log_3 6$ is claimed as solved.

---

## 1. Executive Summary of Tier-5 Breakthroughs

1. **15 Unconditional 3-Kernel `M4_KERNEL_VERIFIED` Lean 4 Theorems (`8 → 15`, +7 New Theorems)**:
   - All 15 advertised theorems in `projects/degree-sensitivity/lean-m4/Challenge.lean` & `Solution.lean` depend ONLY on standard Mathlib primitives (`Fin`, `Finset`, `MvPolynomial`, raw integer Walsh sums) and pass **all three independent proof-checking kernels** (`con-ron` accepting **17,585 declarations**, `nanoda`, and `Lean v4.35.0-rc2` default kernel) with axioms strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
   - **7 Brand-New Tier-5 `M4` Theorems**:
     1. `covering_12_5_2_ge_9`: Completely **self-contained 15-line proof** of $C(12, 5, 2) \ge 9$ (zero external Horsley / LJCR dependency).
     2. `s2_eq_90_exists_isolated_clean_pair`: Every pointwise self-dual normalized $(14, 5)$ Boolean function with $S_2(f) = 90$ ($K_2, R = 16$) admits an isolated clean coordinate pair $i \ne j$ ($R_{ij} = 0$).
     3. `s2_eq_91_exists_low_anomaly_pair`: Every pointwise self-dual normalized $(14, 5)$ Boolean function with $S_2(f) = 91$ ($E_{14}, R = 28$) admits a pair $i \ne j$ with $R_{ij} \le 2$, and if all pairs have $R_{ij} \ge 2$ then at least **42** unordered pairs satisfy $R_{ij} = 2$.
     4. `clean_pair_euler_derivative_identity`: For any isolated clean coordinate pair $\{i, j\}$, the active link complex $K$ has $|F| = 8 + |Q|$, every active edge in exactly 2 triangles, $\chi(K) = 2$, and for every subset $S \subseteq [14] \setminus \{i, j\}$:
        $$4\bigl(h(1_S) - h(1_{S\cup\{i\}}) - h(1_{S\cup\{j\}}) + h(1_{S\cup\{i,j\}})\bigr) = 8 - 8\,\chi(K[S]), \qquad \chi(K[S]) \in \{-1, 0, 1, 2, 3\}.$$
     5. `recursive_d8_rational_exponent_cert`: Exact rational bracket $6^{41} < 3^{67}$, $2^{67}\cdot 200^{41} < 621^{41}$, $(621/200)^3 - 9(621/200) - 2 < 0$.
     6. `heterogeneous_recurrence_growth`: $s_{k+3} \ge 9 s_{k+1} + 2 s_k \implies s_k \ge c (621/200)^k$.
     7. `weighted_d8_no_2_9_1_poly`: **Unconditional Weighted No-Go Theorem** on raw `MvPolynomial (Fin 10) ℝ` proving NO normalized origin-sensitive Boolean function of weighted degree $\le 8$ exists for $w = (2^9, 1)$ — **immediately killing $D = 8, w = (2^9, 1^k)$ AND $D = 12, w = (3^9, 1^k)$ for ALL $k \ge 1$** via a 9-term positive integer layer identity + integer Walsh–Fourier Parseval contradiction ($74 > 64$)!

2. **Track A — Unified Anomaly-Covering Theorem Across BOTH Remaining Self-Dual Branches (`746 / 746` VeriPB 3.0.2 `M2_CERTIFIED`)**:
   - Certified ALL **56 / 56** clean-coordinate orbits for $S_2 = 90$ ($K_2$) across all 7 closed 2-manifold links with RoundingSat + VeriPB 3.0.2 (`45 / 45` Case A isolated clean coordinate $\delta_i = 0$ + `11 / 11` Case B defect-endpoint clean coordinate $\delta_u = 1$, where `9` passed directly and the `2` weight-4-SAT orbits in $v \in \{8, 9\}$ were killed by our exact 35-variable sparse weight-5 ternary Booleanity cuts in 36s and 23s!).
   - **Full Compressed Proof Archives Preserved**: `tier5_s90_k2_veripb_bundle.tar.zst` (1.4 GB, SHA-256 `1cf4867abaac4c724ec8f8ab07d68840b1e85586d656637bea0017b4eb6e5b0d`) + `tier5_s90_k2B_wt5_veripb_bundle.tar.zst` (12 MB) preserved on MLDA with per-instance `.opb` & `.pbp` SHA-256 manifests locally.
   - Combined with Tier-4 $E_{14}$ (`14 / 14`) and $S_2 = 89$ (`676 / 676`), we now hold **`746 / 746`** independently verified VeriPB refutations establishing:
     > **On BOTH remaining self-dual branches ($S_2 \in \{90, 91\}$), NO coordinate $i \in [14]$ can be anomaly-free ($R_i \ge 2$ for every $i \in [14]$)!**

3. **Track A — Universal Weighted Euler Characteristic Derivative Identity & $R_{ij} = 2$ Perturbation Theory (`M3`)**:
   - Discovered and symbolically/numerically verified that the Euler Characteristic Derivative Identity generalizes **without ANY $R_{ij} = 0$ assumption** to EVERY non-defect pair $\{i, j\}$ of a self-dual $(14, 5)$ Boolean function:
     $$16 D_{ij} h(1_S) = 8 - 8\,\chi_r(S), \qquad \chi_r(S) := \sum_{k \in S} f(e_i + e_j + e_k) - \sum_{e \subseteq S} \frac{d_r(e)}{2} + \sum_{t \subseteq S} z_{\{i,j\}\cup t} \in \{-1, 0, 1, 2, 3\},$$
     with $\chi_r([14] \setminus \{i, j\}) = 2$.
   - At $R_{ij} = 2$ (relevant to the $\ge 42$ pairs on $S_2 = 91$), cubic anomalies Type 3A ($q_{k^*} = +1, d_K(k^*) = 3$) and Type 3B ($q_{k^*} = -2, d_K(k^*) = 6$) cancel identically (preserving $\chi(K) = 2$ and the unperturbed Euler Derivative Identity), while quintic anomaly Type 5B ($r_{t^*} = +2$) forces $\deg_{K_{\text{odd}}}(a) = 3$ for all $a \in t^*$ and $\chi(K_{\text{odd}}) = 3$, uniquely pinning $K_{\text{odd}}$ on $\le 12$ vertices to $(K_6 \setminus \triangle) \sqcup K_6$ ($S^2 \sqcup \mathbb{R}P^2$).

4. **Track B — Complete Exact Audit of 2-Block & 3-Block Self-Recursive Breakthrough Landscape**:
   - **Killed (`M4` Lean 4)**: `D=8, w=(2^9,1^k)` and `D=12, w=(3^9,1^k)` ($\forall k \ge 1$).
   - **Killed (`M2` Exact Rational Farkas)**: `D=12, w=(3^6,2^7)` ($0 < \frac{4093}{5899} \le F(\mathbf{1}^{13}) \le \frac{53}{70} < 1$, contradicting $F(\mathbf{1}^{13}) \in \{0, 1\}$!).
   - **Killed (`M1` Bi-Graded Integer MILP)**: `D=12, w=(3^5,2^9)` (`milp_feasible = False`, exact rational certificate pending).
   - **Killed (Tri-Graded LP)**: **0 / 2,183** 3-block self-recursive configurations ($D \le 12, m \le 12, \text{monos} \le 2000, \Phi_{\text{Kush}} > 1$) survive!
   - **Only 5 Genuinely Live 2-Block Self-Recursive Targets Remain ($D \le 12, m \le 14$)**:
     `D=5 w=(2,1^11)` ($\alpha^* = 1.645410$), `D=8 w=(2^8,1^5)` ($\alpha^* = 1.632469$), `D=6 w=(2^3,1^10)` ($\alpha^* = 1.656627$), `D=8 w=(2^8,1^6)` ($\alpha^* = 1.654174$), and `D=6 w=(3,1^13)` ($\alpha^* = 1.646320$).

5. **Publication-Standard Manuscript Compiled to Real PDF (`paper/main.pdf`)**:
   - Deployed user-level `Tectonic 0.17.0` on MLDA, updated `paper/main.tex` & `paper/references.bib` with all 15 `M4` theorems, 746 `VeriPB` proofs, Track B No-Go results, and precise $K_6 \sqcup K_6$ wording (disjoint union of two 6-vertex $\mathbb{R}P^2$ triangulations whose 1-skeleton is $K_6 \sqcup K_6$), and compiled to real PDF with zero undefined citations or LaTeX errors.

---

## 2. Orthogonal `(E, M, N)` Evidence Register (Tier-5)

| Claim / Result | E (Engineering) | M (Mathematical) | N (Novelty / Attribution) |
| --- | --- | --- | --- |
| 15 Advertised Lean 4 Theorems (`Challenge.lean` / `Solution.lean`) | E3 (3-kernel replay log archived) | **`M4_KERNEL_VERIFIED`** (`con-ron` 17,585 decls, `nanoda`, Lean 4.35; 3 std axioms only) | N2–N3 (mix of original reductions, self-contained KT & $C(12,5,2)\ge 9$, expert outlines & Towell attribution documented) |
| Track B Unconditional No-Go (`D=8 w=(2^9,1^k)`, `D=12 w=(3^9,1^k)`) | E3 (Lean + Python exact verify) | **`M4_KERNEL_VERIFIED`** (`weighted_d8_no_2_9_1_poly`) | N3 (Original Tier-5 discovery refuting the $m=11$ candidate) |
| Track B Exact Farkas Refutation (`D=12 w=(3^6,2^7)`) | E3 (reproducible `Fraction` script + pytest) | **`M2_CERTIFIED`** ($\frac{4093}{5899} \le F(\mathbf{1}^{13}) \le \frac{53}{70}$) | N3 (Original Tier-5 exact obstruction) |
| $S_2 = 90$ ($K_2$) Full Anomaly-Covering Theorem (`56 / 56` VeriPB) | E3 (56 OPB+PBP `.tar.zst` archives + SHA-256) | **`M2_CERTIFIED`** (encoding bridge not yet in Lean 4) | N2–N3 (Original branch exclusion; complements Tier-4 $E_{14}$ `14/14` & $S_2=89$ `676/676`) |
| Universal Weighted Euler Derivative Identity & $R_{ij} = 2$ Perturbations | E3 (symbolic + exact enumeration + pytest) | **`M3`** (elementary proof complete; Lean formalization queued for Tier-6) | N3 (Original generalization of Clean Pair Euler Derivative Identity) |
| Clean Pair Degree-4 Even Completion LP (`7` closed 2-manifolds) | E3 (reproducible IPM LP script `audit_tier5_clean_pair_aeven_lp.py`) | **`M1`** (honest negative diagnostic: continuous degree-4 even LP feasible on all 7 links; `lock` pairs = `0, 0, 0, 8, 16, 50, 0`; parity min even $z^2$ = `8, 12, 16, 19, 22, 25.8, 32`) | N1 (Diagnostic confirming Tier-6 must combine Clean Pair with integrality + 2-adic homology + $R_i \in \{2, 4\}$) |
| $B_5 = 13$ vs. $14$ & Breaking $\log_3 6$ | E3 | **`OPEN`** | Strictly open; no overclaim |

---

## 3. Unverified Items, Semantic Boundaries, & Risks

1. **Semantic Bridge (`M2 → M4`)**: The 746 `VeriPB 3.0.2` refutations (`676` for $S_2=89$, `56` for $S_2=90$, `14` for $S_2=91$) are independently proof-checked at the pseudo-Boolean level with SHA-256 manifests and (for Tier-5) full compressed `.pbp` proof archives, but the semantic equivalence between the Boolean function equations, the 7-manifold link classification, orbit canonicalization, and `.opb` generation is not yet formally proved inside Lean 4.
2. **Remaining Open Branches**: $S_2 = 90$ ($K_2$, now constrained to $R_i \ge 2$ for all 14 coordinates + guaranteed isolated Clean Pair $R_{ij} = 0$) and $S_2 = 91$ ($E_{14}$, constrained to $R_i \ge 2$ for all 14 coordinates + guaranteed $R_{ij} \le 2$ with $\ge 42$ pairs at $R_{ij}=2$ if no clean pair exists) remain open, as do the 5 surviving 2-block Track B self-recursive targets.
3. **Peer Review & Public Status**: `paper/main.pdf` is a strictly private working manuscript; no external human peer review has been conducted, and nothing has been pushed, published, or submitted.
