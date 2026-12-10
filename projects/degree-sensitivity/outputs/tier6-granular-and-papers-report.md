# Project A — Tier-6 Deliverable Report: Errata Resolution, Weighted Fourier Granularity, Split Manuscripts, and 19-Theorem Lean 4 Suite

**Date:** 2026-12-11
**Stage:** Tier-6 Autonomous Mathematics Research (Private Local Workspace)
**Baseline Commit:** `440b73b0d2ecc37506d232980ea14540d4e09f96`

---

## 1. Executive Summary

Tier-6 completed all P0 mathematical errata, independently audited the concurrent `ARR-2026-783NR17VBE9XSVWM` working paper, certified and **formally verified in Lean 4** the weighted granular exclusion of the highest-exponent Track B candidate $D = 6, w = (2^3, 1^{10})$ (`1024 ≥ 1102`), exhaustively verified the 7-manifold classification + 45 $S_2 = 90$ Clean Pair orbits + 4-component Walsh Booleanity, expanded the **3-kernel `M4`-verified Lean 4 trusted statement surface from 15 → 19 theorems**, and split the private manuscript into two clean, publication-grade compiled PDFs (**Paper A** and **Paper B**).

**3-Kernel `M4` Formal Verification Completed (`work/tier6-lean/mlda_3kernel_tier6.log`):** All **19 exported theorems** in `lean-m4/Challenge.lean` and `Solution.lean` compiled with zero errors, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, and passed independent Palomar 3-kernel verification (`lake comparator`):
- **`con-ron`**: accepted **20,921 declarations** (`--verified`)
- **`nanoda` (`nanoda_bin`)**: accepted
- **Lean `v4.35.0-rc2` default kernel**: accepted (`Your solution is okay!`, `TIER6_3KERNEL_ALL_19_PASSED`)

---

## 2. Completed Tier-6 Deliverables

### 2.1 P0 Mathematical Errata & Paper-to-Lean Correspondence (`docs/paper-to-lean-correspondence.md`)
- **E1 — Kasami–Tokura Codimension (`r - 2`)**: Audited `KasamiTokuraRM.lean:1102–1106` and confirmed Lean 4 ALREADY proved `HasAffSupp (k := r - 2) h` (zero soundness impact on P19 / $r = 4 \implies \operatorname{codim} = 2$). Fixed prose Theorem 3.1(2) in Paper A to $\operatorname{codim}(H) = r - 2$ with the explicit $r = 2, n = 4$ sharpness remark.
- **E2 — Defect-Corrected Universal Weighted Euler Identity**: Added missing $\varepsilon_{ik} + \varepsilon_{jk}$ term to $\chi_r(S)$ in Paper A Theorem 4.5 AND formalized `universal_weighted_euler_derivative_identity` in `CleanPairRigidity.lean` (compiled cleanly on MLDA!).
- **E3 — Clean 3-Line Algebraic Kill for $C(12, 5, 2) \ge 9$**: Replaced verbose prose in Paper A Lemma 4.1 with $r = 2h - 3 + c \implies 3h \le 2h^2 - 4h + 5 + (h - 2)c$, ruling out $h \in \{0, 1, 2\}$ directly.
- **E4 — Table 1 & Epistemic Hygiene**: Fixed Table 1 ($\chi(K[S]) \in [-1, 3]$, $16 D_{ij} h \in \{-16, -8, 0, 8, 16\}$), strictly separated `M1` floating-point LP screening (`2,183` 3-block configs, `D=12 w=(3^5,2^9)` MILP) from `M2` exact rational / `VeriPB` certificates and `M4` 3-kernel Lean 4 theorems, and explicitly disclosed prior external reviews as **AI-assisted mathematical reviews** (not human peer review).

### 2.2 Competitive Audit of `ARR-2026-783NR17VBE9XSVWM` (`docs/05-competitive-audit-arr2026.md`)
- Fetched full text of Lluis Eriksson (2026-12-10, AIRR.SCIENCE v1): proves uniform $2^d$-Granular Parseval, $(d+1)$-node Lagrange–Farkas duality ($B_4 = 9$, $B_5 \le 14$, $B_{19..24} < \frac{1}{2}d^2$), and $(14, 5)$ pruning `247 → 29` (leaving all 29 profiles OPEN).
- Established clear novelty separation: our Track A begins where Eriksson's 29 profiles stop (unconditional self-dualization, Clean Pair 2-manifolds, Euler derivative identities, Local Parseval Energy), and our Track B extends granularity to **non-uniform variable weights** ($2^{\sum_{i \in T}(w_i - 1)} \mid z_T$) and arbitrary-ratio budget-tree recursive separation.

### 2.3 Track B: Weighted Fourier Granularity & Remaining 4 Live Candidates
- **Unconditional Lean 4 (`M4`) & Exact Rational (`M = 1296`) Exclusion of $D = 6, w = (2^3, 1^{10})$**: Independently verified all 15 dual weights, all 16 bi-graded Krawtchouk block identities, and exact contradiction `1024 ≥ 1408 - 306 = 1102` in Python (`experiments/audit_tier6_weighted_granular.py`) AND formally proved `weighted_d6_no_2_3_1_10_poly` in `DegreeSensitivity/WeightedGranularNoGo.lean` (3-kernel verified!).
- **Coupled-Slice Exact Enumeration for $D = 5, w = (2^1, 1^{11})$**: Narrowed to **7 coupled integer slice profiles**, tightening the cubic difference spectral energy bound from `44` to `∑ u_T^2 ≤ 36` (`experiments/attack_tier6_trackA_and_trackB.py`).
- **Bi-Graded LP/MILP Audit**: Confirmed `D = 12, w = (3^5, 2^9)` is LP-feasible but bi-graded integer-MILP-infeasible (`M1`), while all 4 remaining live candidates (`D=5 w=(2,1^{11})`, `D=6 w=(3,1^{13})`, `D=8 w=(2^8,1^5)`, `D=8 w=(2^8,1^6)`) survive both integer-symmetrization MILP and weighted granular Parseval LP.

### 2.4 Track A: 7-Manifold Completeness, 45 Clean-Pair Orbits, and 4-Component Walsh Booleanity
- **Exhaustive 7-Manifold Classification (`experiments/audit_tier6_manifolds_euler.py`)**: Independently verified all 7 closed 2-manifolds ($v \in \{6, 7, 8, 9, 10, 12, 12\}$, $v = 11$ impossible), exact induced Euler ranges (`[0, 2]` on Octahedron, Pentagonal Bipyramid, $J_{84}$, $\mathbb{R}P^2_6 \sqcup \mathbb{R}P^2_6$; `[-1, 3]` on $J_{51}$, $J_{17}$, Icosahedron), and **16 / 32 / 100** fully locked truth-table 4-tuples.
- **Exact $S_2 = 90$ Clean Pair Orbit Count (`experiments/attack_tier6_s90_clean_pair_lock.py`)**: Exactly **45 non-isomorphic `(Manifold K, Defect Edge)` orbits** under $\operatorname{Aut}(K) \times S_{12 - v}$.
- **4-Component Walsh Booleanity**: Verified all 16 truth tables (`|D|=1`: 2 locked; `|D|=1/2`: 8 with `ABC = -D/4`; `D=0`: 6) and all 4 quadratic identities.

### 2.5 Split Private Manuscripts (Compiled PDFs via Tectonic 0.17.0)
- **Paper A (`paper-A/main.pdf`, 177 KB)**: *Spectral and Topological Rigidity of Degree-Five Boolean Functions* (~220-word abstract, complete human-readable proofs, all errata fixed, engineering provenance moved to Appendix).
- **Paper B (`paper-B/main.pdf`, 145 KB)**: *Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition* (~220-word abstract, general arbitrary-ratio budget-tree proof, Weighted Fourier Granularity Lemma, pure-integer $D=8$ and $D=6$ No-Go proofs, strict `M1`/`M2`/`M4` landscape table).

---

## 3. Open Mathematical Frontiers & Tier-7 Next Steps
- **Open Mathematical Frontiers**: $B_5 \in \{13, 14\}$ (non-full-covering $S_2 = 90, 91$) and Kushilevitz's exponent $\alpha_0 = \log_3 6$ (4 remaining Track B candidates: `D=5 w=(2,1^{11})`, `D=6 w=(3,1^{13})`, `D=8 w=(2^8,1^5)`, `D=8 w=(2^8,1^6)`) remain **OPEN**.
- **Tier-7 Priorities**: (1) Attack $S_2 = 90$ across the 45 Clean Pair `(Manifold K, Defect Edge)` orbits using 4-component Walsh Booleanity + `E_i = 54 + 8 δ_i + 6 p_i + R_i`; (2) Resolve Track B `D = 5, w = (2^1, 1^{11})` across its 7 remaining coupled integer slice profiles (`∑ u_T^2 ≤ 36`); (3) Classify $S_2 = 91$ single-anomaly (`R_{ij} = 2`) manifold perturbations.
