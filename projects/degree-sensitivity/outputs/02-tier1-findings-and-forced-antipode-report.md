# Project A — Tier-1 Scientific Findings, Forced Antipode Theorem & Formal Verification Report

- **Date**: 2026-12-10
- **Infrastructure**: Mathematical Research Infrastructure (MRI: EI + RI v0.5.4 + Autoresearch + Lean 4 `v4.35.0-rc2` on MLDA `gpu51`)
- **Pre-Registered Protocol**: `projects/degree-sensitivity/outputs/tier1-mlda-preregistered-protocol.json` (committed locally at `2dd3c37` before MLDA execution)
- **Trust Standard**: Orthogonal `(E, M, N)` verification axes (`mri/governance.py`). No solver-reported infeasibility without an independent zero-float certificate is claimed above `M1_SOLVER_REPORTED`.

---

## 1. Executive Summary of Tier-1 Achievements

| Result / Deliverable | `(E, M, N)` Profile | Concrete Artifact & Evidence |
|---|---|---|
| **Original Candidate Theorem: Forced Antipode Theorem for `(14, 5)`** ($f(1^{14}) = 1$ for every normalized `(14, 5)` Boolean function) | `(E2, M2_EXACT_CERTIFIED [LP+PSD steps] + M4_KERNEL_VERIFIED [graph step], N3_CANDIDATE_ORIGINAL)` | Exact `Fraction` + 5-integer-PSD proof (`outputs/forced-antipode-14-5-m2-certificate.json`, `0.90s`, all 5 steps `ok=True`) + Lean 4 kernel-verified `no_trifree_2k2free_13_deg45` (`lean/ForcedAntipodeGraph.lean`, `[propext, Classical.choice, Quot.sound]`, 0 `sorry`) |
| **Weighted-Composition Exact No-Go Boundary ($D=5$ & $D=6$)** | `(E2, M2_EXACT_CERTIFIED, N3_CANDIDATE_ORIGINAL)` | Exact `Fraction` Farkas certificates for **6/6** LP-infeasible $D=5$ ($m \le 13$) profiles — proving **`w = (2, 1^{11})`** is the **unique** non-trivial LP-feasible weighted composition for `(14, 5)` — and **35/35** LP-infeasible $D=6$ ($m \le 18$) profiles (`work/tier1_mlda_summary.json`) |
| **Pure-Natural-Number Kushilevitz Rational-Bracket Theorems (`d=5..9`) & Pairwise Weight-Sum Obstruction** | `(E2, M4_KERNEL_VERIFIED, N1/N2)` | `lean/RationalBracket.lean` (`(14,5)->(18,11)`, `(19,6)->(18,11)`, `(20,6)->(5,3)`, `(24,7)->(31,19)`, `(30,8)->(31,19)`, `(37,9)->(18,11)`, `iterated_bracket_dominance`, `cross_product_separation`) & `lean/WeightedNoGo.lean` built on MLDA (`9/9` jobs, standard axioms only) |
| **Independent End-to-End Reproduction of `[Wei2026]` (`degree-sensitivity-lean`)** | `(E2, M4_KERNEL_VERIFIED, N1_KNOWN_REPRODUCTION)` | Built all `2805/2805` jobs + passed full `scripts/verify-comparator.sh` across **3 independent kernels** (`con-ron`: 49,012 declarations verified; `nanoda`: accepted; `Lean default kernel`: accepted) |
| **Independent Verification of `[R2026]` `(22, 7)` Witness & Anatomy of `outerG9`** | `(E2, M2_EXACT_CERTIFIED, N1_KNOWN_REPRODUCTION)` | Verified `verify22.py -> VALID` (`deg=7, s0=22`), verified `outerG9` (`wdeg=5, alpha_wc=1.59586`) and `G8` (`wdeg=7, alpha_wc=1.57006`), and generated 15 distinct `outerG9` witnesses spanning **3 distinct layer profiles** |
| **Route C 4-Encoding Exact MILP Benchmark & Route D `(13,5)->(14,5)` Extension** | `(E2, M1_SOLVER_REPORTED, N2)` | Demonstrated dramatic Primal/Dual asymmetry (`2_mobius_compressed` >2x faster on feasible `(9,4)`; `1_full_truth_table` >19x faster on infeasible `(10,4)`); exact $S_3 \times S_3$-averaged 1-var extension LP for Wei's `(13,5) -> (14,5)` is LP-infeasible (`status=2`, `4.32s`) |
| **MLDA 20-Core 297-Task Weighted-Composition Attack (`B_7>=23`, `B_8>=28/30`, `(14,5)`, `(19,6)`, `(3^6,2^7)`)** | `(E2, M1_SOLVER_REPORTED, N0)` | Completed in `243.57s` (0 GPUs, <=20 cores); `D=7 s=23 w=(3,2^4,1^5)` (`mobius_compressed` 17.90s & `full_truth_table` 18.20s) and `D=8 s=28 w=(3^3,2,1^7)` (1.53s) reported infeasible; larger unrestricted targets hit timeout — all negative results preserved |

---

## 2. Main Original Result: The Forced Antipode Theorem for `(14, 5)`

### Theorem Statement
Let $f : \{0, 1\}^{14} \to \{0, 1\}$ be any Boolean function of real multilinear degree $\deg_{\mathbb{R}}(f) \le 5$ that is fully sensitive at the origin ($f(0^{14}) = 0$ and $f(e_i) = 1$ for all $i \in \{1, \dots, 14\}$). Then:
$$f(1, 1, \dots, 1) = 1.$$

### Why This Is Non-Trivial & Distinct from `[Wei2026]`
1. Pure univariate symmetrization on `(14, 5)` with $p(14) = 0$ does **not** pin the profile ($S_2 \in [89.32, 91.00]$, $S_3 \in [210.47, 225.17]$, $S_{13} \in [0, 1.68]$).
2. `[Wei2026]` (`Deg5WorldRecord.lean`) only analyzed `(14, 5)` as a coordinate restriction of `(15, 5)` where $S_2 = 91$, $S_{13} = 0$, $S_{14} = 0$ were inherited from `(15, 5)`, and proved `no_5reg_trifree_2k2free_14` on **14** vertices (for $n = 15$). Our theorem applies directly to **standalone `(14, 5)`**, needs **zero** uniform `coordDeg3` hypothesis, uses a new integer-pair-degree SOS identity $\sum_P (d_P - 7)(d_P - 8)$, and culminates in a **new 13-vertex non-regular graph obstruction** (`no_trifree_2k2free_13_deg45`) proved via a 10-line chain-graph dominance argument.

### Complete 4-Step Proof & Certificate Audit
Assume for contradiction that $f(1^{14}) = 0$, i.e., $p(14) = 0$.

1. **Step 1 — Pinning $S_2 = 91$ and $S_{13} = 0$ (`M2_EXACT_CERTIFIED`, `J = [2, 3, 4]`)**:
   - Exact rational Farkas certificate (`nnz = 25`): $p(2) \ge \frac{242993}{244491} > \frac{90}{91} \implies S_2 > 90.44 \implies S_2 = 91$.
   - Exact rational Farkas certificate (`nnz = 13`): $p(13) \le \frac{321}{8120} < \frac{1}{14} \implies S_{13} < 0.56 \implies S_{13} = 0$.
2. **Step 2 — Pinning $S_3 = 224$ and All 15 Layer Sums (`M2_EXACT_CERTIFIED`, `J = [2..7]`)**:
   - Exact rational Farkas certificates (`nnz = 102` and `nnz = 97`): $\frac{223}{364} < \frac{1634964215}{2659065708} \le p(3) \le \frac{434423}{704028} < \frac{225}{364} \implies S_3 = 224$ ($p(3) = \frac{8}{13}$).
   - The unique degree-5 interpolation through $(0,0), (1,1), (2,1), (3, 8/13), (13,0), (14,0)$ uniquely fixes all 15 layer sums, in particular $S_4 = 231$.
3. **Step 3 — Exact Integer-PSD + Rational Farkas Rigidity (`M2_EXACT_CERTIFIED`, 5 integer PSD vectors)**:
   - Using 5 explicit small-integer vectors $w_t \in \mathbb{Z}^{15-2k_t}$ ($\|w_t\|_\infty \le 200$) for the Terwilliger PSD blocks $w_t^T \tilde{B}^{(k_t)} w_t \ge 0$ plus 170 exact rational dual multipliers (`outputs/forced-antipode-14-5-m2-certificate.json`):
     $$m(3, 3, 2) - m(3, 4, 3) \le \frac{321737270126638724075}{2509330083059981849811} \approx 0.12821640 < \frac{6161}{48048} \approx 0.12822594.$$
   - By exact combinatorial double-counting on $n = 14$ with $S_3 = 224, S_4 = 231$, $\text{pairCount}(14,3,3,2) = 12012$, $\text{pairCount}(14,3,4,3) = 4004$:
     $$\sum_{|P|=2} (d_P - 7)(d_P - 8) + 3 \sum_{|Q|=4} (2 f(Q) - q_Q + 2)^2 = 48048\big(m(3,3,2) - m(3,4,3)\big) - 6160 < 1.$$
   - Because $d_P \in \mathbb{Z}$ implies $(d_P - 7)(d_P - 8) \in 2\mathbb{Z}_{\ge 0}$ and $(2f(Q) - q_Q + 2)^2 \in \mathbb{Z}_{\ge 0}$, **both sums vanish identically**:
     - $d_P \in \{7, 8\}$ for every pair $P \in \binom{[14]}{2}$;
     - $q_Q = 2 + 2 f(Q) \in \{2, 4\}$ for every 4-subset $Q \in \binom{[14]}{4}$.
4. **Step 4 — Forbidden 13-Vertex Link Graph (`M4_KERNEL_VERIFIED` in Lean 4)**:
   - Pick any coordinate $v \in [14]$ and define its 13-vertex link graph $G_v$ on $[14] \setminus \{v\}$ by $ab \in E(G_v) \iff f(\{v, a, b\}) = 0$.
   - Every vertex $u$ in $G_v$ has degree $12 - d_{\{v,u\}} \in \{4, 5\}$, and $q_Q \in \{2, 4\}$ for all 4-subsets $Q$ forces $G_v$ to be **triangle-free** and **induced-$2K_2$-free**.
   - Theorem `DegreeSensitivity.ForcedAntipodeGraph.no_trifree_2k2free_13_deg45` (`lean/ForcedAntipodeGraph.lean`, kernel-verified in Lean 4 `v4.35.0-rc2`, axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`) proves no such graph exists via the chain-graph dominance bound $x_c \le a, y_c \le b \implies |E(N, M)| \ge 21 > 20$. Contradiction. $\square$

### Honest Scope & Remaining Formalization Gap
- **Verified at `M4`**: `no_trifree_2k2free_13_deg45` (Step 4), `RationalBracket.lean`, `WeightedNoGo.lean`, and the full `[Wei2026]` Mathlib infrastructure (`IntTrieVerifier`, `TerwilligerPSD`, `RigidityMoments`).
- **Verified at `M2` (pending Lean 4 `IntTrie` wiring to reach single-theorem `M4`)**: Steps 1A, 1B, 2A, 2B, and 3 (`outputs/forced-antipode-14-5-m2-certificate.json`) + the algebraic identity bridging Step 3 to `G_v`. Wiring these 5 exact rational/integer-PSD certificates directly into a Mathlib-linked Lean 4 module (importing `TerwilligerPSD` and `RigidityMoments`) is a direct, finite Tier-2 formalization task with zero mathematical unknowns.

---

## 3. Route A (Weighted Composition) & Route B/C/D Complete Evidence Summary

### 3.1 Weighted-Block Symmetrization Exact Screen (4,342 Profiles Screened)
- **Known-Gadget Weighted Composition Screen**:
  - $D = 5$ ($m \le 13, s = 14$): 7 profiles screened $\to$ **6 certified LP-infeasible (`M2_EXACT_CERTIFIED`)**, **1 unique survivor**: `w = (2, 1^{11})`.
  - $D = 6$ ($m \le 18, s \in [19, 20]$): 40 profiles screened $\to$ **35 certified LP-infeasible (`M2_EXACT_CERTIFIED`)**, 5 survivors (`(2^3, 1^{10})`, `(3, 1^{13})`, `(2^2, 1^{13})`, `(2, 1^{16})`, `(2, 1^{17})`).
  - $D = 7$ ($m \le 16, s \in [23, 28]$): 181 profiles screened $\to$ 10 LP-feasible (`s=23`: smallest `m=10 w=(3,2^4,1^5)`; `s=24` Kushilevitz-beating: `m=15 w=(3,2^2,1^{12})` and `m=16 w=(2^4,1^{12})`).
  - $D = 8$ ($m \le 15, s \in [28, 36]$): 450 profiles screened $\to$ 27 LP-feasible (`s=30` Kushilevitz-beating: `m=12 (2^9, 1^3)` [dominated by `(2^9,1)`], `m=14 (2^8, 1^6)`, `m=15 (3, 2^5, 1^9)`).
  - $D = 9$ ($m \le 13, s \in [37, 46]$): 741 profiles screened $\to$ **0 LP-feasible**!
  - $D = 10$ ($m \le 11, s \in [43, 60]$): 1,181 profiles screened $\to$ **0 LP-feasible**!
- **Primitive 2-Block Self-Recursive Scan ($\Phi_{\mathrm{Kush}}(w, D) > 1, m \le 14, D \le 14$)**:
  - 1,742 profiles screened $\to$ only **11 LP-feasible**; after removing `(2^9, 1^k)` and `(3^9, 1^k)` (both dominated by `(2^9, 1), D=8` which HiGHS reported infeasible in 0.82s), the minimal non-dominated self-recursive Kushilevitz-breaking weighted targets are `D=5 m=12 (2, 1^{11})`, `D=6 m=13 (2^3, 1^{10})`, `D=8 m=13 (2^8, 1^5)`, and `D=12 m=13 (3^6, 2^7)`.

### 3.2 MLDA 20-Core Campaign Summary (`work/tier1_mlda_summary.json`, `243.57s`)
- **297 parallel MILP/subgroup tasks** executed across Tracks 1 & 2 (`0` FOUND witnesses; `279` `SOLVER_REPORTED_INFEASIBLE` [`M1`]; `18` `TIME_LIMIT`):
  - `D=7, s=23, m=10, w=(3,2,2,2,2,1,1,1,1,1)`: **both** `mobius_compressed` (430 vars, `17.90s`) and `full_truth_table` (1013 vars, `18.20s`) reported `SOLVER_REPORTED_INFEASIBLE` (`M1`).
  - `D=8, s=28, m=11, w=(3,3,3,2,1^7)`: `mobius_compressed` (885 vars, `1.53s`) reported `SOLVER_REPORTED_INFEASIBLE` (`M1`).
  - Open `TIME_LIMIT` targets for future SAT/branch-and-bound work: `D=8 m=11 (3, 2^6, 1^4)` (756 low-layer vars), `D=5 m=12 (2, 1^{11})`, `D=8 m=14 (2^8, 1^6)`, `D=12 m=13 (3^6, 2^7)`.
- **Track 4 (`outerG9` Diversity)**: Discovered **15 distinct** valid 9-bit `outerG9` witnesses spanning **3 distinct Hamming-layer profiles** (`S_3 = 56, 54, 52`), all achieving $\alpha_{\mathrm{wc}} = 1.59586$.

### 3.3 Route B Remaining `(14, 5)` Polytope After Forced Antipode Theorem
Because $S_{14} = 0$ is now **completely eliminated** by our Forced Antipode Theorem, any hypothetical `(14, 5)` Boolean function MUST satisfy $S_{14} = 1$, $S_2 \in \{85, 86, 87, 88, 89, 90, 91\}$, and $S_{13} \in \{0, 1, 2, 3, 4, 5\}$. Notably, the boundary branch $S_2 = 85, S_{14} = 1$ already pins $S_3 = 186$ and $S_{13} = 0$ uniquely in the Binomial-Basis Terwilliger LP — making **$S_2 = 85$ and $S_2 = 91$** immediate targets for Tier-2 exact SOS/combinatorial elimination toward settling $B_5 = 13$!
