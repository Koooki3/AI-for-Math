# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-12 (Tier-13 Complete — **All 52 Exported Lean 4 Theorems 3-Kernel `M4` Verified** [`con-ron` `26,232` decls + `nanoda` + Lean `v4.35.0-rc2`], **Branch~(B) + FAC Weight-10 Convolution Capacity Obstruction (with original sharpened $U \cap D \ne \varnothing \implies m_U \le 3$ and $|\{U : m_U = 0\}| \ge 117$)**, **Full Unconditional $S_2 = 91$ ($N_0 = 0$) Anomaly-Budget Bounds ($5p + 7n_3 + 10n_1 + 20h_5 + 27h_3 + 30h_1 \le 49$)**, **Paper A P0/P1 Proof Completions & Clean 26p/20p PDFs**, and **Sanitized Standalone Local Dual-Config Palomar Release Candidate** at `D:/codex/projects/DegreeSensitivity-release-candidate`)
- **Active Stage**: Tier-13 Complete (`TIER13_3KERNEL_ALL_52_PASSED`), Parallel **Track A ($B_5 \in \{13, 14\}$)** + **Track B ($C_{37}$ / FrontierMath $n \le 100$)** + **Publication & Release Preparation (Human Gates `G4/G5/G6/G8` Pending)**
- **Privacy Boundary**: Strictly Private Local Preparation Only (NO public GitHub push, NO visibility change, NO Zenodo/arXiv/Palomar/journal submission, NO external `mathlib4` PRs)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`) — **52 / 52 `M4` Theorems**
All **52** exported theorems in `lean-m4/Challenge.lean` & `Solution.lean` pass independent 3-kernel verification (`con-ron` [`26,232` decls `--verified`] + `nanoda` + `Lean v4.35.0-rc2` via Palomar `lake comparator`), with zero `sorry`, zero `native_decide`, and axioms restricted strictly to `[propext, Classical.choice, Quot.sound]` (`work/tier13-lean/mlda_3kernel_tier13.log`, `TIER13_3KERNEL_ALL_52_PASSED`):
- **Tier-1–12 Core Suite (50 theorems)**: Unconditional $(14, 5)$ Self-Dualization Reduction, Clean Pair & Multi-Pair Rigidity, Exhaustion-Free $R_{ij}=2$ No-$(+2)$ Obstruction, Branch~(B) Irreducibility & FAC Unique Spectrum `(0, 0, 8)`, Complete $R_{ij}=2$ Complex Theory with Exhaustion-Free SNTC Collapse ($\chi(K) \in \{1, 2\}$), Exact Fourier Booleanity Convolution, Subcube Congruence Rigidity, Heterogeneous Recursive Separation, Support-Extension Fourier Granularity, Orbit #41 High-Walsh Farkas Lift Impossibility (`8136 > 5080`), and end-to-end `M4` exclusions of `D=8 (2^9,1^k)`, `D=12 (3^9,1^k)`, `D=6 (2^3,1^{10})`, `D=6 (3^1,1^{13})`, `D=12 (3^6,2^7)`, `D=8 (2^8,1^k)` ($\forall k \ge 5$), and `D=12 (3^a,2^b)` ($\forall a \ge 5, b \ge 9$).
- **Tier-13 New `M4` Theorems (+2 theorems in `DegreeSensitivity/BranchBWeight10Obstruction.lean`)**:
  51. `s2_eq_90_branchB_fac_weight10_capacity_obstruction`: Proves globally on Branch~(B) + FAC:
      - $m_U \le 4$ for every $U \in \binom{[14]}{10}$, and **original Tier-13 sharpening** $U \cap D \ne \varnothing \implies m_U \le 3$;
      - $\sum_U m_U = 1008$, $\sum_v \binom{r_v}{2} \ge 38$, $\sum_U \binom{m_U}{2} \ge 240$, and **sharpened zero-anomaly count** $|\{U : m_U = 0\}| \ge 117$ (improving $\ge 113$ via $4 n_4 \le 21 \cdot 7 = 147 \implies n_4 \le 36$);
      - exact weight-10 convolution pair bounds $P_U + N_U = M_U$, $2 N_U + M_U \le m_U$, $P_U + 3 N_U \le m_U$;
      - Disjoint-Pair Third-Support ($A, B \in \mathcal{N}$ disjoint $\implies \exists C \in \mathcal{N} \setminus \{A, B\}, C \subseteq A \cup B$), automatic $m_{A\cup B} = 3 \land P_{A\cup B} = 0$ when $(A\cup B)\cap D \ne \varnothing$, and Unique-Third-Support Forced-Positive $z_{(A\cup B)\setminus C} = 1$.
  52. `s2_eq_91_no_clean_pair_full_anomaly_bounds`: Full unconditional $S_2 = 91$ ($N_0 = 0$) anomaly-budget inequality **$5p + 7n_3 + 10n_1 + 20h_5 + 27h_3 + 30h_1 \le 49$**, yielding $p \le 9$, $n_3 \le 7$, $n_1 \le 4$, and $h_1 + h_3 + h_5 \le 2$.

### B. Track A ($B_5 \in \{13, 14\}$ — OPEN) Tier-13 Findings & Preserved Negatives
- **Positive Structural Breakthroughs (`M4`)**: Formalized Theorems 51 & 52 above across 3 kernels; audited all 51 Branch~(A) link-compatible manifold pairs (`32` with forced extra vertex overlap, `5` with shared local energy $\ge 50$, max `58`).
- **Preserved Negative Findings**:
  - Adding `m_U <= 4` (and `m_U <= 3` on $U \cap D \ne \varnothing$) + Disjoint-Pair Third-Support to the 8-block Branch~(B) + FAC covering model (`work/tier13-branchB/tier13_branchB_w10_full.opb`) is **STILL SAT** under `RoundingSat` (`ndisj = 0`, histogram `{0: 256, 1: 496, 2: 238, 3: 8, 4: 3}` with all three `m_U = 4` sets inside $I$). Hence eliminating Branch~(B) requires coupling the `114` positive supports $C_5^+$, the $\ge 117$ zero-anomaly intersecting $10$-sets, the $\ge 47$ collapsed SNTC complexes ($\chi \in \{1, 2\}$), and full $\partial_4 C = 0$ homology.
  - Meanwhile, testing forced disjoint pairs (`tier13_disj_01.opb`, `tier13_disj_12.opb`) timed out at 30s (`s UNKNOWN`).

### C. Track B ($C_{37}$ & Epoch FrontierMath $n \le 100$ — OPEN)
- **Dual Success Criteria Explicitly Tracked**:
  1. **Tao Constant 37a**: any asymptotic separation exponent $\alpha > \log_3 6$ (achievable via Corollary 2.2 from any weighted outer function with $\sum (w_i / D)^\alpha = 1$).
  2. **Epoch FrontierMath Open Problem**: strictly stronger requirement of an **explicit integer multilinear polynomial** $P : \{0,1\}^n \to \{0,1\}$ with $1 < n \le 100$ and $s_0(P) > \deg(P)^{\log_3 6}$.
- **Catalog Boundary**: All registered two-block candidates excluded at `M4` except $D=5, w=(2^1, 1^{11})$ at hybrid `M4+M2` (with Orbit #41 now `M4`, leaving only 74 `VeriPB 3.0.2` cubic-$\Delta$ proofs at `M2`); `2,183` three-block configs remain `M1`-screened.

### D. Publication & Release Readiness (Strictly Private Local Preparation)
- **Manuscripts Recompiled on MLDA (`tectonic`, ZERO `xdvipdfmx` warnings, ZERO undefined refs)**:
  - **Paper A (`paper-A/main.pdf`, 26 pages, `314.7 KiB`)**: Closed all P0/P1 proof gaps (complete $n_3 = 2$ $C_6$ perfect-matching step, self-contained $K_{3,3} \setminus M \cong C_6$ proof for FAC $n_3 = 1$, fully expanded SNTC topological collapse listing all 12 triangles of twisted-bowtie $C_0$, corrected `q_c = +1` stellated-octahedron remark from "unique" to **minimal**), added Theorems `thm:branchB-w10` and `thm:s91-full-bounds`, added Contribution & Attribution Matrix (`tab:paperA-contrib`), fixed `bogaerts2023veripb` `@article` BibTeX type, removed internal `work/tier*` paths.
  - **Paper B (`paper-B/main.pdf`, 20 pages, `245.4 KiB`)**: Added Contribution & Attribution Matrix (`tab:paperB-contrib`), added explicit **M4-Core Independent Release-Candidate Scope** decoupling Paper B's pure-`M4` core from Paper A and from the 74 $D=5$ `VeriPB` proofs, distinguished Tao $C_{37}$ vs. Epoch FrontierMath ($n \le 100$), removed internal `Tier-5` / `work/tier*` paths.
- **Sanitized Standalone Local Public-Candidate Repository (`D:/codex/projects/DegreeSensitivity-release-candidate`)**:
  - Built reproducibly via `experiments/build_public_release_candidate.py` (`4.124 MiB` total vs. 500 MiB Palomar limit; `38` `.lean` files all with `module` & `<= 10,000` lines; ZERO `.git` history, ZERO private paths/usernames/accounts/cluster names).
  - Split Palomar Comparator configs sharing `DegreeSensitivity/`:
    - `formalizations/degree-five/` (`31` Paper A theorems, `DegreeFiveChallenge.lean`: `739` lines / `43.94 KiB` <= `1,000` lines & `100 KiB`)
    - `formalizations/weighted-composition/` (`21` Paper B theorems, `WeightedCompositionChallenge.lean`: `380` lines / `20.71 KiB` <= `1,000` lines & `100 KiB`)
  - Official platform policy matrix, Release Gates `G0`–`G8`, and truthful Human vs. AI ledger documented in `docs/publication-readiness.md` and `AI_DISCLOSURE.md`.
  - Local-only `mathlib4` candidates prepared in `work/mathlib-candidates/` (`MobiusLayerIdentityCandidate.lean`, `ConstantWeightAffineCandidate.lean`; ZERO external PRs submitted).

---

## 2. Immediate Next Actions (Tier-14 & Human Release Gates)
1. **Human-Only Publication Gates (`G4 / G5 / G6 / G8` — Required Before ANY External Action)**:
   - Human author reviews Paper B (`M4-Core` or Full) & Paper A prose proofs, references, and split `Challenge.lean` statement faithfulness (`G4/G5`).
   - Human author confirms authorship, ORCID, NTU affiliation/disclosure wording, license (`MIT` + `CC-BY-4.0`), and gives explicit per-channel release approval (`G6/G8`).
2. **Track A ($B_5 \in \{13, 14\}$ — P0 Mathematical Attack)**:
   - **Branch B (`S_2 = 90`, unique FAC `(0, 0, 8)`)**: Couple the `114` positive supports $C_5^+$ with the $\ge 117$ zero-anomaly intersecting $10$-sets (`Theorem 5.11`), the $\ge 47$ collapsed SNTC complexes ($\chi \in \{1, 2\}$), and full $\partial_4 C = 0$ boundary equations in an exact coupled model.
   - **Branch A (`S_2 = 90`)**: Prune the `51` intersecting clean-pair manifold types via relative embeddings + shared local Parseval energy + weight-10 convolution.
   - **`S_2 = 91` ($N_0 = 0$)**: Combine Theorem `thm:s91-full-bounds` ($h_1 + h_3 + h_5 \le 2, p \le 9, n_3 \le 7, n_1 \le 4$) with SNTC $\chi \in \{1, 2\}$ and degree-3 $\chi = 2$ complexes across $\ge 42$ $R_{ij} = 2$ pairs.
3. **Track B (P1)**:
   - Search genuinely structured 3-block / asymmetric / direct $(14,5)$–$(19,6)$ witnesses for Tao $C_{37}$ and Epoch FrontierMath ($n \le 100$); optionally upgrade the 74 $D=5$ cubic-$\Delta$ `VeriPB` proofs (`M2`) to `M4`.
