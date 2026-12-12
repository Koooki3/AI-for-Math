# Project A (`DegreeSensitivity`) — Tier-13 Global Weight-10 Obstruction & Publication Readiness Report

- **Date**: 2026-12-12
- **Frozen Prior Baseline**: `c0a32dbb4e7e39d2522da7d9c5274629aadd2a13` (Tier-12: `50/50` 3-kernel `M4` theorems, `69/69` pytest)
- **Authorization Boundary**: Strictly **PRIVATE LOCAL PREPARATION ONLY** — zero public push, zero visibility change, zero GitHub Release, zero Zenodo/arXiv/Palomar/journal submission, zero external `mathlib4` PRs.
- **Open-Problem Status**: $B_5 \in \{13, 14\}$ (**OPEN** in the full-anomaly-coverage regime on $S_2 \in \{90, 91\}$); Tao Optimization Constant 37a ($\alpha > \log_3 6$) & Epoch FrontierMath ($1 < n \le 100$ explicit integer multilinear polynomial) (**OPEN**).

---

## 1. Executive Summary of Tier-13 Deliverables

| Workstream | Key Tier-13 Deliverables | Evidence Level | Verification Artifact |
| :--- | :--- | :---: | :--- |
| **Track A (Lean 4 `M4`)** | **Theorem 51**: Branch~(B) + FAC Weight-10 Convolution Capacity Obstruction, including original sharpening $U \cap D \ne \varnothing \implies m_U \le 3$ and $|\{U : m_U = 0\}| \ge 117$ (improving $\ge 113$). **Theorem 52**: Unconditional $S_2 = 91$ ($N_0 = 0$) full anomaly-budget bounds $5p + 7n_3 + 10n_1 + 20h_5 + 27h_3 + 30h_1 \le 49$. | **`M4`** | `lean-m4/DegreeSensitivity/BranchBWeight10Obstruction.lean` · `work/tier13-lean/mlda_3kernel_tier13.log` (`52/52` theorems, `con-ron` `26,232` decls `--verified`) |
| **Track A (Negative Diagnostic)** | Adding $m_U \le 4$, $U \cap D \ne \varnothing \implies m_U \le 3$, and Disjoint-Pair Third-Support to the 8-block Branch~(B) + FAC covering OPB model remains **SAT** (`RoundingSat`, `ndisj = 0`, `m_hist = {0: 256, 1: 496, 2: 238, 3: 8, 4: 3}`). Audited all 51 Branch~(A) link-compatible pairs (`32` with forced extra overlap, `5` with $E_{\mathrm{shared}} \ge 50$, max `58`). | **`M2` / `M1`** | `work/tier13-branchB/tier13_branchB_w10_full.out` · `work/tier13-trackA/tier13_branchA_and_s91_audit.json` |
| **Track B (Scope & Criteria)** | Explicitly separated Tao $C_{37}$ (asymptotic $\alpha > \log_3 6$) vs. Epoch FrontierMath ($1 < n \le 100$ explicit integer multilinear polynomial); decoupled Paper B's pure-`M4` core from Paper A and from the 74 $D=5$ `VeriPB` proofs (`M2`). | **`M4` / `M2`** | `paper-B/main.tex` · `docs/publication-readiness.md` |
| **Paper A & Paper B RCs** | Closed all P0/P1 proof gaps in Paper A ($n_3 = 2$ $C_6$ perfect-matching step, self-contained $K_{3,3} \setminus M \cong C_6$ proof for FAC $n_3 = 1$, fully expanded SNTC topological collapse listing all 12 triangles of twisted-bowtie $C_0$, corrected `q_c = +1` stellated-octahedron from "unique" to **minimal**), added Contribution & Attribution Matrices to both papers, fixed BibTeX `@article{bogaerts2023veripb}`, removed internal `work/tier*` / `Tier-5` strings. | **Clean PDFs** | `paper-A/main.pdf` (`26p`, `314.7 KiB`) · `paper-B/main.pdf` (`20p`, `245.4 KiB`) · `work/tier13-papers/compile_papers_tier13.log` (zero `xdvipdfmx` warnings, zero undefined refs) |
| **Publication Governance & Policies** | Official policy audit (Palomar, `mathlib4`, arXiv, Zenodo, NTU, Tao $C_{37}$, Epoch FrontierMath, candidate journals), Gates `G0`–`G8`, truthful Human vs. AI ledger, and local-only `mathlib4` candidate patches. | **Governance** | `docs/publication-readiness.md` · `work/mathlib-candidates/` |
| **Sanitized Local Public-Candidate Repo** | Built clean standalone local repo `D:/codex/projects/DegreeSensitivity-release-candidate` (`4.124 MiB`, `38` `module` `.lean` files, zero `.git` history, zero private paths/accounts), splitting the 52 theorems into `formalizations/degree-five/` (`31` thms, `739` lines / `43.94 KiB`) and `formalizations/weighted-composition/` (`21` thms, `380` lines / `20.71 KiB`), verified by automated hygiene audit AND MLDA dual-config 3-kernel preflight. | **`G7` PASS** | `experiments/build_public_release_candidate.py` · `work/tier13-release/mlda_release_dual_config_3kernel.log` |

---

## 2. New Tier-13 Formalized Mathematical Theorems (`M4`, 3 Kernels)

### 2.1 Theorem 51 — `s2_eq_90_branchB_fac_weight10_capacity_obstruction`
Formalized in `lean-m4/DegreeSensitivity/BranchBWeight10Obstruction.lean`, proving all parts simultaneously on Branch~(B) + explicit FAC ($\forall v \in [14],\; R_v \ge 2$):
1. **Uniform and Original Sharpened Capacity Caps**: $m_U \le 4$ for every $U \in \binom{[14]}{10}$, and whenever $U \cap D \ne \varnothing$, strictly **$m_U \le 3$** (via the master partner-sum bound $10|L_I| \le |L_I|(|L_I|-1) + \sum_{A \in \mathcal{B}} |A \cap L_I|(5 - |A \cap L|)$ and $a(4-a) \le 4$ on blocks meeting $L_D$).
2. **Global Distribution & Sharpened Zero-Anomaly Lower Bound**: $\sum_U m_U = 1008$, $\sum_v \binom{r_v}{2} \ge 38$, $\sum_U \binom{m_U}{2} \ge 240$, and **$|\{U : m_U = 0\}| \ge 117$** (improving the uniform bound $\ge 113$ via $m_U = 4 \implies U \subseteq I$, at most $7$ blocks in $I$ by FAC, $4 n_4 \le 21 \cdot 7 = 147 \implies n_4 \le 36$, and $3 n_0 + 3 n_4 \ge 459 \implies n_0 \ge 153 - 36 = 117$).
3. **Exact Weight-10 Convolution Pair Inequalities**: $P_U + N_U = M_U$, $2 N_U + M_U \le m_U$, and $P_U + 3 N_U \le m_U$ for all $U \in \binom{[14]}{10}$.
4. **Disjoint-Pair Third-Support & Forced-Positive Rigidity**: Any disjoint $A, B \in \mathcal{N}$ force a third distinct $C \in \mathcal{N} \setminus \{A, B\}$ inside $A \cup B$; if $(A \cup B) \cap D \ne \varnothing$, then automatically $m_{A \cup B} = 3$ and $P_{A \cup B} = 0$; whenever $m_{A \cup B} = 3$ with unique third support $C \in \mathcal{N}$, necessarily $P_{A\cup B} = 0, N_{A\cup B} = 1, M_{A\cup B} = 1$, and $z_{(A \cup B) \setminus C} = +1$.

### 2.2 Theorem 52 — `s2_eq_91_no_clean_pair_full_anomaly_bounds`
Formalized unconditionally in `lean-m4/DegreeSensitivity/BranchBWeight10Obstruction.lean`: for any pointwise self-dual normalized $(14, 5)$ Boolean function with $S_2(f) = 91$ and $N_0 = 0$,
$$5 p + 7 n_3 + 10 n_1 + 20 h_5 + 27 h_3 + 30 h_1 \le 49,$$
yielding $p \le 9$, $n_3 \le 7$, $n_1 \le 4$, and $h_1 + h_3 + h_5 \le 2$.

---

## 3. Preserved Negative & Diagnostic Results
- **Branch~(B) Abstract Weight-10 Covering Remains SAT (`M2`)**: `work/tier13-branchB/tier13_branchB_w10_full.opb` is SAT under MLDA `RoundingSat` with an intersecting 8-block family (`ndisj = 0`, `m_hist = {0: 256, 1: 496, 2: 238, 3: 8, 4: 3}`, all three `m_U = 4` sets inside $I$). Forcing disjoint pairs (`tier13_disj_01.opb`, `tier13_disj_12.opb`) timed out (`s UNKNOWN` at 30s). Conclusion: eliminating Branch~(B) cannot come from pure 8-block covering alone; it must couple $C_5^+$ (`114` positive supports), the $\ge 117$ zero-anomaly intersecting $10$-sets, the $\ge 47$ collapsed SNTC complexes ($\chi \in \{1, 2\}$), and full $\partial_4 C = 0$ homology.
- **Paper A `q_c = +1` Stellated-Octahedron Audit**: Exhaustive check of $2v_4 + v_5 = 9$ confirmed $(7, 10, 3, 3)$ is the **minimal** realizable profile (not unique: $(10, 16, 0, 9)$ arises by stellating a $(4,4,4)$ face of $J_{51}$). Corrected directly in Paper A Theorem~\ref{thm:deg3-r2-complex}(i).

---

## 4. Remaining Human-Only Release Gates (`G4 / G5 / G6 / G8`)
No external action has been taken. Before any external publication, Zenodo deposit, arXiv upload, Palomar registration, journal submission, or `mathlib4` PR, the human author must complete:
1. **`G4` (Venue & Scope Decision)**: Confirm whether to release **Paper B** (`M4-Core` or Full) first as an independent publication while continuing Track A ($B_5$) on Paper A.
2. **`G5` (Human Author Accountability)**: Line-by-line human mathematical audit of Paper A & Paper B proofs/references and statement faithfulness of both split `Challenge.lean` files.
3. **`G6` (Authorship, Affiliation, License)**: Fill placeholder `PENDING_HUMAN_AUTHOR_G6` fields in `CITATION.cff`, `LICENSE`, `formalizations/*/formalization.yaml`, and confirm NTU disclosure wording.
4. **`G8` (Per-Channel Explicit Approval)**: Authorize each external step individually (GitHub public snapshot -> Zenodo Version DOI -> arXiv -> Palomar -> Journal -> `mathlib4` Zulip/PR).
