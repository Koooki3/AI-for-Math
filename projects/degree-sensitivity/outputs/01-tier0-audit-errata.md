# Tier-0 Audit Errata & Evidence-Grade Corrections (2026-12-10)

> **Governance Rule**: Historical Tier-0 evidence (`01-tier0-audit-and-evidence-report.md` and `work/tier0-ri-v054/`) is frozen and preserved verbatim. This errata sheet records all mandatory mathematical, novelty, and evidence-grade corrections identified by the Third-Party Tier-0 Review and our primary-source audit (`docs/03-primary-source-audit-wei26-tao37a.md`).

---

## 1. Orthogonal Trust-Axis Upgrade (`E` / `M` / `N`)

MRI replaces the single 4-level `MathTrustTier` ladder with three orthogonal axes (`mri/governance.py`):
- **Axis `E` (Engineering Reproducibility)**: `E0_UNVERIFIED` → `E1_LOGGED` → `E2_ENV_REPRODUCIBLE` → `E3_RI_SCORE_REPLAY_VERIFIED`.
- **Axis `M` (Mathematical Validity)**: `M0_HEURISTIC` → `M1_SOLVER_REPORTED` → `M2_EXACT_CERTIFIED` → `M3_COMPLETE_PROOF` → `M4_KERNEL_VERIFIED`.
- **Axis `N` (Novelty & Significance)**: `N0_UNREVIEWED` → `N1_KNOWN_REPRODUCTION` → `N2_ALTERNATIVE_PROOF` → `N3_CANDIDATE_ORIGINAL` → `N4_NOVELTY_CLEARED`.

**Explicit Clarification**: Tier-0 `SCORE_REPLAY_VERIFIED` certifies `E3` (the RI v0.5.4 ledger and metric replay are reproducible). It does **NOT** upgrade any mathematical claim to `M3` or `M4`.

---

## 2. Specific Corrections to Tier-0 Claims

| Tier-0 Claim / Artifact | Previous Tier-0 Label | Corrected `(E, M, N)` Profile | Correction Rationale |
|---|---|---|---|
| Elementary 8-line proof of $B_4 = 9$ (`(10,4)` impossibility) | Candidate original elementary proof | `(E2, M3, N1/N2 NOVELTY_PENDING)` | `[Wei2026]` (`Deg4Sharp.lean`) already proves $B_4 = 9$ without computer search using the same Hamming-layer symmetrization, difference identities, uniform pair codegree, and $3 \mid 14$ divisibility contradiction. Our triangle-free Mantel link ending ($|H| \le 48 < 50$) is at best an alternative ending (`N2`), not an original theorem. |
| Degree-7 lower bound baseline | Naive $21$ (`NAE_3(NAE_3∘NAE_3, K, K)`) | **Updated to $22$** (`(E2, M2, N1)`) | `[R2026]` (Tao Constant #37a) gives an explicit 8-bit weighted-degree-7 outer function yielding $(22, 7)$, independently verified locally via `verify22.py -> VALID`. |
| 97 symmetry-invariant MILP infeasibility runs (`group_search.py`, wreath/geometric sweeps) | "Exact MILP infeasibility" | `(E2, M1_SOLVER_REPORTED, N0)` | HiGHS did not export an independent branch-and-bound / VIPR / Farkas infeasibility certificate. Additionally, `group_search.py` previously mapped `res.status == 3` instead of SciPy's `res.status == 2` (`INFEASIBLE`), now fixed to `SOLVER_REPORTED_INFEASIBLE`. |
| Terwilliger SDP feasibility (`viol = 0.00e+00`) at `(10,4)` and `(15,5)` | "Exact feasible" | `(10,4)`: `(E2, M2_EXACT_CERTIFIED, N1)` (rational pseudo-solution verified); `(15,5)`: `(E2, M1_SOLVER_REPORTED, N1)` | Phase-1 LP `viol=0.00e+00` in double precision is numerical evidence (`M1`), not an exact rational PSD feasibility certificate (`M2`) unless the full rational moment matrix and rational PSD factorization are explicitly verified. |
| GPU RRR `1.90s` witness discovery vs Adam on `(9,4)` | "Outperforms Adam" | Witness validity: `(E2, M2_EXACT_CERTIFIED, N1)`; speed comparison: `(E1, M0_HEURISTIC, N0)` | Exact witness validity (`M2`, verified via integer Möbius) is separated from algorithmic speed comparison, which lacks multi-seed matched-budget benchmarking (`M0`). |
| 7 LP-extendable `(10,5)` seeds | "Extendable seeds" | `(E1, M0_HEURISTIC / LP_RELAXATION_FEASIBLE_ONLY, N0)` | LP relaxation feasibility does not imply Boolean extension existence; downgraded to candidate heuristics only. |

---

## 3. Tier-1 Strategic Re-Allocation (Adopted from Third-Party Expert Audit)

- **35%** Route A (P0): Non-uniform Weighted Boolean Composition Engine + Recursive Exponent $\alpha_{\mathrm{wc}}(F)$ Optimization.
- **30%** Route B (P0): Exact Combinatorial & Integer Obstructions for $(14, 5)$ (targeting sharp $B_5 = 13$) and $(20, 6)$.
- **20%** Route C (P1): Möbius-Compressed & Lazy-Constraint Exact Search + Checkable Certificates + `(13, 5)` `outerG9` Anatomy/Extension.
- **10%** Lean 4 (`v4.35.0-rc2`) + Comparator (`nanoda`, `con-ron`) + Pure-Integer Rational-Bracket Breakthrough Certificates.
- **5%** GPU Heuristics (strictly bounded; no blind 4-GPU sweeps).
