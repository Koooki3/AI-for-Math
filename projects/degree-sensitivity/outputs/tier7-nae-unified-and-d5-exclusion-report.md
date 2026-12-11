# Project A — Tier-7 Delivery Report: $\mathrm{NAE}_3$-Lifting Unification, Complete Hybrid Exclusion of $D = 5, w = (2^1, 1^{11})$, 23-Theorem 3-Kernel Lean 4 Suite, and Revised Manuscripts

- **Date:** 2026-12-11
- **Stage:** Tier-7 Complete (Private Local Repository Only — NO public push/submission)
- **Compute Used:** MLDA (`gpu51`) for 3-kernel Lean 4 verification, `RoundingSat` + `VeriPB 3.0.2` PB proof checking, and Tectonic PDF compilation; Local Windows/Python (`kooki`) for exact integer enumeration, High-Walsh Farkas synthesis, auto-generated LaTeX tables, and regression tests.

---

## 1. Executive Summary

Tier-7 executed every P0/P1/P2 objective from the Tier-6 mathematical review and achieved a major cross-track milestone uniting Track A (uniform degree-5 rigidity) and Track B (heterogeneous weighted composition):

1. **All 23 Exported Lean 4 Theorems Independently Verified Across 3 Kernels (`M4`)**:
   - Added **4 new theorems** (`19 → 23`):
     - `constant_weight_affine_subspace_dim_le` (`ConstantWeightAffine.lean`) — formally proves that any injective affine subspace $H \subseteq \mathbb{F}_2^n$ contained in a constant-weight-$k$ Hamming layer satisfies $\dim(H) \le k$ *(Tier-8 prose erratum fix: Lean `Challenge.lean` and Paper A Lemma 3.2 already stated `d ≤ k`; the initial Tier-7 prose report mistakenly transcribed `dim(H) = 0`)*.
     - `weighted_self_dualization_general` (`WeightedSelfDualAndNAE.lean`) — General Weighted Self-Dualization for arbitrary odd $D$, arbitrary even-weight heavy variables, and arbitrary unit-weight light variables.
     - `nae_lifting_forced_endpoints` (`WeightedSelfDualAndNAE.lean`) — $\mathrm{NAE}_3$-lifting of $D = 5, w = (2, 1^{11})$ to $(14, 5)$, forcing $F_1(e_j) = 1$, $F_0(\mathbf{1}) = 1$, $F_1(\mathbf{1}) = 0$, and $\exists k : F_0(\mathbf{1} - e_k) = 0$.
     - `nae_triple_replication_spectral_rigidity` (`WeightedSelfDualAndNAE.lean`) — exact triple-replication $z_{\{0,1\}\cup(T+3)} = z_{\{0,2\}\cup(T+3)} = z_{\{1,2\}\cup(T+3)} = u_T$, $z_{\{0\}} = z_{\{1\}} = z_{\{2\}} = 0$, $U_1 = -10$, $U_3 = 18$, $E_\Delta = 28 + R_\Delta$, $S_2(f) \ge 90$ (ruling out $e = 2$ unconditionally), $R_\Delta \le 2$ ($S_2 = 90$), and $R_\Delta \le 6$ ($S_2 = 91$).
   - **Verification Log:** `work/tier7-lean/mlda_3kernel_tier7.log` (`TIER7_3KERNEL_ALL_23_PASSED`, `Your solution is okay!`, `con-ron` accepted **21,323 declarations `--verified`**, `nanoda` accepted, `Lean v4.35.0-rc2` accepted; zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

2. **Major Breakthrough — Complete Hybrid (`M4`+`M2`) Exclusion of $D = 5, w = (2^1, 1^{11})$ ($\alpha^* \approx 1.645410$)**:
   - Reduces Track B's live open weighted composition frontier from **4 → 3 candidates**.
   - **Step 1 (`M4` Lean 4):** Unconditionally reduces any witness to a light-self-dual pair $(F_0, \Delta)$ with $e \in \{0, 1\}$, $U_1 = -10$, $U_3 = 18$, and even slack $R_\Delta \in \{0, 2, 4, 6\}$ (collapsing 7 pre-self-dual layer profiles to 2: Profile B $e=1, R_\Delta \le 2$ and Profile A $e=0, R_\Delta \le 6$).
   - **Step 2 (`M2` — `74 / 74` `VeriPB 3.0.2` UNSAT Proofs on MLDA):** Exhaustively certifies:
     - $R_\Delta = 0$ (`1` proof), $R_\Delta = 2$ (`6` proofs — eliminating **Profile B** completely), and $R_\Delta = 4$ (`7` proofs) are all UNSAT for the ternary cubic $\Delta$ alone.
     - At $R_\Delta = 6$, `15 / 16` anomaly-pattern subcases (`16` proofs, with `three_neg1` split losslessly into two $S_{10}$-symmetry halves `has0`/`no0`) are UNSAT; in the sole surviving pattern (`R1=2_R3=4_two_neg1`), `43 / 44` symmetry orbits of $\{t_1, t_2\}$ are UNSAT (`43` proofs); and in the sole surviving Orbit #41 (`t1=(0,1,3), t2=(0,2,3)`), $\Delta^*$ is **unique up to coordinate isomorphism** (`1` uniqueness proof under lossless $S_2(\{1,2\}) \times S_7(\{4..10\})$ lex breaking).
     - Archived log: `work/tier7-pb-d5/mlda_d5_complete_veripb.log` (`TIER7_D5_VERIPB_PASSED=74/74`, `TIER7_D5_COMPLETE_74_VERIPB_PASSED`; all 74 `.vpb.log` files verified locally).
   - **Step 3 (`M2` — Exact Integer High-Walsh Farkas Certificate):**
     - Archived certificate: `work/tier7-delta/orbit41_unique_delta_farkas_cert.json`.
     - Pure integer vector $c_{\mathrm{hi}} \in \mathbb{Z}^{386}$ (`382` nonzero) supported solely on odd Walsh degrees $7, 9, 11$ produces $Y = W_{\mathrm{hi}} c_{\mathrm{hi}} \in \mathbb{Z}^{2048}$ strictly orthogonal to all `638` odd degree-$\le 5$ Walsh characters ($W_{\le 5}^\top Y = 0$ verified via exact int64 FWHT), yielding the strict integer contradiction on the $y_0 = 0$ half-cube:
       $$\sum_{\substack{y \text{ fixed} \\ y_0 = 0}} Y(y) h_{F_0}(y) = 4068 > 2540 = \sum_{\substack{y \text{ free} \\ y_0 = 0}} |Y(y)| \qquad (\text{margin } +1528;\text{ full cube } 8136 > 5080).$$

3. **All Paper A & Paper B P0/P1 Mathematical Errata Resolved, Auto-Generated Tables Wired, and PDFs Recompiled**:
   - **Paper A** (`paper-A/main.pdf`, 185 KB): fixed P21 proof via Lemma 3.2 (`constant_weight_affine_subspace_dim_le`), simplified $S_2=89$ via $16|a| \le E_{\mathrm{even}}$, fixed inverted `Clean-Coordinate Subcase` vs `Full-Anomaly-Coverage Regime` terminology throughout, added auto-generated Appendix A (`paper-A/generated_manifolds_appendix.tex`), clarified Kasami–Tokura formalization scope.
   - **Paper B** (`paper-B/main.pdf`, 167 KB): fixed normalized bi-graded Krawtchouk identity, replaced manual Table 2 with auto-generated `paper-B/generated_landscape_table.tex` (fixing all conditional exponents and $(2^9,1^k)$ [$k\ge 2$] / $(3^9,1^k)$ [$k\ge 4$] thresholds), fixed $m \ge 2$ and $s_0(g_i)$ hypotheses, added Remark 2.3 distinguishing abstract `M4` Theorem 2.1 vs prose Corollary 2.2, and added complete Section 5 for $\mathrm{NAE}_3$-lifting + $D=5, w=(2,1^{11})$ exclusion.

---

## 2. Orthogonal Evidence Ledger (`E, M, N`)

| Artifact / Result | `E` (Engineering) | `M` (Mathematical Validity) | `N` (Novelty / Attribution) |
| :--- | :---: | :---: | :--- |
| 4 New Tier-7 Lean 4 Theorems (23 total) | Reproducible via `run_mlda_lean7.sh` | **`M4`** (3-kernel `con-ron` 21,323 decls + `nanoda` + Lean 4.35) | Original formalizations (`ConstantWeightAffine`, general `WeightedSelfDual`, `NAE3` lifting & triple replication) |
| $D = 5, w = (2^1, 1^{11})$ Complete Exclusion | `74` `.vpb.log` + JSON Farkas + unit test | **`M4` + `M2`** (Hybrid; OPB semantic bridge open) | Original exclusion of leading low-degree Track B candidate |
| 11-Vertex $(4, 5^{10})$ Closed 2-Manifold Impossibility | `audit_tier7_nae_lifting.py` (`418,714` nodes) | **`M3`** (exhaustive backtrack, 0 solutions) | Confirms 7-manifold completeness gap at $v=11$ |
| Paper A & Paper B Auto-Generated Tables & PDFs | `generate_paper_tables.py` + `compile_papers_tier7_mlda.sh` | Verified against exact bisection & JSON evidence | Eliminates manual transcription drift |
| Track A $B_5 \in \{13, 14\}$ | — | **OPEN** (Full-Anomaly-Coverage Regime on $S_2 \in \{90, 91\}$) | Open research frontier |
| Kushilevitz $\log_3 6$ Breakthrough | — | **OPEN** (3 live Track B candidates: `D=6 (3,1^13)`, `D=8 (2^8,1^5)`, `D=8 (2^8,1^6)`) | Open research frontier |

---

## 3. Explicit Epistemic Boundaries & Unverified Items

1. **OPB-to-Lean Semantic Bridge (`M2` vs `M4`)**: Neither the `74` new $D = 5, w = (2, 1^{11})$ `VeriPB 3.0.2` proofs nor the `746` historical Track A `VeriPB 3.0.2` proofs have been semantically bridged into Lean 4 yet; both are strictly reported as `M2_CERTIFIED`, never `M4`.
2. **Orbit #41 High-Walsh Farkas Check (`M2`)**: Independently verified in pure integer arithmetic (`tests/test_tier7_nae_and_papers.py` via exact int64 FWHT), not yet internalized into Lean 4.
3. **Open Problems**: Both $B_5 \in \{13, 14\}$ and breaking Kushilevitz's exponent $\log_3 6$ remain strictly **OPEN**.
4. **Peer Review**: Neither Paper A nor Paper B has undergone external human peer review; both remain strictly private working drafts.
