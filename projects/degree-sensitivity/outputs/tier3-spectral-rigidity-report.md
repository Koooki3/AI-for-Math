# Project A — DegreeSensitivity: Tier-3 Spectral & Antipodal Rigidity Report

- **Date**: 2026-12-10
- **Baseline Commit**: `62cbf85bec5040f27e0da8c565096181f67a9e0d` (Tier-2 clean checkpoint)
- **Privacy Status**: Strictly Private Local Research Artifact (no public push, no submission)
- **Global Problem Status**: $B_5 \in \{13, 14\}$ and Kushilevitz separation ($\alpha_0 = \log_3 6 \approx 1.63093$) remain **OPEN**.

---

## 1. Executive Summary of Tier-3 Verified Advances

1. **Competitor & Novelty Audit Completed (`docs/05-competitor-audit-towell26.md`)**:
   - Cloned and audited `queelius/boolean-degree-sensitivity` (Alexander Richard Towell, SIUE, v1.0.0–v1.5.0, HEAD `d700f495`).
   - Verified exact attribution: integral Walsh–Fourier scaling $z_T = 16\widehat{h}(T) \in \mathbb{Z}$, Parseval $\sum z_T^2 = 256$, and the Odd-Degree Self-Dualization Lemma (`selfdualization.md`) are properly attributed (`N1_PRIOR_ATTRIBUTED`) alongside `[SmotrovsZaicevs2026]` and `[Wei2026]`.
   - Confirmed `formal_verification: false` in Towell's archive and **zero occurrences** of our closed-form Antipodal Spectral Rigidity Identity $12(e+t) + (a-1)(a-2) + R = 30$, our unconditional bound $e+t \le 2$, our Even-Spectrum Triangle Inequality, or our automatic pointwise self-duality theorem at $S_2 = 89$.

2. **Six End-to-End 3-Kernel `M4_KERNEL_VERIFIED` Theorems in Lean 4 (`lean-m4/`)**:
   All six advertised theorems in `lean-m4/Challenge.lean` are proved in `lean-m4/Solution.lean` with **zero `sorry`**, **zero `native_decide`**, axioms restricted strictly to `[propext, Classical.choice, Quot.sound]`, and independently accepted by **`con-ron` (16,217 declarations `--verified`)**, **`nanoda`**, and the **default Lean 4 kernel** (`v4.35.0-rc2` + `lake comparator`):
   - `layer2_ge_85_deg5_dim14` ($S_2(f) \ge 85$, preserved historical certificate theorem)
   - `forced_antipode_deg5_dim14` ($f(\mathbf{1}^{14}) = \mathrm{true}$)
   - **`antipodal_defect_sum_le_two_deg5_dim14`**: $89 + S_{13}(f) \le S_2(f)$ (from $12(e+t) + (a-1)(a-2) + R = 30$)
   - **`layer2_ge_89_deg5_dim14`**: $S_2(f) \ge 89$ (defect graph $G_f \in \{E_{14}, K_2, 2K_2, P_3\}$)
   - **`self_dual_reduction_of_layer13_le_one_deg5_dim14`**: $S_{13}(f) \le 1 \implies \exists$ pointwise self-dual normalized $(14, 5)$ Boolean function (attributed to Towell `selfdualization.md`)
   - **`layer2_eq_89_forces_self_dual_deg5_dim14`**: Every normalized $(14, 5)$ Boolean function with $S_2(f) = 89$ is **automatically pointwise self-dual** ($f(\mathbf{1}-x) = 1 - f(x)$) via our Even-Spectrum Triangle Inequality + Walsh–Schwartz–Zippel support bound!

3. **Pure-Algebra `240 → 29 → 12` Layer Profile Collapse (`EvenSpectrumRigidity.lean`)**:
   - Zero floats, zero LP/SDP certificates:
     - `240 → 29` via exact Parseval energy + Antipodal Spectral Rigidity ($e + t \le 2$).
     - `29 → 12` via our two newly derived pure-integer inequalities:
       1. **Even-Spectrum Triangle Inequality**: $16|a| + \mathbf{1}[a > 0 \wedge t \ge 1] \le 28 + 6a - 12e - 4t$ (eliminates 16 of 29 profiles, collapses $S_2 = 89$ to the unique profile $(89, 218, 258, 268)$, and collapses $S_{13} = 2$ to only `(91, 231, 287, 274)` and `(91, 232, 296, 310)`).
       2. **Local Antipodal Incidence Bound**: $t \ge 1 \implies 16 \le 2 A_4 + R$ (eliminates `(90, 225, S_13=1, a=0)`).

4. **Elimination of `P21` (`(91, 232, 296, 310)`, $S_{13}=2, a=0$) (`M3_PROVED` conditional on Kasami–Tokura 1970)**:
   - Combining Kasami–Tokura's weight spectrum of $\mathrm{RM}(4, 14)$ ($\mathrm{wt}(\bar{g}) \in \{1024, 1152, 1280\} \implies \mathrm{wt}(\bar{g}) = 1024 \implies E_{\mathrm{even}} = 16, R_2 = R_4 = 0$) with an elementary 10-line simple-graph degree obstruction (forcing an 8-edge simple graph on 12 vertices with all degrees in $\{0, 4, 8\}$, which does not exist).
   - For the sole remaining $S_{13}=2$ profile `P19` (`(91, 231, 287, 274)`, $a=1, R \le 6$), Kasami–Tokura uniquely pins $\mathrm{wt}(\bar{g}) = 1536$, $E_{\mathrm{even}} = 24$, $R_2 + R_4 = 4$, and $R_{\mathrm{odd}} \le 2$.

5. **Critical Negative / Audit Results Preserved**:
   - **Floating-Point Terwilliger PSD Over-Cutting Caught (`M0` rejected)**: `attack_tier3_29_profiles_psd.py` with floating-point cutting planes (`eig_tol = -1e-7`) falsely flagged 13 profiles (including `P09 (90,226,SD)`, `P19`, `P21`, `P06`, `P18`, `P20`, `P22`) as infeasible. Exact integer-quantized eigenvector audits (`certify_s13_eq_2_terwilliger_exact.py`, `scale_int = 1000`, `eig_tol = -1e-4`) confirmed `P09` converges to `-3.46e-5` (feasible!) and none of the 8 probed profiles yielded an exact Farkas contradiction. **Zero floating-point PSD claims are used in our theorems or manuscript.**
   - **`w = (2, 1^{11}), D = 5` Cubic Derivative Audit (`M2` bounds + `M1` solver boundary)**:
     - Independently verified exact Parseval energy bound $24 \le \sum u_T^2 \le 44$ and dual-graph incidence identities (`r_i = deg_a(i) = deg_b(i)`, `u_{ij} = b_{ij} - a_{ij}`, `sum_k u_{ijk} = 2 - a_{ij} - b_{ij}`).
     - Un-capped cubic $\Delta \in \{-1, 0, 1\}$ OPB (`1,111` binary vars) is **SATISFIABLE** (RoundingSat found an explicit degree-3 solution with `E_a = E_b`, `|supp| = 1088`, `energy = 34`), which violates Layer-4/Layer-7 support caps (`23 > 13`) and has **no** degree-$\le 5$ LP lift to $F_0$ (`0.25s`).
     - Adding exact Layer-$3, 4, 7, 8$ support caps (`2,101` binary vars) resulted in `UNKNOWN` within 45s (HiGHS) / 120s (RoundingSat); honestly recorded as unresolved (`M1_BOUNDED_SEARCH_INCONCLUSIVE`).

6. **Private Publication-Standard Manuscript Drafted**:
   - `paper/main.tex` + `paper/references.bib`: *Spectral and Antipodal Rigidity of Degree-Five Boolean Functions* (traditional math structure, verified references, LMS/SIAM 2026 compliant AI disclosure, strictly private).

---

## 2. Orthogonal `(E, M, N)` Evidence Matrix

| Claim / Artifact | E (Engineering) | M (Mathematical) | N (Novelty) |
|---|---|---|---|
| `forced_antipode_deg5_dim14` | `E3_REPRODUCIBLE` | `M4_KERNEL_VERIFIED` (3 kernels) | `N2_CANDIDATE_ORIGINAL_FORMALIZATION` |
| `antipodal_defect_sum_le_two_deg5_dim14` & `12(e+t)+(a-1)(a-2)+R=30` | `E3_REPRODUCIBLE` | `M4_KERNEL_VERIFIED` (3 kernels) | `N2_CANDIDATE_ORIGINAL` |
| `layer2_ge_89_deg5_dim14` | `E3_REPRODUCIBLE` | `M4_KERNEL_VERIFIED` (3 kernels) | `N2_CANDIDATE_ORIGINAL_FORMALIZATION` |
| `self_dual_reduction_of_layer13_le_one_deg5_dim14` | `E3_REPRODUCIBLE` | `M4_KERNEL_VERIFIED` (3 kernels) | `N1_PRIOR_ATTRIBUTED` (Towell `selfdualization.md`) |
| `layer2_eq_89_forces_self_dual_deg5_dim14` & `240 → 29 → 12` | `E3_REPRODUCIBLE` | `M4_KERNEL_VERIFIED` (3 kernels) | `N2_CANDIDATE_ORIGINAL` |
| `P21` (`91, 232, S_13=2, a=0`) elimination | `E2_SCRIPT_VERIFIED` | `M3_PROVED` (Kasami–Tokura 1970 + 8-edge graph proof) | `N2_CANDIDATE_ORIGINAL` |
| `P19` (`91, 231, S_13=2, a=1`) pinning (`E_even=24, R_odd<=2`) | `E2_SCRIPT_VERIFIED` | `M3_PROVED` (Kasami–Tokura 1970) | `N2_CANDIDATE_ORIGINAL` |
| `w=(2, 1^{11})` cubic energy bound $\sum u_T^2 \le 44$ & SAT un-capped $\Delta$ | `E3_REPRODUCIBLE` | `M2_EXACT_CERTIFIED` (bounds); `M1` (capped PB timeout) | `N2_CANDIDATE_ORIGINAL` |
| Floating-point Terwilliger PSD (`eig_tol=-1e-7`) kills | `E2_LOGGED` | `M0_REJECTED_NUMERICAL_ARTIFACT` | N/A (negative audit result) |

---

## 3. Tier-4 Next Research Priorities

1. **Close `P19` (`(91, 231, S_13=2, a=1, R_2+R_4=4, R_odd<=2)`) & Formalize `S_13(f) ≤ 1` in Lean 4**:
   - Eliminating `P19` (alongside formalizing `P21` and Kasami–Tokura for `r=4, m=14`, or a direct original-basis Fourier proof without Kasami–Tokura) completes the **first unconditional, premise-free, Lean-4-verified reduction of $B_5 = 13$ to only the 3 self-dual profiles $S_2 \in \{89, 90, 91\}$**!
2. **Eliminate the Self-Dual $S_2 = 89$ (`R = 4`, $2K_2$ or $P_3$ defect graph) & $S_2 = 90$ (`R = 16`, $K_2$ defect graph) Branches**:
   - At $S_2 = 89$, `R = 4` means **at most TWO** odd Fourier coefficients across ALL `14 + 364 + 2002 = 2380` odd supports can depart from `{1,2}, {-1,0}, {0,1}`! Combine with exact mod-2 / mod-4 congruences and Booleanity convolution $(z * z)(S) = 0$!
3. **Close `w = (2, 1^{11}), D = 5` (100% Degree-5 Weighted Composition No-Go Theorem)**:
   - Add exact Booleanity coupling / low-layer Möbius variables for $F_0$ directly or symmetry-break $G_a, G_b$ on the 28-edge degree sequences with $\sum (r_i - 6)^2 \le 22$ to get a `VeriPB 3.0.2` UNSAT proof (or a `(14, 5)` Kushilevitz breakthrough!).
4. **Explore `D = 8, w = (2^8, 1^6)` (`s = 30`, breaks Kushilevitz)** as a parallel constructive breakthrough branch.
