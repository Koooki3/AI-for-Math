# Competitor & Novelty Audit: Towell (`queelius/boolean-degree-sensitivity`, v1.0.0–v1.5.0)

- **Audit Date**: 2026-12-10
- **Repository**: `https://github.com/queelius/boolean-degree-sensitivity`
- **Audited Local Snapshot**: `work/ref-towell-boolean-degree-sensitivity/`
- **HEAD Commit**: `d700f49545d2aa93b1de54047b0e27d43b1dc251` (2026-11-06, `Merge pull request #1 from queelius/v1.5.0-sources`)
- **Author**: Alexander Richard Towell (Southern Illinois University Edwardsville, ORCID `0000-0001-6443-9897`), with explicitly disclosed substantial OpenAI Codex assistance.
- **Additional Prior Literature Credited**: Juris Smotrovs & Jurijs Zaicevs (Theory Days slides, April 26, 2026, slide 18; crediting I. Stepanovs for earlier layer-statistic computations on 14-variable degree-5 Boolean functions).

---

## 1. Exact Scope & Verified Status of Towell's Program

From direct inspection of `README.md`, `REPORT.md`, `CONTRIBUTION.json`, `verification/PUBLIC-ZENODO-v1.2.0.json`, `supplements/no-free-residual-six/REPORT.md`, and `source/.research/attempts/009-parent-analysis/selfdualization.md`:

1. **Global Problem Status**: `OPEN` (`"global_problem_status": "OPEN"`). Neither a $(14, 5)$ Boolean construction nor an unconditional proof of $B_5 = 13$ is achieved.
2. **Formal Verification Status**: **None** (`"formal_verification": false`, `"human_peer_review": false`). All evidence consists of Python/SAT/LRAT verification packets and AI-reviewed Markdown notes.
3. **Working Normal Form (Inherited Unformalized Premise)**:
   - Nearly all public packets operate strictly inside the **self-dual empty-pair representative**:
     $$f(\mathbf{1} - x) = 1 - f(x), \qquad S_2(f) = 91 \quad (f(e_i + e_j) = 1 \text{ for all } i < j),$$
     with odd Fourier layer sums $A_1 = 16, A_3 = -104, A_5 = 104$ and even sums $A_0 = A_2 = A_4 = 0$.
   - Inside this branch, Towell classifies 73 negative-quintic magnitude patterns; by v1.5.0 (checkpoint 1534), 46 are conditionally excluded (via 6,871+ LRAT certificates + written reductions) and **27 patterns remain open** (20 with residual $\le 6$ and union 14; 7 with residual $8$–$12$).
4. **Key Mathematical Mechanism Found in `source/.research/attempts/009-parent-analysis/selfdualization.md`**:
   - **Odd-Degree Self-Dualization Lemma**: If $f : \{0,1\}^n \to \{0,1\}$ has odd real multilinear degree $\le d$, satisfies $f(0) = 0, f(\mathbf{1}) = 1, f(e_j) = 1$ for all $j$, and $S_{n-1}(f) \le 1$ (at most one complementary unit input $\mathbf{1} - e_j$ has $f(\mathbf{1} - e_j) = 1$), then choosing $i$ to be that unique coordinate (or any coordinate if $S_{n-1}(f) = 0$) and setting
     $$F_i(x) = f(x) + (1 - x_i)\bigl(1 - f(x) - f(\mathbf{1} - x)\bigr)$$
     yields a Boolean, **self-dual** function ($F_i(x) + F_i(\mathbf{1} - x) = 1$) of multilinear degree $\le d$ preserving $F_i(0) = 0$ and $F_i(e_j) = 1$ for all $j$.
   - *Attribution*: Towell explicitly notes primary literature is being checked and makes no novelty claim for this transformation. If we formalize or apply this lemma in our proof chain, we **must** cite Towell (`selfdualization.md`) and attribute the technique cleanly rather than claiming it as our invention.
   - *Premise Gap in Towell's Archive*: `selfdualization.md` invokes an unbundled historical "twelve profiles" reduction (with `B14 = 1` and two `B13 = 2` profiles `(91, 231, 287, 274)` and `(91, 232, 296, 310)` claimed excluded in `attempt008`) and leaves the reduction from arbitrary $(14, 5)$ functions to the self-dual empty-pair representative unformalized and un-replayed in public packets.

---

## 2. Overlap & Novelty Audit Matrix (Project A vs. Wei & Towell)

| Result / Technique | Wei (`degree-sensitivity-lean`) | Towell (`boolean-degree-sensitivity`) | Project A (Current Status) | Orthogonal Novelty Classification |
|---|---|---|---|---|
| Integral Fourier scaling $z_T = 16\widehat{h}(T) \in \mathbb{Z}$, Parseval $\sum z_T^2 = 256$ | Not primary focus | Used throughout (explicitly no priority claimed; classical RM/Nisan-Szegedy consequence) | Independently verified & being formalized in Lean 4 | `N1_KNOWN_TECHNIQUE` (must cite classical + Towell) |
| **Forced Antipode Theorem** ($f(\mathbf{1}^{14}) = 1$) | Not proved in public repo (`B_5 <= 14` only) | Assumed as unbundled inherited premise (`B14 = 1`) from earlier layer reduction | **End-to-end 3-kernel Lean 4 `M4_KERNEL_VERIFIED`** | `N2_CANDIDATE_ORIGINAL_FORMALIZATION` (first end-to-end formal proof; check Smotrovs–Zaicevs slides for prior unformalized claim) |
| **Antipodal Spectral Rigidity Identity** $12(e+t) + (a-1)(a-2) + R = 30$ & unconditional bound $e+t \le 2$ ($S_2 - S_{13} \ge 89$) | Absent | **Absent** (0 hits across all 580+ audited files; Towell's slack is only written inside fixed self-dual empty-pair branch) | SymPy/Python verified (`M2`); Lean 4 `M4` formalization in progress | `N2_CANDIDATE_ORIGINAL` (closed-form elementary proof unifying $S_2, S_{13}, A_0$, and spectral slack $R$ without LP/profile enumeration) |
| Odd-Degree Self-Dualization Lemma ($S_{n-1} \le 1 \implies \exists$ self-dual $F_i$) | Absent | Present in `source/.../selfdualization.md` (unformalized) | To be cited & optionally formalized in Lean 4 | `N1_PRIOR_ATTRIBUTED` (cite Towell `selfdualization.md`; Lean formalization is infrastructure/certification) |
| Elimination of $S_{13} = 2$ profiles ($e=0, t=2, R \le 6$) | Absent | Claims 2 profiles (`a \in \{0,1\}`) excluded via unbundled `attempt008` | To be proved unconditionally for **all 6** $t=2$ profiles with exact / Lean certificates | `N2_CANDIDATE_ORIGINAL` if proved cleanly & formally without unbundled premises |
| $D = 5$ Weighted Composition No-Go & `w=(2,1^{11})` cubic Fourier bound $\sum u_T^2 \le 44$ | Absent | Absent (Towell does not study weighted compositions) | 4,341/4,342 ruled out; unique target `w=(2,1^{11})` under exact cubic Fourier attack | `N2_CANDIDATE_ORIGINAL` |
| End-to-end Lean 4 + 3-kernel (`con-ron`, `nanoda`, Lean) + Comparator verification of $B_5$ structural reductions | Only $B_4 = 9$, $B_5 \le 14$, $(13, 5)$ witness | **None** (`formal_verification: false`) | Active `lean-m4` verified suite | Strongest formal-verification differentiation in the field |

---

## 3. Strategic Research Conclusions for Tier-3

1. **Zero Premise Duplication**: Do **not** claim integral Fourier coefficients, Parseval $\sum z_T^2 = 256$, or the Odd-Degree Self-Dualization Lemma as our inventions. Cite classical Fourier/Reed-Muller theory, `[SmotrovsZaicevs2026]`, `[Wei2026]`, and `[Towell2026]` accurately.
2. **Highest-Value Unclaimed Formal & Mathematical Niche**:
   - Formalize **Antipodal Spectral Rigidity** (`12(e+t) + (a-1)(a-2) + R = 30`, `e+t <= 2`, `S_2 >= 89`, `R <= 6` when `e+t = 2`) end-to-end in Lean 4 (`M4_KERNEL_VERIFIED`, 3 kernels, standard axioms only).
   - Independently resolve the **6 profiles with $t = S_{13} = 2$** (and the two non-empty-pair self-dual profiles $S_2 = 89$ (`R = 4`) and $S_2 = 90$ (`R = 16`)) via clean mathematical/certified proofs — which, together with Forced Antipode + Antipodal Spectral Rigidity + Self-Dualization, yields the **first self-contained, premise-free, formally verified reduction** of the entire $(14, 5)$ existence problem down to the single self-dual empty-pair profile `(91, 234, 312, 364)`!
   - Simultaneously complete the **100% $D = 5$ Weighted Composition No-Go Theorem** by resolving `w = (2, 1^{11})` using the exact cubic derivative Fourier energy bound $\sum u_T^2 \le 44$.
