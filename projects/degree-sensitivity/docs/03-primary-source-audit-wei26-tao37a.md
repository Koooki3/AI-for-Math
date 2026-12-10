# Project A Primary-Source Audit: `exusiaiwei/degree-sensitivity-lean`, `[R2026]`, `[Kos2026]`, and Tao Constant #37a

- **Audit Date**: 2026-12-10
- **Scope**: Direct source-level inspection of local clones/snapshots inside `projects/degree-sensitivity/work/`:
  - `work/ref-degree-sensitivity-lean` (`https://github.com/exusiaiwei/degree-sensitivity-lean`, toolchain `leanprover/lean4:v4.35.0-rc2`)
  - `work/ref-r2026-deg7-sens22` (`https://github.com/rexmhall09/c37-degree7-sensitivity22`, verified locally via `python -I verify22.py -> VALID`)
  - `work/tao_37a.html` (`https://teorth.github.io/optimizationproblems/constants/37a.html`)

---

## 1. Corrected Ground-Truth Frontier Table ($B_d := \max\{s(f) : \deg(f) \le d\}$)

| Degree $d$ | Verified Lower Bound ($M$-level) | Reported Upper Bound ($M$-level) | Threshold to Beat Kushilevitz ($\log_3 6 \approx 1.63093$) | Primary Sources & Notes |
|---:|---:|---:|---:|---|
| 2 | 3 (`M4`, `NAE_3`) | 3 (`M4`, sharp) | — | `[NW95]`, `[Wei2026]` |
| 3 | 6 (`M4`, Kushilevitz) | 6 (`M4`, sharp) | — | `[NW95]`, `[HKP2011]`, `[Wei2026]` |
| 4 | 9 (`M4`, `NAE_3 ∘ NAE_3`) | 9 (`M4`, sharp) | 10 (eliminated) | `[Kos2026]` (479-leaf VIPR), `[Wei2026]` (`Deg4Sharp.lean`, zero-search algebraic) |
| **5** | **13** (`M4`, `outerG9(NAE_3, NAE_3, 1^7)`) | **14** (`M4`, `[Wei2026]`) | **14** ($\log_5 14 \approx 1.63974$) | **Exact open gap $\{13, 14\}$!** Resolving $(14,5)$ either breaks Kushilevitz or settles $B_5 = 13$ sharply. |
| **6** | **18** (`M2/M4`, `K ∘ NAE_3`) | **20** (`M4`, `[Wei2026]`) | **19** ($\log_6 19 \approx 1.64331$) | Open gap $\{18, 19, 20\}$; **two** values ($19, 20$) beat Kushilevitz. |
| **7** | **22** (`M2` verified locally, `[R2026]`) | **28** (`M4`, `[Wei2026]`) | **24** ($\log_7 24 \approx 1.63315$) | `[R2026]` 8-bit weighted-degree-7 outer function `G(K, K, NAE_3, NAE_3, 1^4)` beats naive `NAE_3(NAE_3∘NAE_3, K, K) = 21`. |
| **8** | **27** (`M2`, `NAE_3^{\circ 3}` / `K(NAE_3, ...)` — check weighted!) | **36** (`M4`, `[Wei2026]`) | **30** ($\log_8 30 \approx 1.63563$) | Large gap $\{27..36\}$; weighted composition may improve lower bound immediately. |
| **9** | **36** (`M2`, `K ∘ K`) | **46** (`M4`, `[Wei2026]`) | **37** ($\log_9 37 \approx 1.64345$) | Large gap $\{36..46\}$; **ten** values ($37..46$) beat Kushilevitz. |

> **Critical Semantic Distinction (from `Challenge.lean` lines 49–57)**:
> `degSensitivityExponent` is the asymptotic uniform-big-$O$ infimum $\inf\{\alpha : \exists C>0,\; \forall f,\; s(f) \le C\deg(f)^\alpha\}$, whereas Tao's $C_{37} = \sup_{\deg(f)>1} \log s(f)/\log\deg(f)$. Any normalized witness $(s, d)$ with $f(0)=0, f(e_i)=1$ for $i=1..s$ and $\deg(f) \le d$ implies BOTH $\log_d s \le C_{37}$ AND (via iterated composition `iterCompose`) $\log_d s \le \text{degSensitivityExponent}$.

---

## 2. Architecture & Proof-Technique Audit of `[Wei2026]` (`degree-sensitivity-lean`)

### 2.1 Trust & Verification Pipeline
- **Toolchain**: `leanprover/lean4:v4.35.0-rc2` (`Mathlib` rev `v4.35.0-rc2`), which bundles `lake comparator`, `leanexport`, `leanchecker`, `nanoda_bin`, and `con-ron`.
- **Comparator Surface**: `Challenge.lean` (137 lines, 13 theorems) matched against `Solution.lean` via `comparator.json`, permitting ONLY `[propext, Quot.sound, Classical.choice]`, zero `sorry`, zero `native_decide`.
- **Kernel-Checked Witness Engine (`WitnessEngine.lean`)**: Represents truth tables as complete binary trees (`BoolTree n`, `CubeTree n`) with linear call-by-name `O(n 2^n)` Fast Möbius Transform (`node lo.mobius (hi.sub lo).mobius`) and `checkWeightedDegList` so `by decide` verifies weighted-degree outer functions inside the Lean kernel without thunk duplication.
- **Kernel-Checked LP/PSD Engine (`IntTrieVerifier.lean`, `TerwilligerPSD.lean`)**:
  - Balanced binary trees (`BinTree`) of pure-integer Farkas steps merged into sparse binary tries (`IntTrie`) with depth $\le 35$, avoiding `maxRecDepth` blowup in Lean / `nanoda` / `con-ron`.
  - Elementary inductive SOS proof of $0 \le w^T \tilde{B}^{(k)} w$ via coordinate-pair antisymmetrization $g_{u,v}(z) = g(z|_{u=1,v=0}) - g(z|_{u=0,v=1})$.

### 2.2 Why `[Wei2026]` Succeeded at $(15,5), (21,6), (29,7), (37,8), (47,9)$ — and Exact Gaps at $(14,5)$ and $(19,6)/(20,6)$
1. **Pure Subset-$J$ Terwilliger LP Farkas** (no PSD, no graph theory):
   - Directly refutes $(29, 7)$ ($J=[5..9]$, 361 multipliers), $(37, 8)$ ($J=[3, 5..15]$, 1044 multipliers), and $(47, 9)$ ($J=[5..13, 17]$, 1077 multipliers).
   - **Key lesson**: Subset-$J$ binomial-basis LP is vastly more compact than full joint $(i, j, t)$ Terwilliger LP, and avoids the redundant-equality numerical pitfalls we encountered in Tier-0!
2. **Terwilliger LP/PSD + Exact Integer SOS Rigidity + Forbidden Prime-Regular Graph** (`RigidityMoments.lean`, `PrimeRegGraph.lean`, `Deg5WorldRecord.lean`, `Deg6WorldRecord.lean`):
   - At $(15, 5)$: Step 1 LP forces unique $S_7$ profile; restricting $x_i = 0$ to $m = 14$ with $L_2 = \binom{14}{2} = 91$ forces uniform $D_3(i) = 56$; Step 3 LP forces $m(3,3,2) - m(3,4,3) \le 5/39$, giving
     $$\sum_{|P|=2}(\text{pairDeg}_3(P) - 8)^2 + 3\sum_{|Q|=4}(2f(Q) - \text{quadDeg}_3(Q) + 2)^2 = 0.$$
     The complement of the weight-3 link graph is a **5-regular, triangle-free, induced-$2K_2$-free** graph on $m = 3\cdot 5 - 1 = 14$ vertices — impossible by `PrimeRegGraph.lean`!
   - At $(21, 6)$: Steps 1–2 LP force $p_2 = p_{19} = p_{20} = 1, p_{21} = 0$, $839 \le S_3 \le 842$; Step 3a PSD+LP eliminates $S_3 \in \{839, 841, 842\}$; Step 3b PSD+LP forces the identical SOS rigidity with $d_0 = 12$ on $m = 20$ vertices $\implies$ **7-regular, triangle-free, induced-$2K_2$-free** graph on $3\cdot 7 - 1 = 20$ vertices — impossible by `PrimeRegGraph.lean`!
   - **Exact Bottleneck at $(14, 5)$ and $(20, 6)$**:
     - The `PrimeRegGraph` rigidity argument critically requires **$p_2 = 1$** (all weight-2 inputs equal 1) so that the weight-3 zeros define a 2-design/link graph whose complement has uniform degree $r$ and is triangle-free & $2K_2$-free.
     - At $(14, 5)$ and $(20, 6)$, the 2-point Terwilliger LP/PSD relaxation allows $p_2 < 1$ (and non-unique $S_3$). Therefore, proving $B_5 = 13$ (or $B_6 \le 19$) requires **either** (i) stronger algebraic/combinatorial inequalities (e.g., 3-point correlations, discrete derivative $\partial_i f \in \{-1, 0, 1\}$ of degree $\le d-1$, coordinate-restriction coupling between $f|_{x_i=0}$ and $f|_{x_i=1}$, or higher-order Möbius integrality cuts) that narrow $(p_2, S_3)$ or refute $(14,5)$ directly, **or** (ii) explicit branch-and-bound / SAT / MILP exact refutation with checkable certificates, **or** (iii) finding a witness!

---

## 3. Novelty & Identity Audit of Our Tier-0 $B_4 = 9$ Proof

- `[Wei2026]` (`Deg4Sharp.lean`) proves $B_4 \le 9$ without computer search by:
  1. Univariate symmetrization forcing unique layer sums $p(2)=1, p(5)=0, p(8)=1, p(10)=0$ and $S_3 = 70$;
  2. Elementary difference identities on weight-2/4 layers forcing uniform pair codegree $K$ of the weight-3 zeros;
  3. Divisibility contradiction $45K = 210 \implies 3 \mid 14$.
- Our Tier-0 sketch used the same symmetrization profile + 3-uniform hypergraph codegree / triangle-free Mantel link bound ($|H| = 10e - \sum d_u^2 \le 48 < 50$).
- **Audit Ruling**: **Reclassify Tier-0 $B_4 = 9$ as `N1_KNOWN_REPRODUCTION` / `N2_ALTERNATIVE_PROOF` (`NOVELTY_PENDING`)**. Do NOT count it as an original breakthrough theorem.

---

## 4. Anatomy of Weighted-Composition Witnesses (`[Wei2026]` & `[R2026]`)

Both state-of-the-art non-trivial low-degree witnesses share the EXACT same structural paradigm:
1. **`[Wei2026]` $(13, 5)$**: 9-bit outer function `outerG9` with weights $w = (2, 2, 1, 1, 1, 1, 1, 1, 1)$, weighted degree $\deg_w(\text{outerG9}) \le 5$, composed with `(NAE_3, NAE_3, x_6..x_12)` $\implies s = 3+3+7 = 13$.
2. **`[R2026]` $(22, 7)$**: 8-bit outer function `G` (`0x11180530f35fe7778111a355c533e7778111c533a355e7778111035f053f777e`) with weights $w = (3, 3, 2, 2, 1, 1, 1, 1)$, weighted degree $\deg_w(G) \le 7$, composed with `(K, K, NAE_3, NAE_3, x_19..x_22)` $\implies s = 6+6+3+3+4 = 22$.

### Strategic Implication for Tier-1 (Route A — 35% Allocation)
- The search space for an $m$-bit outer function ($m \in [5, 11]$) is only $2^m = 32..2048$ truth-table variables, compared to $2^{14} = 16,384$ or $2^{24} = 16,777,216$ for direct search!
- Moreover, ANY outer Boolean function $F : \{0, 1\}^m \to \{0, 1\}$ with $F(0) = 0, F(e_i) = 1$ defines a **continuous recursive weighted-composition exponent**:
  $$\alpha_{\mathrm{wc}}(F) := \sup_{w \in \mathbb{R}_{>0}^m} \left\{ \alpha > 0 : \sum_{i=1}^m w_i^\alpha \ge \left(\max_{S : \hat{F}(S) \ne 0} \sum_{i \in S} w_i\right)^\alpha \right\},$$
  because substituting iterates of $F$ (or optimal lower-degree gadgets) with asymptotic degrees proportional to $w_i$ yields a sequence of Boolean functions with $\log s / \log \deg \to \alpha_{\mathrm{wc}}(F)$!
- Systematically searching weighted-degree outer functions + optimizing $\alpha_{\mathrm{wc}}(F)$ + testing direct 1-bit extensions of `outerG9` (e.g., $m=10$, weights $(2,2,1^8)$, $\deg_w \le 5 \implies (14,5)$!) is our highest-leverage immediate attack.
