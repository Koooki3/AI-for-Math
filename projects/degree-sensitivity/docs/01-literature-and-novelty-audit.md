# Literature & Live Novelty Audit: Sensitivity vs. Real Polynomial Degree

- **Audit Date**: 2026-12-10
- **Scope**: Primary literature, open problem registries, and 2025–2026 developments for Boolean sensitivity $s(f)$ vs. real multilinear degree $\deg(f)$.

## 1. Primary Literature Comparison (`WHY / HOW / WHAT / Overlap / Boundary`)

| Source | WHY (Problem) | HOW (Method) | WHAT (Verified Result) | Overlap / Boundary for Our Project |
|---|---|---|---|---|
| **Nisan & Szegedy (1994)**, *Comp. Complexity* 4(4):301–313 | Relate real polynomial degree $\deg(f)$ to $bs(f)$, $s(f)$, and relevant variables | Univariate Minsky-Papert symmetrization + Markov derivative inequality | Proved $bs(f) \le 2 \deg(f)^2$ (later tightened to $\deg(f)^2$) and junta bound $O(2^d \cdot d)$ | Baseline symmetrization framework; leaves asymptotic exponent $\alpha^* \in [\log_3 6, 2]$ open. |
| **Kushilevitz (1995)**, footnote 1 in Nisan-Wigderson | Construct maximal separation $s(f) \gg \deg(f)$ | 6-variable hemi-icosahedral ($A_5$-invariant) gadget $(6, 3, 6)$ + iterated composition | Proved $B_3 \ge 6$ and $\alpha^* \ge \log_3 6 \approx 1.63092975$ | **31-year record lower bound** to beat; provides key structural clue (2-transitive group invariance & design-like degree-3 support). |
| **Tal (2013)**, *ITCS* | Behavior of complexity measures under Boolean function composition | Composition identities + set-packing integrality gap | Tightened $bs(f) \le \deg(f)^2$ (factor-2 improvement), hence $\alpha^* \le 2$ | Establishes quadratic upper bound $s(f) \le bs(f) \le \deg(f)^2$ (constant $1$ asymptotically). |
| **Chiarelli, Hatami & Saks (2018/2020)** | Tight bound on relevant variables of degree-$d$ Boolean functions | Monomial-degree weighting scheme | Every degree-$d$ Boolean function depends on $\le 6.614 \cdot 2^d$ variables | Bounds ambient dimension but does not tighten $B_d$ polynomially. |
| **Huang (2019)**, *Annals of Mathematics* | Sensitivity Conjecture (lower bound on $s(f)$ in terms of $\deg(f)$) | Signed hypercube adjacency matrix + Cauchy interlacing | Proved $s(f) \ge \sqrt{\deg(f)}$ (opposite direction: $\deg(f) \le s(f)^2$) | Opposite direction from our problem ($s(f)$ vs. $\deg(f)^{\alpha}$ upper bound / separation). |
| **Wellens (2020/2022)**, *Discrete Analysis* | Refine junta size and $bs(f)/\deg(f)^2$ constants | Generalized CHS weighting + univariate symmetrization LP | Constant-factor improvement on $bs(f) \le c \cdot \deg(f)^2$ and junta bounds | Provides univariate symmetrization LP upper bounds baseline for low $d$. |
| **OpenAI (2026-09)** | Sensitivity vs. **Block Sensitivity** | Superquadratic separation construction | Improved $bs(f)$ vs. $s(f)$ | **Distinct problem** (block sensitivity, NOT real polynomial degree). Explicitly excluded from overlap. |
| **Zichao Wei (2026-11-26)**, `exusiaiwei/degree-sensitivity-lean` | Sharp low-degree bounds $B_d$ & Lean 4 formalization for Tao Constant #37a | Boolean-lattice Möbius inversion, pure-integer Terwilliger LP/PSD certificates, SOS rigidity, forbidden subgraphs | Proved exact $B_2=3, B_3=6, B_4=9$; constructed $(13,5)$ witness; tightened upper bounds to $B_5 \le 14, B_6 \le 20, B_7 \le 28, B_8 \le 36, B_9 \le 46$; recovered $\alpha^* \ge \log_3 6$ | **Immediate live SOTA baseline (Nov 2026)**. Closes $d=4$ completely; leaves **$B_5 \in \{13, 14\}$**, **$B_6 \in \{18, 19, 20\}$**, **$B_7 \le 28$**, and **$\alpha^* > \log_3 6$** wide open! |

## 2. Novelty & Bottleneck Diagnosis (2026-12-10)

1. **Zero wasted work on $d \le 4$**: $B_2=3, B_3=6, B_4=9$ are already sharp and formally verified. We use $(3,2), (6,3), (9,4), (13,5)$ strictly as sanity-check regression benchmarks for our exact verifiers and dual bounds.
2. **Highest-leverage open targets**:
   - **Target 1 ($d = 5$ resolution)**: Decide whether $B_5 = 14$ (breaks Kushilevitz immediately: $\log_5 14 \approx 1.63974 > 1.63093$) or $B_5 = 13$ (strictly improves Wei Nov 2026 $B_5 \le 14$ to exact sharp equality).
   - **Target 2 ($d = 6$ breakthrough or tightening)**: Search for $(19, 6)$ or $(20, 6)$ (breaks Kushilevitz: $\log_6 19 \approx 1.6433$, $\log_6 20 \approx 1.6719$), or tighten $B_6 \le 20$ via stronger algebraic / Terwilliger / integer / 3-point constraints.
   - **Target 3 ($d \ge 7$ group-invariant / structured constructions & dual bounds)**: Establish/improve lower bounds for $B_7$ (currently no standard $B_7$ product since $7$ is prime; threshold to beat Kushilevitz is $n = 24$), $B_8$ (product $B_2^3=27$, threshold $30$), $B_9$ (product $B_3^2=36$, threshold $37$), and probe higher-order Terwilliger / SOS obstructions.
3. **Unverified Gap Noted**: We have not yet downloaded or line-audited `exusiaiwei/degree-sensitivity-lean` source files (audit based on 2026-12-10 live web search summaries). Before claiming any $d \ge 5$ bound improvement as novel, we must verify exact published bounds against the primary repo/paper.
