# Competitive & Novelty Audit: Eriksson (`ARR-2026-783NR17VBE9XSVWM`, 2026-12-10)

**Audit Date:** 2026-12-11
**Target Working Paper:** Lluis Eriksson, *"The $2^d$-Granular Parseval Theorem, Sparse $(d+1)$-Node Lagrange–Farkas Duality, and Block-Sensitivity Bounds Below $\frac{1}{2}d^2$ for Degree-$d$ Boolean Functions"*, AIRR.SCIENCE `ARR-2026-783NR17VBE9XSVWM`, v1 (2026-12-10 05:28:52 UTC, CC-BY-4.0, non-peer-reviewed working paper; companion repo `lluiseriksson/granular-parseval-degree-sensitivity` commit `545eda3b947bc347d7e8faa0aff357ec4c819ad0`).
**Primary Evidence Snapshot:** `work/tier6-audit/arr2026_v1.txt` (fetched verbatim from `https://airr.science/papers/ARR-2026-783NR17VBE9XSVWM/versions/v1/`).

---

## 1. Verified Results in `ARR-2026-783NR17VBE9XSVWM`

| Result in Eriksson (2026-12-10) | Mathematical Content | Verification Reported | Status of $(14, 5)$ / $\log_3 6$ |
| :--- | :--- | :--- | :--- |
| **Uniform $2^d$-Granular Parseval Theorem** (Thm 1.1) | For uniform $\deg(f) \le d$, $2^d \widehat{f}(S) \in \mathbb{Z}$, $\sum_{j=0}^d \Psi(|S_j|, \binom{n}{j}) \le 2^d S_0$, sharp on $\mathrm{NAE}_3$ and Kushilevitz's $h$. | Lean 4.36.0 (`GranularParseval.lean`, 106 thms) + exact-$\mathbb{Q}$ Python | Uniform degree only (no variable weights). |
| **Sparse $(d+1)$-Node Lagrange–Farkas Duality** (Thm 1.3–1.4) | Exact-$\mathbb{Q}$ $(d+1)$-node dual certificates giving $B_4 = 9$, $B_5 \le 14$, ..., $B_{18} \le 162 = \frac{1}{2}18^2$, and $B_{19..24} < \frac{1}{2}d^2$ down to $B_{24} \le 283$. | Lean 4.36.0 + exact-$\mathbb{Q}$ Python | Finite-degree upper bounds ($d \le 24$); $B_5 \le 14$ only. |
| **Degree-5 Newton-Profile Pruning** (Thm 6.1) | Eliminates `1/1` at $(10,4)$, `8/8` at $(15,5)$, and `218/247` at $(14,5)$, leaving **29 survivors** (max margin $+7/256$). | Lean 4.36.0 + exact-$\mathbb{Q}$ Python | **All 29 $(14, 5)$ profiles remain OPEN.** |
| **Exploratory Solver Exclusions** (Rem 6.2) | Floating-point HiGHS MILP rules out 9 transitive/block symmetry groups at $(14,5)$ and 329 small weighted compositions ($k \le 8$) of $\mathrm{NAE}_3, h$ for $d = 5..10$. | Uncertified HiGHS MILP (explicitly separated from Thms 1.1–6.1) | Exploratory only; no general weighted obstruction theory. |

Note: Companion AIRR working papers by Eriksson (`ARR-2026-29QE0DRE749P89CT`, `ARR-2026-108H82307J8WMRKW`, `ARR-2026-0N9PDGZDNC8NQBTW`, all 2026-12-10) study asymptotic all-degree upper bounds $bs(f) < c \cdot d^2$ via complexification / Blaschke–Chebyshev methods, not the sharp $(14,5)$ frontier or heterogeneous composition exponent $\alpha_0 = \log_3 6$.

---

## 2. Exact Overlap vs. Independent Novelty Matrix

| Mechanism / Result | Wei (2026) | Towell (2026) | Eriksson (2026-12-10) | **Project A (Ours)** | Attribution & Novelty Classification |
| :--- | :---: | :---: | :---: | :---: | :--- |
| $B_4 = 9$, $B_5 \le 14$ | Lean 4 | — | 5/6-node Farkas (Lean 4) | Baseline reproduction | **KNOWN** — cite all three |
| Uniform $2^d$-granular Parseval & `247 → 29` pruning at $(14,5)$ | — | Integer Fourier slack | Exact Thm 1.1 & Thm 6.1(c) | Independent derivation | **OVERLAP (cite Eriksson & Towell)** — do not claim uniform granular Parseval or 29-profile count as novel |
| Forced Antipode $f(\mathbf{1}) = 1$ & $e + t \le 2$ | — | Partial / unformalized | Not proved | **3-kernel Lean 4 (`M4`)** | **ORIGINAL FORMALIZED STRUCTURAL RESULT** (cite Towell's related integer Fourier framework) |
| Self-contained Kasami–Tokura ($\operatorname{codim} = r - 2$) + P19/P21 exclusion $\Rightarrow S_{13} \le 1$ | — | — | Not proved (29 profiles open) | **3-kernel Lean 4 (`M4`)** | **ORIGINAL (Track A)** — resolves the non-self-dual obstruction left open by Eriksson & Towell |
| Unconditional self-dualization of $(14,5)$ | — | Conditional lemma (`S_13 ≤ 1`, unformalized) | Not proved | **3-kernel Lean 4 (`M4`)** | **ORIGINAL UNCONDITIONAL THEOREM** (explicitly attributing conditional self-dualization step to Towell) |
| Clean Pair existence ($S_2 = 90$), self-contained $C(12,5,2) \ge 9$, Low-Anomaly Pair ($S_2 = 91$) | — | — | Not proved | **3-kernel Lean 4 (`M4`)** | **ORIGINAL (Track A)** |
| Clean Pair 2-Manifold Topology ($\chi(K)=2$), Euler Derivative Identity, Corrected Universal Weighted Euler Identity, Local Parseval Energy $E_i = 54 + 8\delta_i + 6p_i + R_i$ | — | — | Not proved | **3-kernel Lean 4 (`M4`)** | **ORIGINAL (Track A)** |
| `VeriPB 3.0.2` exclusions: $S_2=89$ (`676`), full-covering $S_2=90$ (`56`), full-covering $S_2=91$ (`14`) | — | Conditional uncertified / scripts | 9 symmetry groups only (MILP) | **746 `VeriPB 3.0.2` (`M2`)** | **ORIGINAL COMPUTER-ASSISTED RESULT (`M2`)** (semantic bridge still open) |
| General Arbitrary-Ratio Budget-Tree Recursive Separation ($\sum r_i^\alpha = 1 \implies s(G_B) = \Omega(B^\alpha)$) | — | — | Not proved | **3-kernel Lean 4 (`M4`)** | **ORIGINAL (Track B)** |
| **Non-Uniform Weighted Fourier Granularity** ($2^{\sum_{i \in T}(w_i - 1)} \mid z_T$) & Weighted Parseval–Farkas | — | — | Not proved (uniform only) | **3-kernel Lean 4 (`M4`)** | **ORIGINAL (Track B)** — genuine generalization beyond Eriksson's uniform $2^d$-granularity |
| Unconditional Weighted No-Go: $D=8, w=(2^9,1^k)$; $D=12, w=(3^9,1^k)$; $D=6, w=(2^3,1^{10})$ (`1024 ≥ 1102`) | — | — | 329 small MILPs only | **3-kernel Lean 4 (`M4`)** | **ORIGINAL (Track B)** |
| Exact Rational Farkas No-Go: $D=12, w=(3^6,2^7)$ | — | — | Not proved | **Exact-$\mathbb{Q}$ (`M2`)** | **ORIGINAL (Track B)** |

---

## 3. Manuscript Framing Directives (Applied to Paper A & Paper B)

1. **Block-Sensitivity Equivalence (`B_5`)**: Both manuscripts explicitly note the standard reduction $B_d = \max_{\deg(f) \le d} bs(f) = \max_{\deg(f) \le d} s(f)$ via Nisan–Szegedy / Lemma 2.1 of Eriksson (2026) (fixing any block-sensitive point to origin-sensitivity on $n$ block variables preserves real multilinear degree $\le d$).
2. **No Overlap Overclaiming**: Neither manuscript claims uniform $2^d$-granularity or the `247 → 29` integer profile count as our primary novelty; both cite Eriksson (2026) and Towell (2026) explicitly and position our contributions strictly beyond the 29-profile barrier (Paper A) and into non-uniform weighted granularity & heterogeneous composition (Paper B).
3. **Strict Honesty on Open Frontiers**: Both manuscripts explicitly state that $B_5 \in \{13, 14\}$ and $\alpha_0 = \log_3 6$ remain **OPEN**.
