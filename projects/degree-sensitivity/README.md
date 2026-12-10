# Project A — DegreeSensitivity: Sensitivity vs. Real Polynomial Degree

- **Priority**: #1 (95/100 in Expert Proposal Registry, 45% resource allocation)
- **Canonical Problem References**:
  - Epoch AI FrontierMath Open Problems: *Sensitivity versus Degree for Boolean Functions*
  - Terence Tao et al., *Optimization Constants in Mathematics*, Constant #37a (*The degree–sensitivity exponent*)
- **Status**: `IN_PROGRESS` (Tier-0 exact theory, RI ledger, and structured search)

## Core Mathematical Targets

For $f : \{0,1\}^n \to \{0,1\}$, let $\deg(f)$ be its exact real multilinear polynomial degree and $s(f)$ its maximum sensitivity. Define
$$B_d := \sup \{ s(f) : f : \{0,1\}^n \to \{0,1\},\ \deg(f) \le d \}, \qquad \alpha^* := \limsup_{d\to\infty} \frac{\log B_d}{\log d}.$$

Current verified frontier (as of 2026-12-10, incorporating Wei Nov 2026):
- Exact values: $B_1 = 1$, $B_2 = 3$, $B_3 = 6$ (Kushilevitz), $B_4 = 9$.
- **Critical Open Frontiers**:
  1. **$d = 5$ knife-edge**: $13 \le B_5 \le 14$. Note $\frac{\log 14}{\log 5} \approx 1.63974 > \frac{\log 6}{\log 3} \approx 1.63093$. Thus $(14, 5)$ immediately breaks Kushilevitz, while proving $B_5 = 13$ closes $d = 5$ sharply.
  2. **$d = 6$ frontier**: $18 \le B_6 \le 20$. Either $(19, 6)$ or $(20, 6)$ breaks Kushilevitz ($\log_6 19 \approx 1.6433$, $\log_6 20 \approx 1.6719$); tightening $B_6 \le 19$ or $18$ strictly improves the 2026-11 frontier.
  3. **$d \ge 7$ & asymptotic exponent**: $B_7 \le 28$ (threshold $24$), $B_8 \le 36$ (threshold $30$), $B_9 \le 46$ (threshold $37$), and general $\alpha^* \in [\log_3 6, 2]$.

## Directory Structure

- `docs/01-literature-and-novelty-audit.md` — Primary-source audit (`WHY / HOW / WHAT / Overlap / Boundary`)
- `docs/02-frozen-problem-statement.md` — Frozen mathematical definitions, exact origin reduction, stop rules
- `src/degsens/` — Exact Boolean polynomial engine, witnesses, univariate/Terwilliger dual analyzers, group-invariant & exact solvers
- `experiments/` — RI v0.5.4 `SCORE_REPLAY_VERIFIED` runner & bounded Autoresearch loop
- `certificates/` — Exact machine-verifiable witness & dual certificates
- `lean/` — Lean 4 specification & formalization scaffold
- `outputs/` — Frozen protocols, evidence reports, paper drafts
- `tests/` — Independent exact verification tests
