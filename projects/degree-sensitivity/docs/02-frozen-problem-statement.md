# Frozen Problem Statement, Exact Reduction, and Verification Contract

- **Contract Version**: `1.0.0-frozen`
- **Freeze Date**: 2026-12-10
- **Rule**: No modification to definitions, quantifiers, or acceptance criteria during search or proof execution. Any scope revision requires a new versioned contract and explicit changelog entry.

## 1. Frozen Mathematical Definitions

Let $n \in \mathbb{N}_{\ge 1}$ and $f : \{0, 1\}^n \to \{0, 1\}$.

1. **Real Multilinear Polynomial Degree**:
   There exists a unique multilinear polynomial $P_f(x_1, \dots, x_n) = \sum_{S \subseteq [n]} c_S \prod_{i \in S} x_i$ with $c_S \in \mathbb{Z}$ such that $P_f(x) = f(x)$ for all $x \in \{0,1\}^n$, given explicitly by Möbius inversion:
   $$c_S = \sum_{T \subseteq S} (-1)^{|S| - |T|} f(\mathbf{1}_T).$$
   Define $\deg(f) := \max \{ |S| : c_S \ne 0 \}$ (with $\deg(0) = 0$).

2. **Sensitivity**:
   For $x \in \{0,1\}^n$, $s(f, x) := |\{ i \in [n] : f(x \oplus e_i) \ne f(x) \}|$, and $s(f) := \max_{x \in \{0,1\}^n} s(f, x)$.

3. **Finite-Degree Extremal Function & Asymptotic Exponent**:
   $$B_d := \sup \{ s(f) : n \ge 1,\ f : \{0,1\}^n \to \{0,1\},\ \deg(f) \le d \},$$
   $$\alpha^* := \limsup_{d \to \infty} \frac{\log B_d}{\log d}.$$

## 2. Exact Lossless Reductions (Pre-Proved Lemmas)

- **Lemma 1 (Origin-Full-Sensitivity Reduction)**:
  For every $d \ge 1$ and $n \ge 1$, there exists a Boolean function $f : \{0,1\}^m \to \{0,1\}$ with $\deg(f) \le d$ and $s(f) \ge n$ **if and only if** there exists $g : \{0,1\}^n \to \{0,1\}$ such that:
  1. $g(0^n) = 0$,
  2. $g(e_i) = 1$ for all $i \in \{1, \dots, n\}$,
  3. $\deg(g) \le d$.
  *(Proof: Pick $x^*$ with $s(f, x^*) \ge n$, restrict to $n$ sensitive coordinates, apply affine flips $x_i \mapsto 1 - x_i$ where $x^*_i = 1$, and replace $f$ by $1 - f$ if $f(x^*) = 1$. Every operation preserves Booleanity and cannot increase $\deg$.)*

- **Lemma 2 (Composition Supermultiplicativity)**:
  If $g : \{0,1\}^n \to \{0,1\}$ is a valid $(n, d)$ origin-witness ($g(0^n)=0$, $g(e_i)=1$, $\deg(g) \le d$) and $h : \{0,1\}^m \to \{0,1\}$ is a valid $(m, e)$ origin-witness, then their block composition $(g \circ h) : \{0,1\}^{nm} \to \{0,1\}$ is a valid $(nm, de)$ origin-witness.
  Consequently $B_{de} \ge B_d B_e$, and any single valid $(n, d)$ witness implies $\alpha^* \ge \frac{\log n}{\log d}$.

- **Lemma 3 (Monotone Subcube Restriction)**:
  Every restriction of a valid $(n, d)$ witness fixing any $k$ coordinates to $0$ is a valid $(n - k, d)$ witness.

## 3. Acceptance & Rejection Gates

1. **Primal Breakthrough Acceptance** (breaking Kushilevitz):
   - Explicit Boolean witness $g : \{0,1\}^n \to \{0,1\}$ (or explicit finite-composition witness family) passing `mri.certificates.verify_boolean_witness` with ZERO floating-point tolerance (`L1`),
   - Confirmed $g(0^n) = 0$, $g(e_i) = 1$ for all $i \in [n]$, exact integer $\deg(g) \le d$, and `beats_kushilevitz_exact(n, d) == True`,
   - Replayed through RI v0.5.4 (`L2: SCORE_REPLAY_VERIFIED`),
   - Target `L3`: End-to-end Lean 4 proof against independent `Challenge.lean` with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

2. **Dual Breakthrough Acceptance** (e.g., proving $B_5 = 13$ or tightening $B_6 \le 19$, $B_7 \le 27$, etc.):
   - Exact rational (`fractions.Fraction`) or integer Farkas/LP/SDP/SOS/case-split certificate verified with ZERO floating-point error (`L1`),
   - Independent recomputation confirming zero constraint violation and strict infeasibility gap $> 0$,
   - Replayed through RI v0.5.4 (`L2`) and formalized in Lean 4 (`L3`).

3. **Prohibited Shortcuts**:
   - Floating-point LP/SDP optima (e.g., `13.999999` or solver tolerance `1e-7`) are NEVER accepted as impossibility proofs.
   - Heuristic/local-search failures are NEVER reported as non-existence proofs; they are logged strictly as bounded search negative results.
