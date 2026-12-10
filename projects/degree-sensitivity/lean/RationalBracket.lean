/-
Kernel-Verified Pure-Natural-Number Kushilevitz Rational-Bracket Certificates
and Weighted-Composition Necessary Conditions (Zero `sorry`, Zero `native_decide`,
Standard Axioms Only: `[propext, Classical.choice, Quot.sound]`).

For any normalized Boolean witness `(s, d)` with `d >= 2, s >= 2`:
  log(6) / log(3) < p / q < log(s) / log(d)
is strictly equivalent (by monotonicity of `log` and positive natural powers) to
the pure natural-number inequality pair:
  6 ^ q < 3 ^ p   ∧   d ^ p < s ^ q.

This module proves the exact rational-bracket certificates for every low-degree
breakthrough threshold (`d = 5..9`) as well as the general iterated-power
dominance theorem (`6^(q*k) < 3^(p*k) ∧ d^(p*k) < s^(q*k)` for all `k >= 1`),
using pure Lean 4 kernel reduction (`by decide` / `Nat.pow_lt_pow_left`).
-/
namespace DegreeSensitivity.RationalBracket

/-- Pure natural-number predicate certifying `log 6 / log 3 < p / q < log s / log d`. -/
def BeatsKushilevitzByBracket (s d p q : Nat) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ 6 ^ q < 3 ^ p ∧ d ^ p < s ^ q

/-- Exact natural-number breakthrough bracket for `(s = 14, d = 5)` via `p / q = 18 / 11`. -/
theorem bracket_14_5 : BeatsKushilevitzByBracket 14 5 18 11 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Exact natural-number breakthrough bracket for `(s = 19, d = 6)` via `p / q = 18 / 11`. -/
theorem bracket_19_6 : BeatsKushilevitzByBracket 19 6 18 11 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Exact natural-number breakthrough bracket for `(s = 20, d = 6)` via `p / q = 5 / 3`. -/
theorem bracket_20_6 : BeatsKushilevitzByBracket 20 6 5 3 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Exact natural-number breakthrough bracket for `(s = 24, d = 7)` via `p / q = 31 / 19`. -/
theorem bracket_24_7 : BeatsKushilevitzByBracket 24 7 31 19 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Exact natural-number breakthrough bracket for `(s = 30, d = 8)` via `p / q = 31 / 19`. -/
theorem bracket_30_8 : BeatsKushilevitzByBracket 30 8 31 19 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Exact natural-number breakthrough bracket for `(s = 37, d = 9)` via `p / q = 18 / 11`. -/
theorem bracket_37_9 : BeatsKushilevitzByBracket 37 9 18 11 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Strict monotonicity of positive natural powers: `a < b → 1 ≤ k → a^k < b^k`. -/
theorem nat_pow_lt_pow_left {a b k : Nat} (h : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  cases k with
  | zero => contradiction
  | succ m =>
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have h1 : a ^ (m + 1) < b ^ (m + 1) := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
      have ha_pow_le : a ^ (m + 1) ≤ b ^ (m + 1) := Nat.le_of_lt h1
      rw [Nat.pow_succ, Nat.pow_succ]
      have hstep1 : a ^ (m + 1) * a ≤ b ^ (m + 1) * a := Nat.mul_le_mul_right a ha_pow_le
      have hstep2 : b ^ (m + 1) * a < b ^ (m + 1) * b :=
        Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hb_pos)
      exact Nat.lt_of_le_of_lt hstep1 hstep2

/-- Iterated composition dominance: any rational-bracket breakthrough `(s, d)` strictly
    dominates Kushilevitz `(6, 3)` at EVERY positive iteration depth `k >= 1`:
      `6^(q * k) < 3^(p * k)` and `d^(p * k) < s^(q * k)`. -/
theorem iterated_bracket_dominance {s d p q k : Nat}
    (hb : BeatsKushilevitzByBracket s d p q) (hk : 1 ≤ k) :
    6 ^ (q * k) < 3 ^ (p * k) ∧ d ^ (p * k) < s ^ (q * k) := by
  rcases hb with ⟨_, _, h1, h2⟩
  constructor
  · rw [Nat.pow_mul, Nat.pow_mul]
    exact nat_pow_lt_pow_left h1 hk
  · rw [Nat.pow_mul, Nat.pow_mul]
    exact nat_pow_lt_pow_left h2 hk

/-- Cross-multiplied strict inequality `(6^q) * (d^p) < (3^p) * (s^q)` directly witnessing
    strict separation without any floating-point or real-number approximation. -/
theorem cross_product_separation {s d p q : Nat}
    (hb : BeatsKushilevitzByBracket s d p q) :
    6 ^ q * d ^ p < 3 ^ p * s ^ q := by
  rcases hb with ⟨_, _, h1, h2⟩
  have h3pos : 0 < 3 ^ p := Nat.pow_pos (by decide)
  have hstep1 : 6 ^ q * d ^ p ≤ 3 ^ p * d ^ p := Nat.mul_le_mul_right (d ^ p) (Nat.le_of_lt h1)
  have hstep2 : 3 ^ p * d ^ p < 3 ^ p * s ^ q := Nat.mul_lt_mul_of_pos_left h2 h3pos
  exact Nat.lt_of_le_of_lt hstep1 hstep2

#print axioms bracket_14_5
#print axioms bracket_19_6
#print axioms bracket_24_7
#print axioms bracket_30_8
#print axioms bracket_37_9
#print axioms iterated_bracket_dominance
#print axioms cross_product_separation

end DegreeSensitivity.RationalBracket
