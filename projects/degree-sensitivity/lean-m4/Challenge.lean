module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Advertised Statements: Forced Antipode Theorem & Layer-2 Bound for Degree-5 Boolean Functions

Trusted statement surface checked by `lake comparator` (`Lean`, `nanoda`, `con-ron`).
Uses only standard Mathlib primitives (`Fin`, `Finset`, `MvPolynomial`).
Both theorems are proved without `sorry` or `native_decide` in `Solution.lean`, using only
the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

namespace DegreeSensitivity

/-- A Boolean function on `n` input bits `x : Fin n → Bool`. -/
abbrev BooleanFun (n : ℕ) := (Fin n → Bool) → Bool

/-- A real multivariate polynomial `P ∈ ℝ[x₀, ..., x_{n-1}]` represents a Boolean
function `f : {0, 1}^n → {0, 1}` if evaluating `P` at `(if x i then 1 else 0)`
equals `(if f x then 1 else 0)` for every `x : Fin n → Bool`. -/
def RepresentsPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (f : BooleanFun n) : Prop :=
  ∀ x : Fin n → Bool,
    MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if f x then 1 else 0

/-- The exact real polynomial degree `deg(f)` of a Boolean function `f`. -/
noncomputable def polyDegree {n : ℕ} (f : BooleanFun n) : ℕ :=
  sInf { d : ℕ | ∃ P : MvPolynomial (Fin n) ℝ, RepresentsPoly P f ∧ P.totalDegree ≤ d }

/-- **Layer-2 Bound (`S_2 ≥ 85`)**: Every normalized Boolean function `f : {0,1}^14 → {0,1}`
of real polynomial degree `≤ 5` (`f(0) = false`, `f(e_i) = true` for all `i`) takes the value
`true` on at least `85` of the `91` inputs of Hamming weight `2` (equivalently, its defect
graph `G_f` has at most `6` edges and hence at least `2` isolated vertices). -/
theorem layer2_ge_85_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      85 ≤ (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card := by
  sorry

/-- **Forced Antipode Theorem for `(n = 14, d = 5)`**: Every normalized Boolean function
`f : {0,1}^14 → {0,1}` of real polynomial degree `≤ 5` (`f(0) = false`, `f(e_i) = true`
for all `i`) MUST satisfy `f(1^14) = true`. -/
theorem forced_antipode_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      f (fun _ => true) = true := by
  sorry

end DegreeSensitivity
