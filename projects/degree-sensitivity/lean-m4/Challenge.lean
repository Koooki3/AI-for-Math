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

/-- **Antipodal Spectral Rigidity Bound (`89 + S_13(f) ≤ S_2(f)`)**: Every normalized
degree-`≤ 5` Boolean function `f : {0,1}^14 → {0,1}` satisfies `(91 - S_2(f)) + S_13(f) ≤ 2`,
equivalently `89 + S_13(f) ≤ S_2(f)`. -/
theorem antipodal_defect_sum_le_two_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      89 + (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card ≤
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card := by
  sorry

/-- **Sharp Layer-2 Bound (`S_2(f) ≥ 89`)**: Every normalized degree-`≤ 5` Boolean function
`f : {0,1}^14 → {0,1}` has at least `89` true inputs of Hamming weight `2`, so its defect
graph `G_f` has at most `2` edges (`E_14`, `K_2`, `2K_2`, or `P_3`). -/
theorem layer2_ge_89_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      89 ≤ (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card := by
  sorry

/-- **Existence-Preserving Odd-Degree Self-Dualization** (attributed to Towell `selfdualization.md`):
if a normalized degree-`≤ 5` Boolean function `f : {0,1}^14 → {0,1}` satisfies `S_13(f) ≤ 1`,
then there exists a self-dual (`∀ x, F (!x) = !F x`) normalized degree-`≤ 5` Boolean function `F`. -/
theorem self_dual_reduction_of_layer13_le_one_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card ≤ 1 →
      ∃ F : BooleanFun 14,
        polyDegree F ≤ 5 ∧
        F (fun _ => false) = false ∧
        (∀ i : Fin 14, F (fun j => decide (j = i)) = true) ∧
        (∀ x : Fin 14 → Bool, F (fun j => !x j) = !(F x)) := by
  sorry

/-- **Automatic Pointwise Self-Duality at `S_2 = 89`**: Every normalized degree-`≤ 5`
Boolean function `f : {0,1}^14 → {0,1}` with `S_2(f) = 89` is automatically pointwise
self-dual (`∀ x, f (!x) = !f x`). -/
theorem layer2_eq_89_forces_self_dual_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 89 →
      ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x) := by
  sorry

/-- **Unconditional Layer-13 Bound (`S_13(f) ≤ 1`)**: Every normalized degree-`≤ 5` Boolean
function `f : {0,1}^14 → {0,1}` has at most `1` true input of Hamming weight `13` (eliminating
both `S_13 = 2` profiles `P19` and `P21` via self-contained Kasami–Tokura low-weight
Reed–Muller classification, 8-edge simple-graph degree obstruction, and codimension-2 Fourier
coset rigidity). -/
theorem layer13_le_one_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card ≤ 1 := by
  sorry

/-- **Unconditional Full Self-Dualization Reduction**: If there exists ANY normalized
degree-`≤ 5` Boolean function `f : {0,1}^14 → {0,1}`, then there exists a pointwise self-dual
(`∀ x, F (!x) = !F x`) normalized degree-`≤ 5` Boolean function `F : {0,1}^14 → {0,1}`
(with `S_2(F) ∈ {89, 90, 91}` and `S_13(F) = 0`). Zero external assumptions. -/
theorem full_self_dual_reduction_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      ∃ F : BooleanFun 14,
        polyDegree F ≤ 5 ∧
        F (fun _ => false) = false ∧
        (∀ i : Fin 14, F (fun j => decide (j = i)) = true) ∧
        (∀ x : Fin 14 → Bool, F (fun j => !x j) = !(F x)) := by
  sorry

end DegreeSensitivity
