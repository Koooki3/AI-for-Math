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

/-- **Track B Exact Rational Certificate (`ρ^3 - 9ρ - 2 = 0`)**: Establishes
`log_3 6 < 67/41 < log_2 (621/200) < log_2 ρ` via exact natural/rational inequalities. -/
theorem recursive_d8_rational_exponent_cert :
    (6 : ℕ) ^ 41 < 3 ^ 67 ∧
    (2 : ℕ) ^ 67 * 200 ^ 41 < 621 ^ 41 ∧
    ((621 : ℚ) / 200) ^ 3 - 9 * ((621 : ℚ) / 200) - 2 < 0 := by
  sorry

/-- **Track B Heterogeneous Self-Recursive Growth**: Any sequence satisfying
`9 * s (k + 1) + 2 * s k ≤ s (k + 3)` with positive initial bounds grows as `Ω((621/200)^k)`. -/
theorem heterogeneous_recurrence_growth :
    ∀ (s : ℕ → ℚ) (c : ℚ), 0 ≤ c →
      c ≤ s 0 →
      c * (621 / 200) ≤ s 1 →
      c * (621 / 200) ^ 2 ≤ s 2 →
      (∀ k, 9 * s (k + 1) + 2 * s k ≤ s (k + 3)) →
      ∀ k, c * (621 / 200) ^ k ≤ s k := by
  sorry

/-- **Track B Unconditional Weighted No-Go (`D = 8, w = (2^9, 1)`)**: No normalized,
origin-sensitive Boolean function `F : {0,1}^10 → {0,1}` admits a real polynomial
representation of weighted degree `≤ 8` under weights `(2^9, 1)` (immediately killing
`D = 8, w = (2^9, 1^k)` and `D = 12, w = (3^9, 1^k)` for all `k ≥ 1`). -/
theorem weighted_d8_no_2_9_1_poly :
    ∀ (F : BooleanFun 10) (P : MvPolynomial (Fin 10) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 9, 2 * m i.castSucc) + m (Fin.last 9) ≤ 8) →
      (∀ x : Fin 10 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 10, F (fun j => decide (j = i)) = true) →
      False := by
  sorry

/-- **Self-Contained Covering Design Lower Bound (`C(12, 5, 2) ≥ 9`)**: No family of 8 blocks
of size `≤ 5` over 12 elements can cover all `66` unordered pairs. -/
theorem covering_12_5_2_ge_9 :
    ∀ B : Fin 8 → Finset (Fin 12),
      (∀ b : Fin 8, (B b).card ≤ 5) →
      (∀ x y : Fin 12, x ≠ y → ∃ b : Fin 8, x ∈ B b ∧ y ∈ B b) →
      False := by
  sorry

/-- **Clean Coordinate Pair Existence on `S_2 = 90`**: Every pointwise self-dual normalized
degree-`≤ 5` Boolean function on 14 variables with `S_2(f) = 90` (`e = 1`, `R = 16`) admits two
distinct isolated coordinates `i ≠ j` such that every Walsh–Fourier coefficient containing
`{i, j}` lies in its zero-slack standard range (`{-1, 0}` at degree 3, `{0, 1}` at degree 5). -/
theorem s2_eq_90_exists_isolated_clean_pair :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      ∃ i j : Fin 14, i ≠ j ∧
        (∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true) ∧
        (∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true) ∧
        (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 3 →
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = -1024 ∨
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0) ∧
        (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 5 →
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0 ∨
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 1024) := by
  sorry

/-- **Low-Anomaly Coordinate Pair Existence on `S_2 = 91`**: Every pointwise self-dual normalized
degree-`≤ 5` Boolean function on 14 variables with `S_2(f) = 91` (`e = 0`, `R = 28`) admits a
distinct pair `i ≠ j` with local pair slack `R_{ij} ≤ 2`, and if every pair has `R_{ij} ≥ 2`
then at least `42` unordered pairs satisfy `R_{ij} = 2`. -/
theorem s2_eq_91_exists_low_anomaly_pair :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawPairSlack : Fin 14 → Fin 14 → ℤ := fun i j =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T),
          let z := (∑ x : Fin 14 → Bool,
            (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
          if T.card = 1 then (z - 1) * (z - 2)
          else if T.card = 2 ∨ T.card = 3 then z * (z + 1)
          else if T.card = 4 ∨ T.card = 5 then z * (z - 1)
          else 0
      (∃ i j : Fin 14, i ≠ j ∧ rawPairSlack i j ≤ 2) ∧
      ((∀ i j : Fin 14, i ≠ j → 2 ≤ rawPairSlack i j) →
        42 ≤ ((Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter (fun P =>
          ∀ i ∈ P, ∀ j ∈ P, i ≠ j → rawPairSlack i j = 2)).card) := by
  sorry

/-- **Clean Pair 2-Manifold & Euler Characteristic Derivative Identity**: For any isolated clean
coordinate pair `{i, j}` of a pointwise self-dual normalized `(14, 5)` Boolean function, the
active 5th-order link complex `K` is a closed 2-manifold (`|F| = 8 + |Q|`, every active edge in
exactly 2 triangles, `χ(K) = 2`) satisfying for every `S` disjoint from `{i, j}`:
`4 * (h(1_S) - h(1_{S∪{i}}) - h(1_{S∪{j}}) + h(1_{S∪{i,j}})) = 8 - 8 * χ(K[S])` and `-1 ≤ χ(K[S]) ≤ 3`. -/
theorem clean_pair_euler_derivative_identity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ {i j : Fin 14}, i ≠ j →
      (∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true) →
      (∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true) →
      (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 3 →
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = -1024 ∨
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0) →
      (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 5 →
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0 ∨
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 1024) →
      let F : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Fin 14)).powersetCard 3 |>.filter (fun t =>
        i ∉ t ∧ j ∉ t ∧
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ insert i (insert j t), if x a then (-1 : ℤ) else 1)) = 1024)
      let Q : Finset (Fin 14) := Finset.univ.filter (fun k =>
        k ≠ i ∧ k ≠ j ∧
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ ({i, j, k} : Finset (Fin 14)), if x a then (-1 : ℤ) else 1)) = -1024)
      let E : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter (fun e =>
        ∃ t ∈ F, e ⊆ t)
      let V : Finset (Fin 14) := Finset.univ.filter (fun v => ∃ t ∈ F, v ∈ t)
      (F.card : ℤ) = 8 + Q.card ∧
      (∀ e ∈ E, (F.filter (fun t => e ⊆ t)).card = 2) ∧
      (V.card : ℤ) - E.card + F.card = 2 ∧
      (∀ S : Finset (Fin 14), i ∉ S → j ∉ S →
        let chiS : ℤ := ((V ∩ S).card : ℤ) - ((E.filter (fun e => e ⊆ S)).card : ℤ) +
          ((F.filter (fun t => t ⊆ S)).card : ℤ)
        let hVal : Finset (Fin 14) → ℤ := fun A => if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1
        4 * (hVal S - hVal (insert i S) - hVal (insert j S) + hVal (insert i (insert j S))) = 8 - 8 * chiS ∧
        -1 ≤ chiS ∧ chiS ≤ 3) := by
  sorry

/-- **General Arbitrary-Ratio Budget-Tree Recursive Separation Theorem**: For any finite family
of positive ratios `r : Fin m → ℝ` with `0 < r i < 1`, any exponent `α > 0` with `∑ i, (r i)^α = 1`,
any threshold `C > 0` with `1 ≤ r i * C`, and any sensitivity function `S : ℝ → ℝ` with `1 ≤ S B` on
`[1, C)` and `∑ i, S (r i * B) ≤ S B` on `[C, ∞)`, we have `(B / C)^α ≤ S B` for every `B ≥ 1`. -/
theorem general_heterogeneous_recursive_separation :
    ∀ {m : ℕ} (r : Fin m → ℝ) (α C : ℝ) (S : ℝ → ℝ),
      (∀ i : Fin m, 0 < r i) →
      (∀ i : Fin m, r i < 1) →
      0 < α →
      (∑ i : Fin m, (r i) ^ α) = 1 →
      0 < C →
      (∀ i : Fin m, 1 ≤ r i * C) →
      (∀ B : ℝ, 1 ≤ B → B < C → 1 ≤ S B) →
      (∀ B : ℝ, C ≤ B → ∑ i : Fin m, S (r i * B) ≤ S B) →
      ∀ B : ℝ, 1 ≤ B → (B / C) ^ α ≤ S B := by
  sorry

/-- **Track B Unconditional Weighted Granular No-Go (`D = 6, w = (2^3, 1^{10})`)**: No normalized,
origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` admits a real multivariate polynomial
representation of weighted degree `≤ 6` under weights `(2^3, 1^{10})` (eliminating the highest-exponent
candidate `α ≈ 1.6566` via weighted Fourier granularity `2^a ∣ z_T` and the exact integer contradiction
`1024 ≥ 1408 - 306 = 1102`). -/
theorem weighted_d6_no_2_3_1_10_poly :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 3 then 2 else 1) * m i) ≤ 6) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      False := by
  sorry

/-- **Local Parseval Energy Identity (`E_i = 54 + 8 δ_i + 6 p_i + R_i`)**: For every pointwise
self-dual normalized `(14, 5)` Boolean function `f` and every coordinate `i : Fin 14`, the local
Walsh–Fourier energy satisfies `E_i = 54 + 8 δ_i + 6 p_i + R_i` and counts the exact coordinate
influence `#{x : f x ≠ f (flip x i)} = 64 * E_i`. -/
theorem local_parseval_energy_identity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ i : Fin 14,
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let E_i : ℤ := ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T),
        (rawZ T) ^ 2
      let R_i : ℤ := ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T),
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let δ_i : ℤ := ∑ k ∈ Finset.univ.erase i,
        if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0
      E_i = 54 + 8 * δ_i + 6 * rawZ {i} + R_i ∧
      ((Finset.univ.filter (fun x : Fin 14 → Bool =>
        f x ≠ f (fun m => if m = i then !x m else x m))).card : ℤ) = 64 * E_i := by
  sorry

/-- **Corrected Universal Weighted Euler Characteristic Derivative Identity**: For every pointwise
self-dual normalized `(14, 5)` Boolean function `f` and ANY non-defect pair `i ≠ j` (requiring
neither `R_{ij} = 0` nor isolation `δ_i = δ_j = 0`), every edge degree `d_r(e)` is even, and the
defect-corrected weighted Euler characteristic `χ_r(S)` (including `ε_{ik} + ε_{jk}`) satisfies
`4 * (h(1_S) - h(1_{S∪{i}}) - h(1_{S∪{j}}) + h(1_{S∪{i,j}})) = 8 - 8 * χ_r(S)` and `-1 ≤ χ_r(S) ≤ 3`. -/
theorem universal_weighted_euler_derivative_identity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ {i j : Fin 14}, i ≠ j →
      f (fun m => decide (m = i ∨ m = j)) = true →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rW : Finset (Fin 14) → ℤ := fun t => rawZ (insert i (insert j t))
      let dEdge : Finset (Fin 14) → ℤ := fun e =>
        ∑ t ∈ ((Finset.univ : Finset (Fin 14)).powersetCard 3).filter (fun t => i ∉ t ∧ j ∉ t ∧ e ⊆ t), rW t
      (∀ e : Finset (Fin 14), e.card = 2 → i ∉ e → j ∉ e → (2 : ℤ) ∣ dEdge e) ∧
      (∀ S : Finset (Fin 14), i ∉ S → j ∉ S →
        let chiR : ℤ :=
          (∑ k ∈ S, ((if f (fun m => decide (m = i ∨ m = j ∨ m = k)) then (1 : ℤ) else 0) +
                     (if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) +
                     (if f (fun m => decide (m = j ∨ m = k)) = false then (1 : ℤ) else 0))) -
          (∑ e ∈ S.powersetCard 2, dEdge e / 2) +
          (∑ t ∈ S.powersetCard 3, rW t)
        let hVal : Finset (Fin 14) → ℤ := fun A => if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1
        4 * (hVal S - hVal (insert i S) - hVal (insert j S) + hVal (insert i (insert j S))) = 8 - 8 * chiR ∧
        -1 ≤ chiR ∧ chiR ≤ 3) := by
  sorry

/-- **Constant-Weight Affine Subspace Lemma (`dim(A) ≤ k`)**: If an injective affine map
`x ↦ (i ↦ xor (c i) (parity (M i) x))` from `𝔽₂^d` to `𝔽₂^n` has constant Hamming weight `k`,
then `d ≤ k` (yielding an immediate `3 ≤ 2` refutation of P21 in Paper A). -/
theorem constant_weight_affine_subspace_dim_le :
    ∀ {n d k : ℕ} (c : Fin n → Bool) (M : Fin n → Finset (Fin d)),
      let parity : Finset (Fin d) → (Fin d → Bool) → Bool :=
        fun S x => (S.filter (fun j => x j = true)).card % 2 == 1
      Function.Injective (fun x : Fin d → Bool => fun i : Fin n => xor (c i) (parity (M i) x)) →
      (∀ x : Fin d → Bool,
        (Finset.univ.filter (fun i : Fin n => xor (c i) (parity (M i) x) = true)).card = k) →
      d ≤ k := by
  sorry

/-- **General Weighted Self-Dualization Lemma**: For any odd weighted degree `D`, arbitrary
even heavy weights `w_h`, and weight-`1` light variables: if a normalized, origin-sensitive
Boolean function `F` of weighted degree `≤ D` satisfies `F 0 (1 ⊕ e_k) = false` at some light
coordinate `k`, then `F̃(x, y) := if y k then !(F x (!y)) else F x y` preserves normalization,
origin sensitivity, and weighted degree `≤ D`, while achieving pointwise self-duality in `y`. -/
theorem weighted_self_dualization_general :
    ∀ {n_h n_l D : ℕ} (w_h : Fin n_h → ℕ),
      Odd D → (∀ i : Fin n_h, Even (w_h i)) →
      ∀ (F : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool)
        (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ),
      (∀ m ∈ P.support,
        (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) →
      (∀ (x : Fin n_h → Bool) (y : Fin n_l → Bool),
        MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) P =
          if F x y then 1 else 0) →
      F (fun _ => false) (fun _ => false) = false →
      (∀ i : Fin n_h, F (fun a => decide (a = i)) (fun _ => false) = true) →
      (∀ j : Fin n_l, F (fun _ => false) (fun b => decide (b = j)) = true) →
      ∀ k : Fin n_l, F (fun _ => false) (fun b => decide (b ≠ k)) = false →
      let Ftilde : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool :=
        fun x y => if y k then !(F x (fun b => !y b)) else F x y
      Ftilde (fun _ => false) (fun _ => false) = false ∧
      (∀ i : Fin n_h, Ftilde (fun a => decide (a = i)) (fun _ => false) = true) ∧
      (∀ j : Fin n_l, Ftilde (fun _ => false) (fun b => decide (b = j)) = true) ∧
      (∀ x y, Ftilde x (fun b => !y b) = !(Ftilde x y)) ∧
      ∃ Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ,
        (∀ m ∈ Ptilde.support,
          (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) ∧
        ∀ x y,
          MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) Ptilde =
            if Ftilde x y then 1 else 0 := by
  sorry

/-- **NAE₃ Lifting & Forced Slice Endpoints (`D = 5, w = (2, 1^{11})`)**: Substituting
`b = NAE₃(x₀, x₁, x₂)` lifts any normalized `(2, 1^{11})` degree-`≤ 5` Boolean function `F`
into a normalized `(14, 5)` Boolean function `f`, forcing `F₁(eᵢ) = true` for all `i`,
`F₀(1) = true`, `F₁(1) = false`, and `∃ k, F₀(1 ⊕ e_k) = false`. -/
theorem nae_lifting_forced_endpoints :
    ∀ (F : BooleanFun 12) (P : MvPolynomial (Fin 12) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i) ≤ 5) →
      (∀ x : Fin 12 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 12, F (fun j => decide (j = i)) = true) →
      let f : BooleanFun 14 := fun x =>
        F (Fin.cons (((x 0 || x 1 || x 2) && !(x 0 && x 1 && x 2))) (fun j : Fin 11 => x (Fin.natAdd 3 j)))
      polyDegree f ≤ 5 ∧
      f (fun _ => false) = false ∧
      (∀ j : Fin 14, f (fun m => decide (m = j)) = true) ∧
      (∀ i : Fin 11, F (Fin.cons true (fun j => decide (j = i))) = true) ∧
      F (Fin.cons false (fun _ => true)) = true ∧
      F (Fin.cons true (fun _ => true)) = false ∧
      (∃ k : Fin 11, F (Fin.cons false (fun j => decide (j ≠ k))) = false) := by
  sorry

/-- **Triple-Replication Spectral Rigidity (`D = 5, w = (2, 1^{11})`)**: For any light-self-dual
normalized `(2, 1^{11})` degree-`≤ 5` Boolean function `F`, the NAE₃ lift `f` satisfies exact
triple replication `z_{{0,1}∪shift3 T} = z_{{0,2}∪shift3 T} = z_{{1,2}∪shift3 T} = u_T`,
`z_{0} = z_{1} = z_{2} = 0`, `U₁ = -10`, `U₃ = 18`, `E_Δ = 28 + R_Δ`, `S₂(f) ≥ 90` (ruling out
`e = 2` unconditionally), `S₂(f) = 90 → R_Δ ≤ 2 ∧ E_Δ ≤ 30`, and `S₂(f) = 91 → R_Δ ≤ 6 ∧ E_Δ ≤ 34`. -/
theorem nae_triple_replication_spectral_rigidity :
    ∀ (F : BooleanFun 12) (P : MvPolynomial (Fin 12) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i) ≤ 5) →
      (∀ x : Fin 12 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 12, F (fun j => decide (j = i)) = true) →
      (∀ (b : Bool) (y : Fin 11 → Bool), F (Fin.cons b (fun j => !y j)) = !(F (Fin.cons b y))) →
      let f : BooleanFun 14 := fun x =>
        F (Fin.cons (((x 0 || x 1 || x 2) && !(x 0 && x 1 && x 2))) (fun j : Fin 11 => x (Fin.natAdd 3 j)))
      let rawZ : Finset (Fin 14) → ℤ := fun S =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ S, if x a then (-1 : ℤ) else 1)) / 1024
      let rawU : Finset (Fin 11) → ℤ := fun T =>
        (∑ y : Fin 11 → Bool,
          ((if F (Fin.cons true y) then (1 : ℤ) else 0) - (if F (Fin.cons false y) then (1 : ℤ) else 0)) *
          (∏ j ∈ T, if y j then (-1 : ℤ) else 1)) / 256
      let S1 : Finset (Finset (Fin 11)) := (Finset.univ : Finset (Finset (Fin 11))).filter (fun T => T.card = 1)
      let S3 : Finset (Finset (Fin 11)) := (Finset.univ : Finset (Finset (Fin 11))).filter (fun T => T.card = 3)
      let E_delta : ℤ := (∑ T ∈ S1, (rawU T) ^ 2) + (∑ T ∈ S3, (rawU T) ^ 2)
      let R_delta : ℤ :=
        (∑ T ∈ S1, rawU T * (rawU T + 1)) +
        (∑ T ∈ S3, rawU T * (rawU T - 1))
      rawZ {0} = 0 ∧ rawZ {1} = 0 ∧ rawZ {2} = 0 ∧
      (∀ T : Finset (Fin 11), T.card = 1 ∨ T.card = 3 →
        rawZ ({0, 1} ∪ T.image (Fin.natAdd 3)) = rawU T ∧
        rawZ ({0, 2} ∪ T.image (Fin.natAdd 3)) = rawU T ∧
        rawZ ({1, 2} ∪ T.image (Fin.natAdd 3)) = rawU T) ∧
      (∑ T ∈ S1, rawU T) = -10 ∧ (∑ T ∈ S3, rawU T) = 18 ∧ E_delta = 28 + R_delta ∧
      let s2 : ℕ := (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card
      90 ≤ s2 ∧
      (s2 = 90 → R_delta ≤ 2 ∧ E_delta ≤ 30) ∧
      (s2 = 91 → R_delta ≤ 6 ∧ E_delta ≤ 34) := by
  sorry

/-- **General Weighted Evenization Lemma**: For any even weighted degree `D`, arbitrary
odd heavy weights `w_h`, and weight-`1` light variables: if a normalized, origin-sensitive
Boolean function `F` of weighted degree `≤ D` satisfies `F 1 (1 ⊕ e_k) = true` at some light
coordinate `k`, then `F̃(x, y) := if y k then F (!x) (!y) else F x y` preserves normalization,
origin sensitivity, and weighted degree `≤ D`, while achieving global complement-evenness
`F̃ (!x) (!y) = F̃ x y`. -/
theorem weighted_evenization_general :
    ∀ {n_h n_l D : ℕ} (w_h : Fin n_h → ℕ),
      Even D → (∀ i : Fin n_h, Odd (w_h i)) →
      ∀ (F : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool)
        (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ),
      (∀ m ∈ P.support,
        (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) →
      (∀ (x : Fin n_h → Bool) (y : Fin n_l → Bool),
        MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) P =
          if F x y then 1 else 0) →
      F (fun _ => false) (fun _ => false) = false →
      (∀ i : Fin n_h, F (fun a => decide (a = i)) (fun _ => false) = true) →
      (∀ j : Fin n_l, F (fun _ => false) (fun b => decide (b = j)) = true) →
      ∀ k : Fin n_l, F (fun _ => true) (fun b => decide (b ≠ k)) = true →
      let Ftilde : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool :=
        fun x y => if y k then F (fun a => !x a) (fun b => !y b) else F x y
      Ftilde (fun _ => false) (fun _ => false) = false ∧
      (∀ i : Fin n_h, Ftilde (fun a => decide (a = i)) (fun _ => false) = true) ∧
      (∀ j : Fin n_l, Ftilde (fun _ => false) (fun b => decide (b = j)) = true) ∧
      (∀ x y, Ftilde (fun a => !x a) (fun b => !y b) = Ftilde x y) ∧
      ∃ Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ,
        (∀ m ∈ Ptilde.support,
          (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) ∧
        ∀ x y,
          MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) Ptilde =
            if Ftilde x y then 1 else 0 := by
  sorry

/-- **Unconditional End-to-End No-Go Theorem for `D = 6, w = (3, 1^{13})`**:
No normalized, origin-sensitive Boolean function `F : {0,1}^{14} → {0,1}` admits a real
polynomial representation of weighted degree `≤ 6` under weights `w = (3, 1^{13})`. -/
theorem weighted_d6_no_3_1_13_poly :
    ∀ (F : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 14, (if i.val = 0 then 3 else 1) * m i) ≤ 6) →
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 14, F (fun j => decide (j = i)) = true) →
      False := by
  sorry

/-- **Unconditional End-to-End No-Go Theorem for `D = 12, w = (3^6, 2^7)`**:
No normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` admits a real
polynomial representation of weighted degree `≤ 12` under weights `w = (3^6, 2^7)`. -/
theorem weighted_d12_no_3_6_2_7_poly :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 6 then 3 else 2) * m i) ≤ 12) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      False := by
  sorry

/-- **Unconditional + Conditional `S_2 = 90` Intersecting Clean-Pair Dichotomy**:
Every pointwise self-dual normalized `(14, 5)` Boolean function with `S_2(f) = 90` either
admits three pairwise distinct isolated coordinates `i, j, k` sharing two intersecting clean
pairs `R_{ij} = 0` and `R_{ik} = 0` (Branch A), OR (Branch B, unconditional) has exact 8
anomalous coefficients each with minimal slack `r_T = 2`, total incidence on `I` at least `36`,
`2 * n_1 + n_3 ≤ 2`, and conditionally under Full Anomaly Coverage `n_1 = 0 ∧ n_3 ≤ 1 ∧ 7 ≤ n_5`. -/
theorem s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun i j =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T), rawCS T
      let Iso : Finset (Fin 14) := Finset.univ.filter (fun i =>
        (∑ k ∈ Finset.univ.erase i, if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) = 0)
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      (∃ i j k : Fin 14, i ∈ Iso ∧ j ∈ Iso ∧ k ∈ Iso ∧
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ rawPS i j = 0 ∧ rawPS i k = 0) ∨
      (anom.card = 8 ∧
       (∀ T ∈ anom, rawCS T = 2) ∧
       36 ≤ (∑ T ∈ anom, (T ∩ Iso).card) ∧
       2 * (anom.filter (fun T => T.card = 1)).card + (anom.filter (fun T => T.card = 3)).card ≤ 2 ∧
       ((∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
         (anom.filter (fun T => T.card = 1)).card = 0 ∧
         (anom.filter (fun T => T.card = 3)).card ≤ 1 ∧
         7 ≤ (anom.filter (fun T => T.card = 5)).card)) := by
  sorry

/-- **Intersecting Clean-Pair Link Compatibility**:
Whenever three pairwise distinct isolated coordinates `i, j, k` satisfy `R_{ij} = 0` and
`R_{ik} = 0`, the link graph `link_{K_{ij}}(k)` equals `link_{K_{ik}}(j)`, has edge count
in `{0, 4, 5}`, and every vertex has degree `0` or `2` (empty, `C_4`, or `C_5`). -/
theorem intersecting_clean_pair_link_compatibility :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ m : Fin 14, f (fun r => decide (r = m)) = true) →
      (∀ x : Fin 14 → Bool, f (fun m => !x m) = !(f x)) →
      ∀ {i j k : Fin 14}, i ≠ j → i ≠ k → j ≠ k →
      (∑ m ∈ Finset.univ.erase i, if f (fun r => decide (r = i ∨ r = m)) = false then (1 : ℤ) else 0) = 0 →
      (∑ m ∈ Finset.univ.erase j, if f (fun r => decide (r = j ∨ r = m)) = false then (1 : ℤ) else 0) = 0 →
      (∑ m ∈ Finset.univ.erase k, if f (fun r => decide (r = k ∨ r = m)) = false then (1 : ℤ) else 0) = 0 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T),
          if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
          else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
          else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
          else 0
      rawPS i j = 0 → rawPS i k = 0 →
      let Lij := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ rawZ (insert i (insert j (insert k e))) = 1)
      let Lik := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ rawZ (insert i (insert k (insert j e))) = 1)
      Lij = Lik ∧
      (Lij.card = 0 ∨ Lij.card = 4 ∨ Lij.card = 5) ∧
      (∀ a : Fin 14, (Lij.filter (fun e => a ∈ e)).card = 0 ∨ (Lij.filter (fun e => a ∈ e)).card = 2) := by
  sorry

/-- **Unconditional `S_2 = 91` Low-Anomaly Pair Count Bounds**:
For any pointwise self-dual normalized `(14, 5)` Boolean function with `S_2(f) = 91`,
`2 * N_0 + N_2 ≥ 42`, `N_0 + N_2 ≥ 21`, some coordinate is incident to at least `3`
pairs with `R_{ij} ≤ 2`, and if `N_0 = 0`, some coordinate is incident to at least `6`
pairs with `R_{ij} = 2`. -/
theorem s2_eq_91_low_anomaly_pair_count :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ m : Fin 14, f (fun r => decide (r = m)) = true) →
      (∀ x : Fin 14 → Bool, f (fun m => !x m) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T),
          if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
          else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
          else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
          else 0
      let allPairs := (Finset.univ : Finset (Fin 14)).powersetCard 2
      let N0 := (allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → rawPS i j = 0)).card
      let N2 := (allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → rawPS i j = 2)).card
      42 ≤ 2 * N0 + N2 ∧
      21 ≤ N0 + N2 ∧
      (∃ i : Fin 14, 3 ≤ ((Finset.univ.erase i).filter (fun j => rawPS i j ≤ 2)).card) ∧
      (N0 = 0 → ∃ i : Fin 14, 6 ≤ ((Finset.univ.erase i).filter (fun j => rawPS i j = 2)).card) := by
  sorry

/-- **General Support-Extension Fourier Granularity Theorem**:
For arbitrary `n, D, m : ℕ`, arbitrary weights `w : Fin n → ℕ`, and any `F : BooleanFun n`
represented by `P : MvPolynomial (Fin n) ℝ` of weighted degree `≤ D`: if every subset
`U ⊇ T` with `∑ i ∈ U, w i ≤ D` satisfies `U.card ≤ m` (and `T ≠ ∅ ∨ 1 ≤ m`), then
`(2 : ℤ) ^ (n + 1 - m)` divides `∑ x, (1 - 2 F(x)) * χ_T(x)`. -/
theorem support_extension_fourier_granularity :
    ∀ {n D m : ℕ} (w : Fin n → ℕ)
      (F : BooleanFun n) (P : MvPolynomial (Fin n) ℝ)
      (T : Finset (Fin n)),
      (∀ mon ∈ P.support, (∑ i : Fin n, w i * mon i) ≤ D) →
      (∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      (∀ U : Finset (Fin n), T ⊆ U → (∑ i ∈ U, w i) ≤ D → U.card ≤ m) →
      (T ≠ ∅ ∨ 1 ≤ m) →
      (2 : ℤ) ^ (n + 1 - m) ∣
        (∑ x : Fin n → Bool,
          (if F x then (-1 : ℤ) else 1) * (∏ i ∈ T, if x i then (-1 : ℤ) else 1)) := by
  sorry

/-- **Forced Layer Bounds for `D = 8, w = (2^8, 1^5)` (`S_{2,0} ≥ 26`, `S_{1,1} ≥ 34`)**:
End-to-end pure-integer bi-graded Krawtchouk–Farkas theorem from a raw weighted-degree-`≤ 8`
real polynomial. -/
theorem d8_2x8_1x5_forced_layer_bounds :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      26 ≤ (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 2 ∧
        F (fun k : Fin 13 => if h : k.val < 8 then x ⟨k.val, h⟩ else false) = true)).card ∧
      34 ≤ (Finset.univ.filter (fun p : Fin 8 × Fin 5 =>
        F (fun k : Fin 13 => decide (k.val = p.1.val ∨ k.val = p.2.val + 8)) = true)).card := by
  sorry

/-- **End-to-End `D = 8, w = (2^8, 1^5)` Three-Profile Reduction (`S_2(F_0) = 28`)**:
Every normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` represented by
a real polynomial of weighted degree `≤ 8` under `w = (2^8, 1^5)` has empty heavy-slice
defect graph (`S_2(F_0) = 28`) and base-slice profile in `{P1, P2, P3}`, with `P3` forcing
a light-evenization folding coordinate `∃ k : Fin 5, F(0, 1 ⊕ e_k) = true`. -/
theorem d8_2x8_1x5_three_profile_reduction :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      let sK : ℕ → ℕ := fun k =>
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = k ∧
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) = true)).card
      sK 2 = 28 ∧
      ((sK 3 = 33 ∧ sK 4 = 13) ∨
       (sK 3 = 34 ∧ sK 4 = 16) ∨
       (sK 3 = 35 ∧ sK 4 = 21 ∧
        ∃ k : Fin 5, F (fun r : Fin 13 => if r.val < 8 then false else decide (r.val - 8 ≠ k.val)) = true)) := by
  sorry

/-- **Solver-Free `M4` Nonexistence of Slice `U` (`S_1 = 8, S_4 = 1`)**:
No degree-`≤ 4` Boolean function `g : {0,1}^8 → {0,1}` satisfies `S_1(g) = 8` and `S_4(g) = 1`
(in particular eliminating the unified `D = 8` slice `U = (1, 8, 16, 9, 1, 10, 14, 5, 0)` via
the 7-subcube mod-3 identity `S_7 ≡ 35 ≡ 2 (mod 3)`). -/
theorem no_deg4_dim8_u_slice :
    ∀ (g : BooleanFun 8) (P : MvPolynomial (Fin 8) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 8, m i) ≤ 4) →
      (∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if g x then 1 else 0) →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ g x = true)).card = 8 →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 4 ∧ g x = true)).card = 1 →
      False := by
  sorry

/-- **Solver-Free `M4` Nonexistence of Slice `P1` (`S_0 = 0, S_1 = 8, S_2 = 28, S_5 ∈ {1, 2}`)**:
No degree-`≤ 4` Boolean function `g : {0,1}^8 → {0,1}` satisfies `g(0) = false`, `S_1(g) = 8`,
`S_2(g) = 28`, and `1 ≤ S_5(g) ≤ 2` (in particular eliminating `P1 = (0, 8, 28, 33, 13, 2, 6, 5, 1)`
via the 7-subcube mod-3 identity `S_5(g|_{x_i=0}) ≡ 0 (mod 3)`). -/
theorem no_deg4_dim8_p1_slice :
    ∀ (g : BooleanFun 8) (P : MvPolynomial (Fin 8) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 8, m i) ≤ 4) →
      (∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if g x then 1 else 0) →
      g (fun _ => false) = false →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ g x = true)).card = 8 →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 2 ∧ g x = true)).card = 28 →
      1 ≤ (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 5 ∧ g x = true)).card →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 5 ∧ g x = true)).card ≤ 2 →
      False := by
  sorry

/-- **Unified `P2 / P3 ⇒ U` Forcing Theorem (`D = 8, w = (2^8, 1^5)`)**:
Any normalized, origin-sensitive `D = 8, w = (2^8, 1^5)` Boolean function whose heavy base slice
`F_0` has profile `P2` or `P3` forces at least one (in fact `≥ 3` for `P2` and all `5` for `P3`)
unit light slice `F_{e_j}` to satisfy `S_1(F_{e_j}) = 8` and `S_4(F_{e_j}) = 1` (slice `U`). -/
theorem d8_2x8_1x5_p2_p3_forces_u_slice :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      let sK : ℕ → ℕ := fun k =>
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = k ∧
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) = true)).card
      sK 2 = 28 →
      ((sK 3 = 34 ∧ sK 4 = 16) ∨ (sK 3 = 35 ∧ sK 4 = 21)) →
      ∃ j : Fin 5,
        let Fj : BooleanFun 8 := fun x =>
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val))
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ Fj x = true)).card = 8 ∧
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 4 ∧ Fj x = true)).card = 1 := by
  sorry

/-- **Unconditional End-to-End `M4` Closure for `D = 8, w = (2^8, 1^k)` (`∀ k ≥ 5`)**:
For every `k ≥ 5`, no normalized, origin-sensitive Boolean function `F : {0,1}^{8+k} → {0,1}`
admits a real polynomial representation of weighted degree `≤ 8` under weights `(2^8, 1^k)`. -/
theorem weighted_d8_no_2_8_1_k_poly :
    ∀ (k : ℕ), 5 ≤ k →
    ∀ (F : BooleanFun (8 + k)) (P : MvPolynomial (Fin (8 + k)) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin (8 + k), (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin (8 + k) → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin (8 + k), F (fun j => decide (j = i)) = true) →
      False := by
  sorry

/-- **Universal Subcube Layer-`r` Möbius–Krawtchouk Identity (`d < r ≤ m`)**:
For any Boolean function `g : {0,1}^m → {0,1}` represented by a real polynomial of total
degree `≤ d` and any Hamming layer `d < r ≤ m`:
`S_r(g) = ∑_{k=0}^d (-1)^{d-k} C(r - k - 1, d - k) C(m - k, r - k) S_k(g)`. -/
theorem subcube_layer_r_mobius_identity :
    ∀ {m d r : ℕ}, d < r → r ≤ m →
    ∀ (g : BooleanFun m) (P : MvPolynomial (Fin m) ℝ),
      (∀ mon ∈ P.support, (∑ i : Fin m, mon i) ≤ d) →
      (∀ y : Fin m → Bool,
        MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0) P = if g y then 1 else 0) →
      ((Finset.univ.filter (fun y : Fin m → Bool =>
          (Finset.univ.filter (fun i : Fin m => y i = true)).card = r ∧ g y = true)).card : ℤ) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - k) * (Nat.choose (r - k - 1) (d - k) : ℤ) *
            (Nat.choose (m - k) (r - k) : ℤ) *
            ((Finset.univ.filter (fun y : Fin m → Bool =>
              (Finset.univ.filter (fun i : Fin m => y i = true)).card = k ∧ g y = true)).card : ℤ) := by
  sorry

/-- **Universal Subcube Top-Evaluation Möbius–Layer Identity (`d < m`)**:
For any Boolean function `g : {0,1}^m → {0,1}` represented by a real polynomial of total
degree `≤ d` (`d < m`):
`g(1^m) = ∑_{k=0}^d (-1)^{d-k} C(m - k - 1, d - k) S_k(g)`. -/
theorem subcube_top_eval_mobius_layer_identity :
    ∀ {m d : ℕ}, d < m →
    ∀ (g : BooleanFun m) (P : MvPolynomial (Fin m) ℝ),
      (∀ mon ∈ P.support, (∑ i : Fin m, mon i) ≤ d) →
      (∀ y : Fin m → Bool,
        MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0) P = if g y then 1 else 0) →
      (if g (fun _ => true) then (1 : ℤ) else 0) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - k) * (Nat.choose (m - k - 1) (d - k) : ℤ) *
            ((Finset.univ.filter (fun y : Fin m → Bool =>
              (Finset.univ.filter (fun i : Fin m => y i = true)).card = k ∧ g y = true)).card : ℤ) := by
  sorry

/-- **Self-Dual `(14, 5)` Subcube Congruence Rigidity**:
For any normalized, origin-sensitive, pointwise self-dual Boolean function `f : {0,1}^14 → {0,1}`
represented by a real polynomial of total degree `≤ 5`:
- `(m = 14)` `3 ∣ (S_5(f) - 1)`
- `(|J| = 8)` `3 ∣ (S_5(J) - (2 - e(J) - f(1_{J^c})))`
- `(|J| = 11)` `3 ∣ (S_5(J) - (e(J) - f(1_{J^c})))`
- `(|J| = 13)` `3 ∣ (S_4(J) + S_5(J))`, `14 ∣ S_7(J)`, `14 ∣ (S_8(J) - 6)`, `14 ∣ (S_9(J) - (1 + 6 * e(J)))`
- `(|J| = 10)` `5 ∣ (S_5(J) - f(1_J))` and `5 ∣ S_6(J)`
- `(|J| = 12)` `7 ∣ S_6(J)`, `7 ∣ S_7(J)`, `7 ∣ (S_8(J) - 5)`, `7 ∣ (S_9(J) - (3 - e(J)))`. -/
theorem self_dual_deg5_dim14_subcube_congruences :
    ∀ (f : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ mon ∈ P.support, (∑ i : Fin 14, mon i) ≤ 5) →
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if f x then 1 else 0) →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      let supp : (Fin 14 → Bool) → Finset (Fin 14) := fun x => Finset.univ.filter (fun i => x i = true)
      let scS : Finset (Fin 14) → ℕ → ℤ := fun J k =>
        ((Finset.univ.filter (fun x : Fin 14 → Bool =>
          supp x ⊆ J ∧ (supp x).card = k ∧ f x = true)).card : ℤ)
      let scE : Finset (Fin 14) → ℤ := fun J =>
        ((Finset.univ.filter (fun x : Fin 14 → Bool =>
          supp x ⊆ J ∧ (supp x).card = 2 ∧ f x = false)).card : ℤ)
      let indVal : Finset (Fin 14) → ℤ := fun S => if f (fun i => decide (i ∈ S)) then 1 else 0
      ((3 : ℤ) ∣ (((Finset.univ.filter (fun x : Fin 14 → Bool =>
          (supp x).card = 5 ∧ f x = true)).card : ℤ) - 1)) ∧
      (∀ J : Finset (Fin 14), J.card = 8 →
        (3 : ℤ) ∣ (scS J 5 - (2 - scE J - indVal Jᶜ))) ∧
      (∀ J : Finset (Fin 14), J.card = 11 →
        (3 : ℤ) ∣ (scS J 5 - (scE J - indVal Jᶜ))) ∧
      (∀ J : Finset (Fin 14), J.card = 13 →
        (3 : ℤ) ∣ (scS J 4 + scS J 5) ∧
        (14 : ℤ) ∣ scS J 7 ∧
        (14 : ℤ) ∣ (scS J 8 - 6) ∧
        (14 : ℤ) ∣ (scS J 9 - (1 + 6 * scE J))) ∧
      (∀ J : Finset (Fin 14), J.card = 10 →
        (5 : ℤ) ∣ (scS J 5 - indVal J) ∧
        (5 : ℤ) ∣ scS J 6) ∧
      (∀ J : Finset (Fin 14), J.card = 12 →
        (7 : ℤ) ∣ scS J 6 ∧
        (7 : ℤ) ∣ scS J 7 ∧
        (7 : ℤ) ∣ (scS J 8 - 5) ∧
        (7 : ℤ) ∣ (scS J 9 - (3 - scE J))) := by
  sorry

/-- **Unconditional Pure-Integer `M4` No-Go for `D = 12, w = (3^5, 2^9)`**:
No normalized, origin-sensitive Boolean function `F : {0,1}^{14} → {0,1}` admits a real
multivariate polynomial representation of weighted degree `≤ 12` under weights `(3^5, 2^9)`.
Upgrades the final `M1` two-block configuration in Paper B to end-to-end 3-kernel `M4`. -/
theorem weighted_d12_no_3_5_2_9_poly :
    ∀ (F : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 14, (if i.val < 5 then 3 else 2) * m i) ≤ 12) →
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 14, F (fun j => decide (j = i)) = true) →
      False := by
  sorry

/-- **Parametric Infinite-Family `M4` No-Go for `D = 12, w = (3^a, 2^b)` (`∀ a ≥ 5, b ≥ 9`)**:
For all `a ≥ 5, b ≥ 9`, no normalized, origin-sensitive Boolean function `F : {0,1}^{a+b} → {0,1}`
admits a real polynomial representation of weighted degree `≤ 12` under weights `(3^a, 2^b)`. -/
theorem weighted_d12_no_3_a_2_b_poly :
    ∀ (a b : ℕ), 5 ≤ a → 9 ≤ b →
    ∀ (F : BooleanFun (a + b)) (P : MvPolynomial (Fin (a + b)) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin (a + b), (if i.val < a then 3 else 2) * m i) ≤ 12) →
      (∀ x : Fin (a + b) → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin (a + b), F (fun j => decide (j = i)) = true) →
      False := by
  sorry

/-- **Exhaustion-Free `R_{ij} = 2` No-`(+2)` Obstruction (`M4`)**:
For any normalized, origin-sensitive, pointwise self-dual degree-`≤ 5` Boolean function
`f : {0,1}^14 → {0,1}`, and any isolated pair `i ≠ j` with local pair slack `R_{ij} = 2`,
there does NOT exist a 5-subset `T ⊇ {i, j}` with `z_T = +2`. -/
theorem isolated_r2_pair_no_deg5_pos2_anomaly :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      ∀ i j : Fin 14, i ≠ j →
        rawDefDeg i = 0 → rawDefDeg j = 0 →
        rawPS i j = 2 →
        ¬ ∃ T : Finset (Fin 14), T.card = 5 ∧ i ∈ T ∧ j ∈ T ∧ rawZ T = 2 := by
  sorry

/-- **Sharpened Branch B (`S_2 = 90`) Anomaly-Count Theorem (`M4`)**:
In Branch B of `S_2(f) = 90` (no intersecting isolated clean pairs):
- Unconditionally: `p + q + n_3 + n_1 = 8`, `5 * p + 7 * n_3 + 10 * n_1 ≤ 20`, and
  `n_1 = 0 ∧ n_3 = 1 → p ≤ 1 ∧ 6 ≤ q`.
- Conditionally under explicit Full Anomaly Coverage (`∀ v : Fin 14, ∃ T ∈ anom, v ∈ T`):
  `p + n_3 ≤ 2 ∧ 6 ≤ q ∧ 114 ≤ |C_5^odd|`. -/
theorem s2_eq_90_branchB_anomaly_count_bounds :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (¬ ∃ i j k : Fin 14, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          rawDefDeg i = 0 ∧ rawDefDeg j = 0 ∧ rawDefDeg k = 0 ∧
          rawPS i j = 0 ∧ rawPS i k = 0) →
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      let p := (anom.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card
      let q := (anom.filter (fun T => T.card = 5 ∧ rawZ T = -1)).card
      let n3 := (anom.filter (fun T => T.card = 3)).card
      let n1 := (anom.filter (fun T => T.card = 1)).card
      let c5odd := ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => Odd (rawZ T))).card
      (p + q + n3 + n1 = 8 ∧
       5 * p + 7 * n3 + 10 * n1 ≤ 20 ∧
       (n1 = 0 → n3 = 1 → p ≤ 1 ∧ 6 ≤ q)) ∧
      ((∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
        p + n3 ≤ 2 ∧ 6 ≤ q ∧ 114 ≤ c5odd) := by
  sorry

/-- **Unconditional `S_2 = 91` (`N_0 = 0`) `(+2)`-Anomaly Cap (`p ≤ 9`, `M4`)**:
For any normalized, origin-sensitive, pointwise self-dual degree-`≤ 5` Boolean function
`f : {0,1}^14 → {0,1}` with `S_2(f) = 91` and no clean pair (`∀ i ≠ j, R_{ij} ≠ 0`),
at most `9` degree-5 Fourier coefficients satisfy `z_T = +2`. -/
theorem s2_eq_91_no_clean_pair_pos2_le_nine :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      (∀ i j : Fin 14, i ≠ j → rawPS i j ≠ 0) →
      (((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => T.card = 5 ∧ rawZ T = 2)).card ≤ 9 := by
  sorry

/-- **Branch B Anomaly Coverage Irreducibility & Unconditional Collapse (`M4`, Tier-12)**:
Without assuming Full Anomaly Coverage (FAC), in `S_2(f) = 90` Branch B:
- Every anomaly support `P ∈ anom` (`|anom| = 8`, `r_P = 2`) has a Private Isolated Pair
  `{i, j} ⊆ P ∩ I` (`pairSlack f i j = 2`, covered only by `P`);
- Unconditionally: `n_1 = 0`, `p = 0`, `n_3 ≤ 1`, and `(n_3, q) ∈ {(0, 8), (1, 7)}`. -/
theorem s2_eq_90_branchB_irreducibility_and_unconditional_bounds :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        rawDefDeg i = 0 → rawDefDeg j = 0 → rawDefDeg k = 0 →
        ¬ (rawPS i j = 0 ∧ rawPS i k = 0)) →
      let I : Finset (Fin 14) := Finset.univ.filter (fun k => rawDefDeg k = 0)
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      let n1 : ℕ := (anom.filter (fun T => T.card = 1)).card
      let n3 : ℕ := (anom.filter (fun T => T.card = 3)).card
      let p : ℕ := (anom.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card
      let q : ℕ := (anom.filter (fun T => T.card = 5 ∧ rawZ T = -1)).card
      anom.card = 8 ∧
      (∀ T ∈ anom, rawCS T = 2) ∧
      (∀ P ∈ anom, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ i ∈ P ∧ j ∈ P ∧
        rawPS i j = 2 ∧ ∀ T ∈ anom, i ∈ T → j ∈ T → T = P) ∧
      n1 = 0 ∧ p = 0 ∧ n3 ≤ 1 ∧ n3 + q = 8 ∧
      ((n3 = 0 ∧ q = 8) ∨ (n3 = 1 ∧ q = 7)) := by
  sorry

/-- **Unique FAC Branch B Spectrum & Isolated `R_{ij} = 2` Partner Lower Bounds (`M4`, Tier-12)**:
Under explicit Full Anomaly Coverage (`∀ v : Fin 14, ∃ T ∈ anom, v ∈ T`) in `S_2(f) = 90` Branch B:
- Unique anomaly type `(n_1, n_3, p, q) = (0, 0, 8)` (exact Fourier counts: `10 × (+1), 4 × (+2)`
  at deg 1; `108 × (-1)` at deg 3; `8 × (-1), 114 × (+1)` at deg 5; `|C_5^odd| = 122`);
- At least `47` isolated `R_{ij} = 2` pairs (`N_2^I ≥ 47`) and at least `10` isolated coordinates
  each possessing at least `8` isolated `R_{ij} = 2` partners. -/
theorem s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        rawDefDeg i = 0 → rawDefDeg j = 0 → rawDefDeg k = 0 →
        ¬ (rawPS i j = 0 ∧ rawPS i k = 0)) →
      let I : Finset (Fin 14) := Finset.univ.filter (fun k => rawDefDeg k = 0)
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      (∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
      let S1 := Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))
      let S3 := Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))
      let S5 := Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))
      (anom.filter (fun T => T.card = 1)).card = 0 ∧
      (anom.filter (fun T => T.card = 3)).card = 0 ∧
      (anom.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card = 0 ∧
      (anom.filter (fun T => T.card = 5 ∧ rawZ T = -1)).card = 8 ∧
      (S1.filter (fun T => rawZ T = 1)).card = 10 ∧
      (S1.filter (fun T => rawZ T = 2)).card = 4 ∧
      (S3.filter (fun T => rawZ T = -1)).card = 108 ∧
      (S5.filter (fun T => rawZ T = -1)).card = 8 ∧
      (S5.filter (fun T => rawZ T = 1)).card = 114 ∧
      (S5.filter (fun T => Odd (rawZ T))).card = 122 ∧
      47 ≤ ((Finset.powersetCard 2 I).filter (fun e =>
        ∃ i j, e = {i, j} ∧ i ≠ j ∧ rawPS i j = 2)).card ∧
      10 ≤ (I.filter (fun i =>
        8 ≤ ((I.erase i).filter (fun j => rawPS i j = 2)).card)).card := by
  sorry

/-- **Exact Fourier Booleanity Convolution & Mod-2 Parity (`M4`, Tier-12)**:
For every degree-`≤ 5` Boolean function `f : {0,1}^{14} → {0,1}` and every nonempty `U ⊆ Fin 14`:
exact integer convolution `∑ z_T z_{T ∆ U} = 0`, mod-2 unordered-pair parity of odd supports,
and weight-10 specialization (`A ⊔ B = U`) with Hitting-Set Intersecting Corollary. -/
theorem fourier_booleanity_convolution_exact_and_mod2_parity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      ∀ U : Finset (Fin 14), U ≠ ∅ →
        let rawZ : Finset (Fin 14) → ℤ := fun T =>
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
        let SLe5 : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)
        let oddSupp := SLe5.filter (fun T => Odd (rawZ T))
        let oddPairsU := (Finset.powersetCard 2 oddSupp).filter (fun P =>
          ∃ A B, P = {A, B} ∧ A ≠ B ∧ symmDiff A B = U)
        (∑ T ∈ SLe5, rawZ T * (if symmDiff T U ∈ SLe5 then rawZ (symmDiff T U) else 0)) = 0 ∧
        Even oddPairsU.card ∧
        (U.card = 10 →
          let S5U := Finset.powersetCard 5 U
          let odd5U := S5U.filter (fun A => Odd (rawZ A))
          let odd5PairsU := (Finset.powersetCard 2 odd5U).filter (fun P =>
            ∃ A B, P = {A, B} ∧ Disjoint A B ∧ A ∪ B = U)
          (∑ A ∈ S5U, rawZ A * rawZ (U \ A)) = 0 ∧
          Even odd5PairsU.card ∧
          ((∀ A ∈ S5U, 0 ≤ rawZ A) →
            ∀ A ∈ S5U, rawZ A = 0 ∨ rawZ (U \ A) = 0)) := by
  sorry

/-- **Single-Negative-Triangle Complex (SNTC) Exact Structure & Euler Collapse (`M4`, Tier-12)**:
For any isolated `R_{ij} = 2` pair with unique degree-5 `(-1)` anomaly `T^* = {i, j} ∪ t^*`:
`F = 10 + m` (even), `d_K(k) ∈ {3, 6, 7}` on `t^*` vs `{0, 4, 5}` outside `t^*`,
every active edge `⊄ t^*` has degree 2, every edge `⊂ t^*` has degree 2 or 4,
`2 v4 + v5 + 3 u6 + 2 u7 = 15`, `χ(K) = 1 + u3 + E4`, and exhaustion-free topological collapse
`u3 ≤ 1 ∧ E4 ≤ 1 ∧ u3 + E4 ≤ 1` (`χ(K) ∈ {1, 2}`). -/
theorem isolated_r2_single_negative_triangle_complex_structure :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      ∀ i j : Fin 14, i ≠ j →
        rawDefDeg i = 0 → rawDefDeg j = 0 →
        rawPS i j = 2 →
        ∀ Tstar : Finset (Fin 14), Tstar.card = 5 → i ∈ Tstar → j ∈ Tstar → rawZ Tstar = -1 →
        let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
        let tstar : Finset (Fin 14) := Tstar \ {i, j}
        let K : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 3 V12).filter (fun t => rawZ (insert i (insert j t)) ≠ 0)
        let Q : Finset (Fin 14) := V12.filter (fun k => rawZ {i, j, k} = -1)
        let Vact : Finset (Fin 14) := V12.filter (fun k => 0 < (K.filter (fun t => k ∈ t)).card)
        let Eact : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 2 V12).filter (fun e => 0 < (K.filter (fun t => e ⊆ t)).card)
        let u3 : ℕ := (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 3)).card
        let u6 : ℕ := (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 6)).card
        let u7 : ℕ := (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 7)).card
        let v4 : ℕ := ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)).card
        let v5 : ℕ := ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)).card
        let E4 : ℕ := ((Finset.powersetCard 2 tstar).filter (fun e => (K.filter (fun t => e ⊆ t)).card = 4)).card
        tstar ∈ K ∧ K.card = 10 + Q.card ∧ Even K.card ∧
        (∀ k ∈ tstar, (K.filter (fun t => k ∈ t)).card = 3 ∨
          (K.filter (fun t => k ∈ t)).card = 6 ∨ (K.filter (fun t => k ∈ t)).card = 7) ∧
        (∀ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 0 ∨
          (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5) ∧
        (∀ e ∈ Eact, ¬ (e ⊆ tstar) → (K.filter (fun t => e ⊆ t)).card = 2) ∧
        (∀ e ∈ Finset.powersetCard 2 tstar,
          (K.filter (fun t => e ⊆ t)).card = 2 ∨ (K.filter (fun t => e ⊆ t)).card = 4) ∧
        2 * v4 + v5 + 3 * u6 + 2 * u7 = 15 ∧
        (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 1 + (u3 : ℤ) + (E4 : ℤ) ∧
        u3 ≤ 1 ∧ E4 ≤ 1 ∧ u3 + E4 ≤ 1 ∧
        ((Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 1 ∨
         (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 2) := by
  sorry

/-- **Complete `R_{ij} = 2` Degree-3 Anomaly Complex Structure (`M4`, Tier-12)**:
For any isolated `R_{ij} = 2` pair with unique degree-3 anomaly `z_{i,j,c} ∈ {+1, -2}`:
every active edge has degree 2, `Even K.card`, `χ(K) = 2`, with `(d_K(c), F, 2 v4 + v5) = (3, 7+v5, 9)`
for `+1` and `(6, 10+v5, 12)` for `-2`. -/
theorem isolated_r2_deg3_anomaly_complex_structure :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      ∀ i j : Fin 14, i ≠ j →
        rawDefDeg i = 0 → rawDefDeg j = 0 →
        rawPS i j = 2 →
        ∀ c : Fin 14, c ≠ i → c ≠ j → (rawZ {i, j, c} = 1 ∨ rawZ {i, j, c} = -2) →
        let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
        let K : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 3 V12).filter (fun t => rawZ (insert i (insert j t)) ≠ 0)
        let Vact : Finset (Fin 14) := V12.filter (fun k => 0 < (K.filter (fun t => k ∈ t)).card)
        let Eact : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 2 V12).filter (fun e => 0 < (K.filter (fun t => e ⊆ t)).card)
        let v4 : ℕ := ((V12.erase c).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)).card
        let v5 : ℕ := ((V12.erase c).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)).card
        (∀ e ∈ Eact, (K.filter (fun t => e ⊆ t)).card = 2) ∧
        (∀ k ∈ V12.erase c, (K.filter (fun t => k ∈ t)).card = 0 ∨
          (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5) ∧
        Even K.card ∧
        (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 2 ∧
        (rawZ {i, j, c} = 1 → (K.filter (fun t => c ∈ t)).card = 3 ∧ K.card = 7 + v5 ∧ 2 * v4 + v5 = 9) ∧
        (rawZ {i, j, c} = -2 → (K.filter (fun t => c ∈ t)).card = 6 ∧ K.card = 10 + v5 ∧ 2 * v4 + v5 = 12) := by
  sorry

/-- **Orbit #41 High-Walsh Farkas Lift Impossibility (`D = 5, w = (2^1, 1^{11})`, `M4`, Tier-12)**:
No normalized, origin-sensitive, empty-defect, pointwise self-dual degree-`≤ 5` Boolean function
`F₀ : {0,1}^{11} → {0,1}` can be compatible with the unique Orbit #41 ternary cubic `Δ*`
(`8 * Δ*(y) = 8 ⇒ F₀(y) = false` and `8 * Δ*(y) = -8 ⇒ F₀(y) = true`), certified by the exact
11-bit High-Walsh Farkas dual (`8136 > 5080`, upgrading this step of `D = 5` from `M2` to `M4`). -/
theorem d5_orbit41_unique_delta_no_deg5_boolean_lift :
    ∀ F0 : BooleanFun 11, polyDegree F0 ≤ 5 →
      F0 (fun _ => false) = false →
      (∀ k : Fin 11, F0 (fun m => decide (m = k)) = true) →
      (∀ i j : Fin 11, i ≠ j → F0 (fun m => decide (m = i ∨ m = j)) = true) →
      (∀ y : Fin 11 → Bool, F0 (fun k => !y k) = !(F0 y)) →
      let delta8 : (Fin 11 → Bool) → ℤ := fun y =>
        (-2 : ℤ) * (if y 0 then -1 else 1) +
        (-1 : ℤ) * (if y 3 then -1 else 1) +
        (-1 : ℤ) * (if y 4 then -1 else 1) +
        (-1 : ℤ) * (if y 5 then -1 else 1) +
        (-1 : ℤ) * (if y 6 then -1 else 1) +
        (-1 : ℤ) * (if y 7 then -1 else 1) +
        (-1 : ℤ) * (if y 8 then -1 else 1) +
        (-1 : ℤ) * (if y 9 then -1 else 1) +
        (-1 : ℤ) * (if y 10 then -1 else 1) +
        (-1 : ℤ) * ((if y 0 then -1 else 1) * (if y 1 then -1 else 1) * (if y 3 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 1 then -1 else 1) * (if y 4 then -1 else 1)) +
        (-1 : ℤ) * ((if y 0 then -1 else 1) * (if y 2 then -1 else 1) * (if y 3 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 2 then -1 else 1) * (if y 5 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 3 then -1 else 1) * (if y 6 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 3 then -1 else 1) * (if y 7 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 4 then -1 else 1) * (if y 5 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 6 then -1 else 1) * (if y 9 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 7 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 9 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 2 then -1 else 1) * (if y 4 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 2 then -1 else 1) * (if y 5 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 3 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 5 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 2 then -1 else 1) * (if y 3 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 2 then -1 else 1) * (if y 4 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 3 then -1 else 1) * (if y 6 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 3 then -1 else 1) * (if y 7 then -1 else 1) * (if y 9 then -1 else 1)) +
        (1 : ℤ) * ((if y 3 then -1 else 1) * (if y 9 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 4 then -1 else 1) * (if y 5 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 6 then -1 else 1) * (if y 7 then -1 else 1) * (if y 9 then -1 else 1)) +
        (1 : ℤ) * ((if y 6 then -1 else 1) * (if y 7 then -1 else 1) * (if y 10 then -1 else 1))
      (∀ y : Fin 11 → Bool, delta8 y = 8 → F0 y = false) →
      (∀ y : Fin 11 → Bool, delta8 y = -8 → F0 y = true) →
      False := by
  sorry

/-- **Branch (B) + FAC Weight-10 Convolution Capacity Obstruction (`S_2 = 90`, `M4`, Tier-13)**:
In the unique FAC Branch (B) spectrum `(0, 0, 8)` on `S_2 = 90`, let `N = {A ∈ C([14], 5) : rawZ A = -1}`:
(1) `m_U ≤ 4` for all 10-subsets `U`, and sharpened `m_U ≤ 3` whenever `U` meets the defect edge `D`;
(2) `∑_{|U|=10} m_U = 1008`, `∑_v C(r_v, 2) ≥ 38`, `∑_{|U|=10} C(m_U, 2) ≥ 240`, and `|{U : m_U = 0}| ≥ 117`;
(3) `P_U + N_U = M_U`, `2 * N_U + M_U ≤ m_U`, and `P_U + 3 * N_U ≤ m_U`;
(4) Any two disjoint supports `A, B ∈ N` admit a third `C ∈ N \ {A, B}` with `C ⊆ A ∪ B`;
    if `(A ∪ B) ∩ D` is nonempty then `m_{A ∪ B} = 3` and `P_{A ∪ B} = 0`; and whenever `m_{A ∪ B} = 3`,
    the complement `(A ∪ B) \ C` is forced to satisfy `rawZ ((A ∪ B) \ C) = 1`. -/
theorem s2_eq_90_branchB_fac_weight10_capacity_obstruction :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        rawDefDeg i = 0 → rawDefDeg j = 0 → rawDefDeg k = 0 →
        ¬ (rawPS i j = 0 ∧ rawPS i k = 0)) →
      (∀ v : Fin 14, ∃ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5),
        rawCS T ≠ 0 ∧ v ∈ T) →
      let N : Finset (Finset (Fin 14)) :=
        (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => rawZ T = -1)
      let U10 : Finset (Finset (Fin 14)) := Finset.powersetCard 10 (Finset.univ : Finset (Fin 14))
      let D : Finset (Fin 14) := Finset.univ.filter (fun v => rawDefDeg v ≠ 0)
      let mU : Finset (Fin 14) → ℕ := fun U => (N.filter (fun A => A ⊆ U)).card
      let PU : Finset (Fin 14) → ℕ := fun U =>
        ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
          ∃ A B, P = {A, B} ∧ Disjoint A B ∧ rawZ A = 1 ∧ rawZ B = 1)).card
      let NU : Finset (Fin 14) → ℕ := fun U =>
        ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
          ∃ A B, P = {A, B} ∧ Disjoint A B ∧ rawZ A = -1 ∧ rawZ B = -1)).card
      let MU : Finset (Fin 14) → ℕ := fun U =>
        ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
          ∃ A B, P = {A, B} ∧ Disjoint A B ∧
            ((rawZ A = 1 ∧ rawZ B = -1) ∨ (rawZ A = -1 ∧ rawZ B = 1)))).card
      (∀ U ∈ U10, mU U ≤ 4) ∧
      (∀ U ∈ U10, (U ∩ D).Nonempty → mU U ≤ 3) ∧
      (∑ U ∈ U10, mU U) = 1008 ∧
      38 ≤ (∑ v : Fin 14, Nat.choose (N.filter (fun A => v ∈ A)).card 2) ∧
      240 ≤ (∑ U ∈ U10, Nat.choose (mU U) 2) ∧
      117 ≤ (U10.filter (fun U => mU U = 0)).card ∧
      (∀ U ∈ U10, PU U + NU U = MU U ∧ 2 * NU U + MU U ≤ mU U ∧ PU U + 3 * NU U ≤ mU U) ∧
      (∀ A ∈ N, ∀ B ∈ N, Disjoint A B → ∃ C ∈ N, C ≠ A ∧ C ≠ B ∧ C ⊆ A ∪ B) ∧
      (∀ A ∈ N, ∀ B ∈ N, Disjoint A B → ((A ∪ B) ∩ D).Nonempty → mU (A ∪ B) = 3 ∧ PU (A ∪ B) = 0) ∧
      (∀ A ∈ N, ∀ B ∈ N, Disjoint A B → mU (A ∪ B) = 3 →
        ∀ C ∈ N, C ≠ A → C ≠ B → C ⊆ A ∪ B → rawZ ((A ∪ B) \ C) = 1) := by
  sorry

/-- **Full Unconditional `S_2 = 91` (`N_0 = 0`) Anomaly-Budget Bounds (`M4`, Tier-13)**:
When `S_2(f) = 91` and no unordered pair is clean (`N_0 = 0`), unconditionally
`5 * p + 7 * n_3 + 10 * n_1 + 20 * h_5 + 27 * h_3 + 30 * h_1 ≤ 49`, forcing
`p ≤ 9`, `n_3 ≤ 7`, `n_1 ≤ 4`, and `h_1 + h_3 + h_5 ≤ 2` (at most 2 higher-slack anomalies `r_T ≥ 6`). -/
theorem s2_eq_91_no_clean_pair_full_anomaly_bounds :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      (∀ i j : Fin 14, i ≠ j → rawPS i j ≠ 0) →
      let Sle5 := (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)
      let p : ℕ := (Sle5.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card
      let n3 : ℕ := (Sle5.filter (fun T => T.card = 3 ∧ rawCS T = 2)).card
      let n1 : ℕ := (Sle5.filter (fun T => T.card = 1 ∧ rawCS T = 2)).card
      let h5 : ℕ := (Sle5.filter (fun T => T.card = 5 ∧ 6 ≤ rawCS T)).card
      let h3 : ℕ := (Sle5.filter (fun T => T.card = 3 ∧ 6 ≤ rawCS T)).card
      let h1c : ℕ := (Sle5.filter (fun T => T.card = 1 ∧ 6 ≤ rawCS T)).card
      5 * p + 7 * n3 + 10 * n1 + 20 * h5 + 27 * h3 + 30 * h1c ≤ 49 ∧
      p ≤ 9 ∧ n3 ≤ 7 ∧ n1 ≤ 4 ∧ h1c + h3 + h5 ≤ 2 := by
  sorry

end DegreeSensitivity
