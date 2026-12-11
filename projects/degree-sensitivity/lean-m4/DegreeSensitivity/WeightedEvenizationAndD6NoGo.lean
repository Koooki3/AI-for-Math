module

public import DegreeSensitivity.AntipodalSpectralRigidity
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-!
# General Weighted Evenization & End-to-End Unconditional No-Go for `D = 6, w = (3, 1^{13})`

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:

1. **General Weighted Evenization Theorem** (`weighted_evenization_general_raw`):
   For ANY even weighted degree `D`, ANY `n_h` heavy coordinates carrying positive odd
   integer weights `w_h`, and ANY `n_l` unit-weight light coordinates: if a normalized,
   origin-sensitive Boolean function `F` of weighted degree `≤ D` satisfies
   `F (fun _ => true) (fun b => decide (b ≠ k)) = true` for some light coordinate `k`,
   then `F̃(x, y) := if y k then F (!x) (!y) else F x y` preserves normalization,
   origin sensitivity, and weighted degree `≤ D`, while achieving global complement
   evenness `F̃ (!x) (!y) = F̃ x y`.

2. **Unconditional No-Go for `D = 6, w = (3, 1^{13})`** (`weighted_d6_no_3_1_13_poly_raw`):
   There does NOT exist a normalized, origin-sensitive Boolean function `F : {0,1}^{14} → {0,1}`
   represented by a real multivariate polynomial of weighted degree `≤ 6` under weights
   `w = (3, 1^{13})`.
   Proof chain (100% self-contained in Lean 4, zero external solvers):
   - Exact cleared bi-graded Krawtchouk–Farkas dual #1 (`W1`) ⇒ `∑_j F₁(1 ⊕ e_j) ≥ 5` ⇒
     apply `weighted_evenization_general` to obtain globally complement-even `F̃`.
   - Exact cleared bi-graded Krawtchouk–Farkas dual #2 (`W2`) on the 6 surviving even
     Fourier blocks ⇒ `∑_j F̃₁(e_j) ≥ 13` ⇒ `∀ j, F̃₁(e_j) = true`.
   - Ternary antisymmetric cubic slice difference `Δ(y) = F̃₁(y) - F̃₀(y) ∈ {-1, 0, 1}`
     with `Δ(0) = 1`, `Δ(e_j) = 0`, `deg(Δ) ≤ 3`, scaled Walsh coefficients `u_T = 8 Δ̂(T) ∈ ℤ`:
     `U₁ = -14`, `U₃ = 22`, `R₁ ≥ 2`, pair degrees `d_{ij} = 2(1 + Δ(e_i + e_j)) ∈ {0, 2, 4}`,
     `∑ d_{ij} = 66` ⇒ positive-degree graph has `≤ 33` edges ⇒ complement graph has `m ≥ 45`
     edges ⇒ Cauchy–Schwarz double counting gives `39 τ(Ḡ) ≥ 4 m² - 169 m ≥ 495` ⇒
     `τ(Ḡ) ≥ 13` independent triples ⇒ 3rd-order discrete difference gives `u_T ≤ -1` on
     each independent triple ⇒ `R₃ ≥ 26` ⇒ `E_Δ = 36 + R₁ + R₃ ≥ 64`, contradicting strict
     Parseval `128 E_Δ = ∑_y Δ(y)² < 8192 = 128 · 64` (since `Δ(e₀) = 0`).
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: General Weighted Evenization (Even `D`, Odd Heavy Weights, Unit Light Weights) -/

/-- Weighted degree predicate on `Fin n_h ⊕ Fin n_l` with heavy weights `w_h` and light weight `1`. -/
def HasWdeg {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (D : ℕ)
    (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) : Prop :=
  ∀ m ∈ P.support, (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D

private lemma hasWdeg_mono {n_h n_l D₁ D₂ : ℕ} {w_h : Fin n_h → ℕ}
    {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWdeg w_h D₁ P) (hle : D₁ ≤ D₂) :
    HasWdeg w_h D₂ P := fun m hm => le_trans (hP m hm) hle

private lemma hasWdeg_C {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (D : ℕ) (c : ℝ) :
    HasWdeg (n_l := n_l) w_h D (MvPolynomial.C c : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have hcoeff : (MvPolynomial.C c : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ).coeff m = 0 := by
      rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hne))]
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff
  subst hm0; simp

private lemma hasWdeg_X_inl {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (i : Fin n_h) :
    HasWdeg (n_l := n_l) w_h (w_h i) (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
  intro m hm
  have hm_eq : m = Finsupp.single (Sum.inl i) 1 := by
    have : m ∈ ({Finsupp.single (Sum.inl i) 1} : Finset _) := by
      simpa [MvPolynomial.support_X] using hm
    exact Finset.mem_singleton.mp this
  subst hm_eq
  have h1 : ∑ a : Fin n_h, w_h a * (Finsupp.single (Sum.inl i) 1 : (Fin n_h ⊕ Fin n_l) →₀ ℕ) (Sum.inl a) = w_h i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hne
      simp [Finsupp.single_apply, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∑ j : Fin n_l, (Finsupp.single (Sum.inl i) 1 : (Fin n_h ⊕ Fin n_l) →₀ ℕ) (Sum.inr j) = 0 := by
    apply Finset.sum_eq_zero; intro j _; simp
  omega

private lemma hasWdeg_X_inr {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (j : Fin n_l) :
    HasWdeg (n_l := n_l) w_h 1 (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
  intro m hm
  have hm_eq : m = Finsupp.single (Sum.inr j) 1 := by
    have : m ∈ ({Finsupp.single (Sum.inr j) 1} : Finset _) := by
      simpa [MvPolynomial.support_X] using hm
    exact Finset.mem_singleton.mp this
  subst hm_eq
  have h1 : ∑ i : Fin n_h, w_h i * (Finsupp.single (Sum.inr j) 1 : (Fin n_h ⊕ Fin n_l) →₀ ℕ) (Sum.inl i) = 0 := by
    apply Finset.sum_eq_zero; intro i _; simp
  have h2 : ∑ b : Fin n_l, (Finsupp.single (Sum.inr j) 1 : (Fin n_h ⊕ Fin n_l) →₀ ℕ) (Sum.inr b) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne
      simp [Finsupp.single_apply, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  omega

private lemma hasWdeg_add {n_h n_l D : ℕ} {w_h : Fin n_h → ℕ}
    {P Q : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWdeg w_h D P) (hQ : HasWdeg w_h D Q) :
    HasWdeg w_h D (P + Q) := by
  intro m hm
  have hmem := Finset.mem_union.mp (MvPolynomial.support_add hm)
  rcases hmem with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private lemma hasWdeg_smul {n_h n_l D : ℕ} {w_h : Fin n_h → ℕ}
    {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (c : ℝ) (hP : HasWdeg w_h D P) :
    HasWdeg w_h D (c • P) := by
  intro m hm
  have hne : (c • P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
  exact hP m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))

private lemma hasWdeg_sub {n_h n_l D : ℕ} {w_h : Fin n_h → ℕ}
    {P Q : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWdeg w_h D P) (hQ : HasWdeg w_h D Q) :
    HasWdeg w_h D (P - Q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Q]
  exact hasWdeg_add hP (hasWdeg_smul (-1) hQ)

private lemma hasWdeg_mul {n_h n_l D₁ D₂ : ℕ} {w_h : Fin n_h → ℕ}
    {P Q : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWdeg w_h D₁ P) (hQ : HasWdeg w_h D₂ Q) :
    HasWdeg w_h (D₁ + D₂) (P * Q) := by
  intro m hm
  have hmem := MvPolynomial.support_mul P Q hm
  rcases Finset.mem_add.mp hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hP m₁ hm₁
  have h2 := hQ m₂ hm₂
  have hs1 : ∑ i : Fin n_h, w_h i * (m₁ + m₂) (Sum.inl i) =
      (∑ i : Fin n_h, w_h i * m₁ (Sum.inl i)) + (∑ i : Fin n_h, w_h i * m₂ (Sum.inl i)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp [mul_add]
  have hs2 : ∑ j : Fin n_l, (m₁ + m₂) (Sum.inr j) =
      (∑ j : Fin n_l, m₁ (Sum.inr j)) + (∑ j : Fin n_l, m₂ (Sum.inr j)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; simp
  omega

private lemma hasWdeg_pow {n_h n_l D : ℕ} {w_h : Fin n_h → ℕ}
    {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWdeg w_h D P) (e : ℕ) :
    HasWdeg w_h (D * e) (P ^ e) := by
  induction e with
  | zero => simpa [MvPolynomial.C_1] using hasWdeg_C w_h 0 (1 : ℝ)
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact hasWdeg_mul ih hP

private lemma hasWdeg_sum {ι : Type*} {n_h n_l D : ℕ} {w_h : Fin n_h → ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hf : ∀ x ∈ s, HasWdeg w_h D (f x)) :
    HasWdeg w_h D (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWdeg_add (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma hasWdeg_prod {ι : Type*} {n_h n_l : ℕ} {w_h : Fin n_h → ℕ}
    (s : Finset ι) (d : ι → ℕ) (f : ι → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hf : ∀ x ∈ s, HasWdeg w_h (d x) (f x)) :
    HasWdeg w_h (∑ x ∈ s, d x) (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [MvPolynomial.C_1] using hasWdeg_C w_h 0 (1 : ℝ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasWdeg_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma hasWdeg_bind1_linear {n_h n_l D : ℕ} {w_h : Fin n_h → ℕ}
    (g : (Fin n_h ⊕ Fin n_l) → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hg_h : ∀ i : Fin n_h, HasWdeg w_h (w_h i) (g (Sum.inl i)))
    (hg_l : ∀ j : Fin n_l, HasWdeg w_h 1 (g (Sum.inr j)))
    {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWdeg w_h D P) :
    HasWdeg w_h D (MvPolynomial.bind₁ g P) := by
  rw [MvPolynomial.as_sum (p := P), map_sum]
  apply hasWdeg_sum; intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
  have hC : HasWdeg (n_l := n_l) w_h 0 (MvPolynomial.C (P.coeff m)) := hasWdeg_C (n_l := n_l) w_h 0 _
  let wt : (Fin n_h ⊕ Fin n_l) → ℕ := Sum.elim w_h (fun _ => 1)
  have hprod : HasWdeg w_h (∑ v ∈ m.support, wt v * m v) (∏ v ∈ m.support, g v ^ m v) := by
    apply hasWdeg_prod m.support (fun v => wt v * m v) (fun v => g v ^ m v)
    intro v _
    cases v with
    | inl i => exact hasWdeg_pow (hg_h i) (m (Sum.inl i))
    | inr j => exact hasWdeg_pow (hg_l j) (m (Sum.inr j))
  have hterm : HasWdeg w_h (0 + ∑ v ∈ m.support, wt v * m v)
      (MvPolynomial.C (P.coeff m) * ∏ v ∈ m.support, g v ^ m v) := hasWdeg_mul hC hprod
  have hle : 0 + ∑ v ∈ m.support, wt v * m v ≤ D := by
    rw [zero_add]
    have hfull : ∑ v ∈ m.support, wt v * m v = ∑ v : Fin n_h ⊕ Fin n_l, wt v * m v := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
    rw [hfull, Fintype.sum_sum_type]
    have h2 : ∑ j : Fin n_l, wt (Sum.inr j) * m (Sum.inr j) = ∑ j : Fin n_l, m (Sum.inr j) := by
      apply Finset.sum_congr rfl; intro j _; simp [wt]
    rw [h2]
    exact hP m hm
  have hpeq : ∏ v ∈ m.support, MvPolynomial.bind₁ g (MvPolynomial.X v ^ m v) =
      ∏ v ∈ m.support, g v ^ m v := by
    apply Finset.prod_congr rfl; intro v _; rw [map_pow, MvPolynomial.bind₁_X_right]
  rw [hpeq]
  exact hasWdeg_mono hterm hle

private lemma eval_bind1_ev {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (x : τ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) = MvPolynomial.eval (fun s => MvPolynomial.eval x (f s)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.eval_C,
      map_mul, MvPolynomial.eval_C, Finsupp.prod, map_prod, map_prod, map_prod]
    congr 1; apply Finset.prod_congr rfl; intro s _
    rw [map_pow, map_pow, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]

/-- **General Weighted Evenization Theorem**:
For ANY even weighted degree `D`, ANY `n_h` heavy coordinates with odd positive integer
weights `w_h`, and ANY `n_l` unit-weight light coordinates: if `F` is normalized,
origin-sensitive, has weighted degree `≤ D`, and satisfies `F 1 (1 ⊕ e_k) = true` at some
light coordinate `k`, then `F̃(x, y) := if y k then F (!x) (!y) else F x y` is normalized,
origin-sensitive, globally complement-even (`F̃ (!x) (!y) = F̃ x y`), and has weighted degree `≤ D`. -/
theorem weighted_evenization_general_proof
    {n_h n_l D : ℕ} (w_h : Fin n_h → ℕ)
    (hD_even : Even D) (hw_odd : ∀ i : Fin n_h, Odd (w_h i))
    (F : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool)
    (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hwdeg : HasWdeg w_h D P)
    (hrep : ∀ (x : Fin n_h → Bool) (y : Fin n_l → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (hF0 : F (fun _ => false) (fun _ => false) = false)
    (hFh : ∀ i : Fin n_h, F (fun a => decide (a = i)) (fun _ => false) = true)
    (hFl : ∀ j : Fin n_l, F (fun _ => false) (fun b => decide (b = j)) = true)
    (k : Fin n_l) (hk : F (fun _ => true) (fun b => decide (b ≠ k)) = true) :
    let Ftilde : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool :=
      fun x y => if y k then F (fun a => !x a) (fun b => !y b) else F x y
    Ftilde (fun _ => false) (fun _ => false) = false ∧
    (∀ i : Fin n_h, Ftilde (fun a => decide (a = i)) (fun _ => false) = true) ∧
    (∀ j : Fin n_l, Ftilde (fun _ => false) (fun b => decide (b = j)) = true) ∧
    (∀ x y, Ftilde (fun a => !x a) (fun b => !y b) = Ftilde x y) ∧
    ∃ Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ,
      HasWdeg w_h D Ptilde ∧
      ∀ x y, MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) Ptilde =
        boolToReal (Ftilde x y) := by
  intro Ftilde
  have h0 : Ftilde (fun _ => false) (fun _ => false) = false := by simp [Ftilde, hF0]
  have hh : ∀ i : Fin n_h, Ftilde (fun a => decide (a = i)) (fun _ => false) = true := by
    intro i; simp [Ftilde, hFh i]
  have hl : ∀ j : Fin n_l, Ftilde (fun _ => false) (fun b => decide (b = j)) = true := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      have hcomp : (fun b : Fin n_l => !decide (b = j)) = (fun b => decide (b ≠ j)) := by
        funext b; by_cases h : b = j <;> simp [h]
      simp [Ftilde, hcomp, hk]
    · have hfalse : decide (k = j) = false := by simp [Ne.symm hjk]
      simp [Ftilde, hfalse, hFl j]
  have hev : ∀ x y, Ftilde (fun a => !x a) (fun b => !y b) = Ftilde x y := by
    intro x y
    have hnn1 : (fun a : Fin n_h => !(!x a)) = x := by funext a; simp
    have hnn2 : (fun b : Fin n_l => !(!y b)) = y := by funext b; simp
    cases hyk : y k <;> simp [Ftilde, hyk, hnn1, hnn2]
  refine ⟨h0, hh, hl, hev, ?_⟩
  let toZ : (Fin n_h ⊕ Fin n_l) → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    fun v => (1 / 2 : ℝ) • (1 - MvPolynomial.X v)
  let fromZ : (Fin n_h ⊕ Fin n_l) → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    fun v => 1 - (2 : ℝ) • MvPolynomial.X v
  let negZ : (Fin n_h ⊕ Fin n_l) → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    fun v => -(MvPolynomial.X v)
  have hw_pos : ∀ i : Fin n_h, 1 ≤ w_h i := fun i => by rcases hw_odd i with ⟨m, hm⟩; omega
  have htoZ_h : ∀ i, HasWdeg w_h (w_h i) (toZ (Sum.inl i)) := fun i =>
    hasWdeg_smul _ (hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C w_h (w_h i) (1 : ℝ)) (hasWdeg_X_inl w_h i))
  have htoZ_l : ∀ j, HasWdeg w_h 1 (toZ (Sum.inr j)) := fun j =>
    hasWdeg_smul _ (hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C w_h 1 (1 : ℝ)) (hasWdeg_X_inr w_h j))
  have hfromZ_h : ∀ i, HasWdeg w_h (w_h i) (fromZ (Sum.inl i)) := fun i =>
    hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C w_h (w_h i) (1 : ℝ)) (hasWdeg_smul 2 (hasWdeg_X_inl w_h i))
  have hfromZ_l : ∀ j, HasWdeg w_h 1 (fromZ (Sum.inr j)) := fun j =>
    hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C w_h 1 (1 : ℝ)) (hasWdeg_smul 2 (hasWdeg_X_inr w_h j))
  have hnegZ_h : ∀ i, HasWdeg w_h (w_h i) (negZ (Sum.inl i)) := fun i => by
    change HasWdeg w_h (w_h i) (-(MvPolynomial.X (Sum.inl i)))
    rw [← neg_one_smul ℝ]; exact hasWdeg_smul (-1) (hasWdeg_X_inl w_h i)
  have hnegZ_l : ∀ j, HasWdeg w_h 1 (negZ (Sum.inr j)) := fun j => by
    change HasWdeg w_h 1 (-(MvPolynomial.X (Sum.inr j)))
    rw [← neg_one_smul ℝ]; exact hasWdeg_smul (-1) (hasWdeg_X_inr w_h j)
  let A : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := MvPolynomial.bind₁ toZ P
  let B : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := MvPolynomial.bind₁ negZ A
  have hA_deg : HasWdeg w_h D A := hasWdeg_bind1_linear toZ htoZ_h htoZ_l hwdeg
  have hB_deg : HasWdeg w_h D B := hasWdeg_bind1_linear negZ hnegZ_h hnegZ_l hA_deg
  let A_even : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := (1 / 2 : ℝ) • (A + B)
  let A_odd : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := (1 / 2 : ℝ) • (A - B)
  have hA_even_deg : HasWdeg w_h D A_even := hasWdeg_smul _ (hasWdeg_add hA_deg hB_deg)
  have hB_coeff : ∀ m : (Fin n_h ⊕ Fin n_l) →₀ ℕ,
      B.coeff m = (-1 : ℝ) ^ (∑ v : Fin n_h ⊕ Fin n_l, m v) * A.coeff m := by
    intro m
    have hB_eq : B = ∑ m' ∈ A.support,
        MvPolynomial.monomial m' ((-1 : ℝ) ^ (∑ v : Fin n_h ⊕ Fin n_l, m' v) * A.coeff m') := by
      change MvPolynomial.bind₁ negZ A = _
      conv_lhs => rw [MvPolynomial.as_sum (p := A)]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro m' _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
      have hprod :
          ∏ v ∈ m'.support, MvPolynomial.bind₁ negZ (MvPolynomial.X v ^ m' v) =
          MvPolynomial.C ((-1 : ℝ) ^ (∑ v : Fin n_h ⊕ Fin n_l, m' v)) *
            ∏ v ∈ m'.support, MvPolynomial.X v ^ m' v := by
        have hstep : ∀ v ∈ m'.support,
            MvPolynomial.bind₁ negZ (MvPolynomial.X v ^ m' v) =
            MvPolynomial.C ((-1 : ℝ) ^ m' v) * MvPolynomial.X v ^ m' v := by
          intro v _
          rw [map_pow, MvPolynomial.bind₁_X_right]
          change (-(MvPolynomial.X v)) ^ m' v = _
          rw [neg_eq_neg_one_mul, mul_pow]
          have hc1 : ((-1 : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) ^ m' v) =
              MvPolynomial.C ((-1 : ℝ) ^ m' v) := by
            rw [← MvPolynomial.C_1, ← map_neg, ← map_pow]
          rw [hc1]
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ← map_prod]
        congr 1; congr 1
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hnot; exact Finsupp.notMem_support_iff.mp hnot
      rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.C_mul, Finsupp.prod]
      ring
    rw [hB_eq, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro m' _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hm_not
      have h0 : A.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm_not
      simp [h0]
  have hA_odd_deg : HasWdeg w_h (D - 1) A_odd := by
    intro m hm
    have hleD : (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D :=
      (hasWdeg_smul _ (hasWdeg_sub hA_deg hB_deg)) m hm
    have hne0 : A_odd.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have htot_deg_odd : Odd (∑ v : Fin n_h ⊕ Fin n_l, m v) := by
      by_contra hnotodd
      rw [Nat.not_odd_iff_even] at hnotodd
      have hpow : (-1 : ℝ) ^ (∑ v : Fin n_h ⊕ Fin n_l, m v) = 1 := Even.neg_one_pow hnotodd
      have hc : A_odd.coeff m = 0 := by
        have hsub : A - B = A + (-1 : ℝ) • B := by rw [sub_eq_add_neg, neg_one_smul]
        change ((1 / 2 : ℝ) • (A - B)).coeff m = 0
        rw [hsub, MvPolynomial.coeff_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul,
          hB_coeff m, hpow, smul_eq_mul, smul_eq_mul]
        ring
      exact hne0 hc
    -- Weighted degree has the SAME parity as total degree because every `w_h i` is odd!
    have hsame_parity :
        ((∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j))) % 2 =
        (∑ v : Fin n_h ⊕ Fin n_l, m v) % 2 := by
      rw [Fintype.sum_sum_type]
      have hmod_h : (∑ i : Fin n_h, w_h i * m (Sum.inl i)) % 2 = (∑ i : Fin n_h, m (Sum.inl i)) % 2 := by
        rw [Finset.sum_nat_mod]
        conv_rhs => rw [Finset.sum_nat_mod]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rcases hw_odd i with ⟨t, ht⟩
        have hmul : w_h i * m (Sum.inl i) = 2 * (t * m (Sum.inl i)) + m (Sum.inl i) := by rw [ht]; ring
        rw [hmul, Nat.mul_add_mod]
      omega
    rcases htot_deg_odd with ⟨a, ha⟩
    rcases hD_even with ⟨b, hb⟩
    omega
  have hD_pos : 1 ≤ D := by
    by_cases hD0 : D = 0
    · subst hD0
      have hP0 : ∀ m ∈ P.support, m = 0 := by
        intro m hm
        have hle := hwdeg m hm
        ext v
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        cases v with
        | inl i =>
          have hi : w_h i * m (Sum.inl i) ≤ 0 := le_trans (Finset.single_le_sum (f := fun a => w_h a * m (Sum.inl a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (by omega)
          have hpos := hw_pos i
          have : m (Sum.inl i) = 0 := by nlinarith
          exact this
        | inr j =>
          have hj : m (Sum.inr j) ≤ 0 := le_trans (Finset.single_le_sum (f := fun b => m (Sum.inr b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (by omega)
          omega
      have hev0 : MvPolynomial.eval (Sum.elim (fun _ : Fin n_h => boolToReal false) (fun _ : Fin n_l => boolToReal false)) P =
          MvPolynomial.eval (Sum.elim (fun _ : Fin n_h => boolToReal false) (fun b : Fin n_l => boolToReal (decide (b = k)))) P := by
        rw [MvPolynomial.as_sum (p := P), map_sum, map_sum]
        apply Finset.sum_congr rfl; intro m hm
        rw [hP0 m hm]; simp
      rw [hrep, hrep, hF0, hFl k] at hev0
      norm_num [boolToReal] at hev0
    · omega
  let P_Z : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := A_even + MvPolynomial.X (Sum.inr k) * A_odd
  have hPZ_deg : HasWdeg w_h D P_Z := by
    apply hasWdeg_add hA_even_deg
    exact hasWdeg_mono (hasWdeg_mul (hasWdeg_X_inr w_h k) hA_odd_deg) (by omega)
  let Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := MvPolynomial.bind₁ fromZ P_Z
  refine ⟨Ptilde, hasWdeg_bind1_linear fromZ hfromZ_h hfromZ_l hPZ_deg, ?_⟩
  intro x y
  let env : (Fin n_h ⊕ Fin n_l) → ℝ := Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))
  let envZ : (Fin n_h ⊕ Fin n_l) → ℝ :=
    Sum.elim (fun i => 1 - 2 * boolToReal (x i)) (fun j => 1 - 2 * boolToReal (y j))
  have hbind_fromZ : MvPolynomial.eval env Ptilde = MvPolynomial.eval envZ P_Z := by
    unfold Ptilde; rw [eval_bind1_ev]
    have hfn : (fun s => MvPolynomial.eval env (fromZ s)) = envZ := by
      funext v; cases v with
      | inl i => simp [env, envZ, fromZ]
      | inr j => simp [env, envZ, fromZ]
    rw [hfn]
  have heval_A : MvPolynomial.eval envZ A = boolToReal (F x y) := by
    unfold A; rw [eval_bind1_ev, ← hrep x y]
    have hfn : (fun s => MvPolynomial.eval envZ (toZ s)) = env := by
      funext v; cases v with
      | inl i => simp [env, envZ, toZ]
      | inr j => simp [env, envZ, toZ]
    rw [hfn]
  have heval_B : MvPolynomial.eval envZ B = boolToReal (F (fun a => !x a) (fun b => !y b)) := by
    unfold B A; rw [eval_bind1_ev, eval_bind1_ev, ← hrep (fun a => !x a) (fun b => !y b)]
    have hfn : (fun s => MvPolynomial.eval (fun t => MvPolynomial.eval envZ (negZ t)) (toZ s)) =
        Sum.elim (fun a => boolToReal (!x a)) (fun b => boolToReal (!y b)) := by
      funext v; cases v with
      | inl i =>
        simp only [toZ, negZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one,
          MvPolynomial.eval_C, MvPolynomial.eval_X, map_neg, envZ, Sum.elim_inl]
        cases hxi : x i <;> simp [hxi, boolToReal] <;> ring
      | inr j =>
        simp only [toZ, negZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one,
          MvPolynomial.eval_C, MvPolynomial.eval_X, map_neg, envZ, Sum.elim_inr]
        cases hyj : y j <;> simp [hyj, boolToReal] <;> ring
    rw [hfn]
  rw [hbind_fromZ]
  simp only [P_Z, A_even, A_odd, MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_sub,
    MvPolynomial.eval_C, MvPolynomial.eval_X, heval_A, heval_B]
  simp only [envZ, Sum.elim_inr]
  cases hyk : y k
  · simp only [Ftilde, hyk, Bool.false_eq_true, ↓reduceIte, boolToReal]; ring
  · simp only [Ftilde, hyk, ↓reduceIte, boolToReal]
    cases F x y <;> cases F (fun a => !x a) (fun b => !y b) <;> norm_num

/-! ### Part 2: Exact Bi-Graded Krawtchouk Layer Orthogonality for `D = 6, w = (3, 1^{13})` -/

/-- Exact integer layer sum `∑_{|y| = l} χ_T(y)` for any `T ⊆ Fin 13` of size `b`, independent of `T`. -/
private def krawSum13 (b l : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (b + 1),
    (-1 : ℤ) ^ r * (Nat.choose b r : ℤ) * (Nat.choose (13 - b) (l - r) : ℤ) *
      (if r ≤ l then (1 : ℤ) else 0)

/-- Exact integer sum of `walshSign T y` over the Hamming layer `|y| = l` in `Fin 13 → Bool`. -/
private lemma sum_layer_walshSign_13 (T : Finset (Fin 13)) (l : ℕ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l), walshSign T y =
      krawSum13 T.card l := by
  -- Biject `{y : |y| = l}` with `{S : Finset (Fin 13) | S.card = l}` via `supportOf` / `indicator`,
  -- then partition by `r = (S ∩ T).card`.
  have hbij : ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l), walshSign T y =
      ∑ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin 13)), (-1 : ℤ) ^ (S ∩ T).card := by
    refine Finset.sum_bij (fun y _ => supportOf y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ hEq
      rw [← indicator_supportOf y₁, ← indicator_supportOf y₂, hEq]
    · intro S hS
      refine ⟨indicator S, ?_, supportOf_indicator S⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2⟩
    · intro y _
      unfold walshSign
      have hprod : ∏ i ∈ T, (if y i = true then (-1 : ℤ) else 1) =
          ∏ i ∈ T.filter (fun i => y i = true), (-1 : ℤ) := by
        rw [Finset.prod_filter]
      rw [hprod, Finset.prod_const]
      congr 1
      have hset : T.filter (fun i => y i = true) = supportOf y ∩ T := by
        ext i; simp [supportOf, and_comm]
      rw [hset]
  rw [hbij]
  -- Partition `powersetCard l univ` by `r = (S ∩ T).card ∈ range (T.card + 1)`.
  have hpart :
      ∑ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin 13)), (-1 : ℤ) ^ (S ∩ T).card =
      ∑ r ∈ Finset.range (T.card + 1),
        ∑ S ∈ (Finset.powersetCard l (Finset.univ : Finset (Fin 13))).filter (fun S => (S ∩ T).card = r),
          (-1 : ℤ) ^ r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S ∩ T).card)
      (t := Finset.range (T.card + 1))]
    · apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro S hS
      rw [(Finset.mem_filter.mp hS).2]
    · intro S _
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)
  rw [hpart]
  unfold krawSum13
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hrl : r ≤ l
  · rw [if_pos hrl, mul_one]
    -- Count `{S : |S| = l, |S ∩ T| = r}` via bijection with `powersetCard r T × powersetCard (l - r) Tᶜ`.
    have hcard :
        ((Finset.powersetCard l (Finset.univ : Finset (Fin 13))).filter (fun S => (S ∩ T).card = r)).card =
        Nat.choose T.card r * Nat.choose (13 - T.card) (l - r) := by
      have hbij2 :
          ((Finset.powersetCard l (Finset.univ : Finset (Fin 13))).filter (fun S => (S ∩ T).card = r)).card =
          (Finset.powersetCard r T ×ˢ Finset.powersetCard (l - r) Tᶜ).card := by
        refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSl, hSr⟩
          have hcardS : S.card = l := (Finset.mem_powersetCard.mp hSl).2
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          refine ⟨⟨Finset.inter_subset_right, hSr⟩, ⟨?_, ?_⟩⟩
          · intro x hx; rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hx).2
          · dsimp only
            have hs := Finset.card_sdiff_add_card_inter S T
            rw [hSr, hcardS] at hs
            omega
        · intro S₁ _ S₂ _ hEq
          have h1 : S₁ ∩ T = S₂ ∩ T := congrArg Prod.fst hEq
          have h2 : S₁ \ T = S₂ \ T := congrArg Prod.snd hEq
          rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T, h1, h2]
        · rintro ⟨A, B⟩ hAB
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
          rcases hAB with ⟨⟨hAT, hAc⟩, ⟨hBTc, hBc⟩⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]; intro x hxA hxB
            exact Finset.mem_compl.mp (hBTc hxB) (hAT hxA)
          refine ⟨A ∪ B, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
            · have hinter : (A ∪ B) ∩ T = A := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨hxA | hxB, hxT⟩
                  · exact hxA
                  · exact absurd hxT (Finset.mem_compl.mp (hBTc hxB))
                · intro hxA; exact ⟨Or.inl hxA, hAT hxA⟩
              rw [hinter, hAc]
          · ext x
            · simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hxA | hxB, hxT⟩
                · exact hxA
                · exact absurd hxT (Finset.mem_compl.mp (hBTc hxB))
              · intro hxA; exact ⟨Or.inl hxA, hAT hxA⟩
            · simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨hxA | hxB, hxT⟩
                · exact absurd (hAT hxA) hxT
                · exact hxB
              · intro hxB; exact ⟨Or.inr hxB, Finset.mem_compl.mp (hBTc hxB)⟩
      rw [hbij2, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin]
    rw [hcard]; push_cast; ring
  · rw [if_neg hrl, mul_zero]
    have hempty : (Finset.powersetCard l (Finset.univ : Finset (Fin 13))).filter (fun S => (S ∩ T).card = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hEq
      have hle : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      have hcardS : S.card = l := (Finset.mem_powersetCard.mp hS).2
      omega
    rw [hempty, Finset.card_empty]; simp

/-- Un-averaged bi-graded signed layer sum `L(b, l) = ∑_{|y| = l} (1 - 2 F(b, y))`. -/
private def layerH13 (F : Bool → (Fin 13 → Bool) → Bool) (b : Bool) (l : ℕ) : ℤ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l),
    hInt (F b) y

/-- Cardinality of Hamming layer `l` in `{0,1}^{13}` is `Nat.choose 13 l`. -/
private lemma card_layer13 (l : ℕ) :
    (Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l)).card = Nat.choose 13 l := by
  have hbij : (Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l)).card =
      (Finset.powersetCard l (Finset.univ : Finset (Fin 13))).card := by
    refine Finset.card_bij (fun y _ => supportOf y) ?_ ?_ ?_
    · intro y hy; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ hEq; rw [← indicator_supportOf y₁, ← indicator_supportOf y₂, hEq]
    · intro S hS
      refine ⟨indicator S, ?_, supportOf_indicator S⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma abs_layerH13_le (F : Bool → (Fin 13 → Bool) → Bool) (b : Bool) (l : ℕ) :
    -(Nat.choose 13 l : ℤ) ≤ layerH13 F b l ∧ layerH13 F b l ≤ (Nat.choose 13 l : ℤ) := by
  unfold layerH13
  have hle1 : ∀ y, hInt (F b) y ≤ 1 := fun y => by cases hf : F b y <;> simp [hf, hInt, boolToInt]
  have hge1 : ∀ y, (-1 : ℤ) ≤ hInt (F b) y := fun y => by cases hf : F b y <;> simp [hf, hInt, boolToInt]
  have hub : ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l), hInt (F b) y ≤
      ∑ _y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l), (1 : ℤ) :=
    Finset.sum_le_sum (fun y _ => hle1 y)
  have hlb : ∑ _y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l), (-1 : ℤ) ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l), hInt (F b) y :=
    Finset.sum_le_sum (fun y _ => hge1 y)
  rw [Finset.sum_const, nsmul_eq_mul, card_layer13] at hub hlb
  constructor <;> linarith

/-- Real Walsh expansion of `h(b, y) = 1 - 2 F(b, y)` directly from a polynomial `P` of
weighted degree `≤ 6` under `(3, 1^{13})`: `h(b, y)` is a linear combination of characters
`(±1)^a * χ_T(y)` with `3*a + |T| ≤ 6` (and if `F (!b) (!y) = F b y`, only `Even (a + |T|)`). -/
private lemma walsh_orthogonality_w6_13
    (F : Bool → (Fin 13 → Bool) → Bool)
    (P : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ)
    (hwdeg : HasWdeg (fun _ : Fin 1 => 3) 6 P)
    (hrep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P =
        boolToReal (F b y))
    (W : Bool → Fin 14 → ℤ)
    (horth : ∀ (a : Fin 2) (bl : Fin 7), 3 * a.val + bl.val ≤ 6 →
      ∑ l : Fin 14,
        (W false l * krawSum13 bl.val l.val +
         W true l * (-1 : ℤ) ^ a.val * krawSum13 bl.val l.val) = 0) :
    ∑ l : Fin 14, (W false l * layerH13 F false l.val + W true l * layerH13 F true l.val) = 0 := by
  -- Express `h_R(b, y) = 1 - 2 P(b, y)` in `±1` variables via `toZ`, then expand monomial-by-monomial!
  let toZ : (Fin 1 ⊕ Fin 13) → MvPolynomial (Fin 1 ⊕ Fin 13) ℝ :=
    fun v => (1 / 2 : ℝ) • (1 - MvPolynomial.X v)
  let Q : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ := 1 - (2 : ℝ) • MvPolynomial.bind₁ toZ P
  have hQ_deg : HasWdeg (fun _ : Fin 1 => 3) 6 Q := by
    have htoZ_h : ∀ i : Fin 1, HasWdeg (fun _ : Fin 1 => 3) 3 (toZ (Sum.inl i)) := fun i =>
      hasWdeg_smul _ (hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C _ 3 (1 : ℝ)) (hasWdeg_X_inl _ i))
    have htoZ_l : ∀ j : Fin 13, HasWdeg (fun _ : Fin 1 => 3) 1 (toZ (Sum.inr j)) := fun j =>
      hasWdeg_smul _ (hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C _ 1 (1 : ℝ)) (hasWdeg_X_inr _ j))
    exact hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C _ 6 (1 : ℝ))
      (hasWdeg_smul 2 (hasWdeg_bind1_linear toZ htoZ_h htoZ_l hwdeg))
  have hQ_eval : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) Q =
        (hInt (F b) y : ℝ) := by
    intro b y
    unfold Q
    rw [MvPolynomial.smul_eq_C_mul, map_sub, map_one, map_mul, MvPolynomial.eval_C, eval_bind1_ev]
    have hfn : (fun s => MvPolynomial.eval
        (Sum.elim (fun _ : Fin 1 => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) (toZ s)) =
        Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j)) := by
      funext v; cases v with
      | inl i =>
        simp only [toZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl]
        cases b <;> norm_num [boolToReal]
      | inr j =>
        simp only [toZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
        cases y j <;> norm_num [boolToReal]
    rw [hfn, hrep b y]
    cases hf : F b y <;> norm_num [hf, hInt, boolToInt, boolToReal]
  -- Cast the integer goal to `ℝ`, substitute `Q` as a sum over `m ∈ Q.support`, and swap sums!
  suffices hR : ((∑ l : Fin 14, (W false l * layerH13 F false l.val + W true l * layerH13 F true l.val) : ℤ) : ℝ) = 0 by
    exact_mod_cast hR
  push_cast
  have hterm_zero : ∀ m ∈ Q.support,
      ∑ l : Fin 14,
        ((W false l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m))) +
         (W true l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)))) = 0 := by
    intro m hm
    have hm_wdeg := hQ_deg m hm
    -- Reduce each exponent mod 2 since `(±1)^e = (±1)^(e % 2)`!
    let a : Fin 2 := ⟨m (Sum.inl 0) % 2, Nat.mod_lt _ (by decide)⟩
    let T : Finset (Fin 13) := Finset.univ.filter (fun j : Fin 13 => m (Sum.inr j) % 2 = 1)
    have hT_le : T.card ≤ ∑ j : Fin 13, m (Sum.inr j) := by
      calc T.card = ∑ _j ∈ T, 1 := by simp
        _ ≤ ∑ j ∈ T, m (Sum.inr j) := Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
        _ ≤ ∑ j : Fin 13, m (Sum.inr j) := Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    have ha_le : 3 * a.val ≤ ∑ i : Fin 1, 3 * m (Sum.inl i) := by
      rw [Fin.sum_univ_one]
      have hmod : a.val ≤ m (Sum.inl 0) := Nat.mod_le (m (Sum.inl 0)) 2
      omega
    have h3a_T : 3 * a.val + T.card ≤ 6 := by
      rw [Fin.sum_univ_one] at hm_wdeg
      dsimp only at hm_wdeg
      rw [Fin.sum_univ_one] at ha_le
      omega
    have hT_lt7 : T.card < 7 := by omega
    have hev_m : ∀ (b : Bool) (y : Fin 13 → Bool),
        MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
          (MvPolynomial.monomial m (Q.coeff m)) =
        Q.coeff m * (if b then (-1 : ℝ) ^ a.val else 1) * (walshSign T y : ℝ) := by
      intro b y
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      have hfull : ∏ v ∈ m.support, (Sum.elim (fun _ : Fin 1 => if b then (-1 : ℝ) else 1)
            (fun j : Fin 13 => if y j then (-1 : ℝ) else 1) v) ^ m v =
          ∏ v : Fin 1 ⊕ Fin 13, (Sum.elim (fun _ : Fin 1 => if b then (-1 : ℝ) else 1)
            (fun j : Fin 13 => if y j then (-1 : ℝ) else 1) v) ^ m v := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro v _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
      rw [hfull, Fintype.prod_sum_type, Fin.prod_univ_one]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hpm : ∀ (s : Bool) (e : ℕ), (if s then (-1 : ℝ) else 1) ^ e = (if s then (-1 : ℝ) ^ (e % 2) else 1) := by
        intro s e
        cases s
        · simp
        · simp only [↓reduceIte]
          have hdiv := Nat.div_add_mod e 2
          conv_lhs => rw [← hdiv, pow_add, pow_mul]
          norm_num
      have hhead : (if b then (-1 : ℝ) else 1) ^ m (Sum.inl 0) = (if b then (-1 : ℝ) ^ a.val else 1) :=
        hpm b (m (Sum.inl 0))
      have htail : ∏ j : Fin 13, (if y j then (-1 : ℝ) else 1) ^ m (Sum.inr j) = (walshSign T y : ℝ) := by
        unfold walshSign; push_cast
        rw [← Finset.prod_subset (Finset.subset_univ T)]
        · apply Finset.prod_congr rfl; intro j hj
          have h1 : m (Sum.inr j) % 2 = 1 := (Finset.mem_filter.mp hj).2
          rw [hpm (y j) (m (Sum.inr j)), h1, pow_one]
        · intro j _ hnot
          have h0 : m (Sum.inr j) % 2 = 0 := by
            have hne : m (Sum.inr j) % 2 ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            omega
          rw [hpm (y j) (m (Sum.inr j)), h0, pow_zero]
          cases y j <;> rfl
      rw [hhead, htail]; ring
    -- Plug `hev_m` and `sum_layer_walshSign_13` into the sum over `l`!
    have hfactor :
        ∑ l : Fin 14,
          ((W false l : ℝ) *
            (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m (Q.coeff m))) +
           (W true l : ℝ) *
            (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m (Q.coeff m)))) =
        Q.coeff m * ((∑ l : Fin 14,
          (W false l * krawSum13 T.card l.val +
           W true l * (-1 : ℤ) ^ a.val * krawSum13 T.card l.val) : ℤ) : ℝ) := by
      push_cast; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      have hf0 : ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) =
          Q.coeff m * (krawSum13 T.card l.val : ℝ) := by
        have h1 : ∀ y, MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) = Q.coeff m * (walshSign T y : ℝ) := by
          intro y; simpa using hev_m false y
        simp_rw [h1, ← Finset.mul_sum]
        congr 1; exact_mod_cast sum_layer_walshSign_13 T l.val
      have hf1 : ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) =
          Q.coeff m * (-1 : ℝ) ^ a.val * (krawSum13 T.card l.val : ℝ) := by
        have h1 : ∀ y, MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) = Q.coeff m * (-1 : ℝ) ^ a.val * (walshSign T y : ℝ) := by
          intro y; simpa using hev_m true y
        simp_rw [h1, ← Finset.mul_sum]
        congr 1; exact_mod_cast sum_layer_walshSign_13 T l.val
      rw [hf0, hf1]; ring
    rw [hfactor]
    have h0 := horth a ⟨T.card, hT_lt7⟩ h3a_T
    rw [h0]; simp
  -- Combine `hterm_zero` over `m ∈ Q.support`!
  have hsum_eq :
      ∑ l : Fin 14, ((W false l : ℝ) * (layerH13 F false l.val : ℝ) + (W true l : ℝ) * (layerH13 F true l.val : ℝ)) =
      ∑ m ∈ Q.support, ∑ l : Fin 14,
        ((W false l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m))) +
         (W true l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    have hL : ∀ b : Bool,
        (layerH13 F b l.val : ℝ) =
        ∑ m ∈ Q.support, ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
          MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
            (MvPolynomial.monomial m (Q.coeff m)) := by
      intro b
      unfold layerH13; push_cast
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [← hQ_eval b y]
      conv_lhs => rw [MvPolynomial.as_sum (p := Q)]
      rw [map_sum]
    have hL0 := hL false
    have hL1 := hL true
    simp only [Bool.false_eq_true, ↓reduceIte] at hL0
    simp only [↓reduceIte] at hL1
    rw [hL0, hL1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  exact Finset.sum_eq_zero hterm_zero

set_option maxHeartbeats 400000 in
/-- Evenized version of `walsh_orthogonality_w6_13`: when `F (!b) (!y) = F b y`, only even
`(a, b_l)` blocks (`(a + b_l) % 2 = 0`) survive! -/
private lemma walsh_orthogonality_w6_13_even
    (F : Bool → (Fin 13 → Bool) → Bool)
    (P : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ)
    (hwdeg : HasWdeg (fun _ : Fin 1 => 3) 6 P)
    (hrep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P =
        boolToReal (F b y))
    (heven : ∀ (b : Bool) (y : Fin 13 → Bool), F (!b) (fun j => !y j) = F b y)
    (W : Bool → Fin 14 → ℤ)
    (horth : ∀ (a : Fin 2) (bl : Fin 7), 3 * a.val + bl.val ≤ 6 → (a.val + bl.val) % 2 = 0 →
      ∑ l : Fin 14,
        (W false l * krawSum13 bl.val l.val +
         W true l * (-1 : ℤ) ^ a.val * krawSum13 bl.val l.val) = 0) :
    ∑ l : Fin 14, (W false l * layerH13 F false l.val + W true l * layerH13 F true l.val) = 0 := by
  -- Replace `Q` by its even part `(Q(z) + Q(-z)) / 2`, which still evaluates to `hInt (F b) y`
  -- by `heven` and has ONLY even-total-degree monomials!
  let toZ : (Fin 1 ⊕ Fin 13) → MvPolynomial (Fin 1 ⊕ Fin 13) ℝ :=
    fun v => (1 / 2 : ℝ) • (1 - MvPolynomial.X v)
  let negZ : (Fin 1 ⊕ Fin 13) → MvPolynomial (Fin 1 ⊕ Fin 13) ℝ := fun v => -(MvPolynomial.X v)
  let Q0 : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ := 1 - (2 : ℝ) • MvPolynomial.bind₁ toZ P
  let Q1 : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ := MvPolynomial.bind₁ negZ Q0
  let Q : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ := (1 / 2 : ℝ) • (Q0 + Q1)
  have hQ0_deg : HasWdeg (fun _ : Fin 1 => 3) 6 Q0 := by
    have htoZ_h : ∀ i : Fin 1, HasWdeg (fun _ : Fin 1 => 3) 3 (toZ (Sum.inl i)) := fun i =>
      hasWdeg_smul _ (hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C _ 3 (1 : ℝ)) (hasWdeg_X_inl _ i))
    have htoZ_l : ∀ j : Fin 13, HasWdeg (fun _ : Fin 1 => 3) 1 (toZ (Sum.inr j)) := fun j =>
      hasWdeg_smul _ (hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C _ 1 (1 : ℝ)) (hasWdeg_X_inr _ j))
    exact hasWdeg_sub (by simpa [MvPolynomial.C_1] using hasWdeg_C _ 6 (1 : ℝ))
      (hasWdeg_smul 2 (hasWdeg_bind1_linear toZ htoZ_h htoZ_l hwdeg))
  have hQ1_deg : HasWdeg (fun _ : Fin 1 => 3) 6 Q1 := by
    have hneg_h : ∀ i : Fin 1, HasWdeg (fun _ : Fin 1 => 3) 3 (negZ (Sum.inl i)) := fun i => by
      change HasWdeg _ 3 (-(MvPolynomial.X (Sum.inl i))); rw [← neg_one_smul ℝ]; exact hasWdeg_smul (-1) (hasWdeg_X_inl _ i)
    have hneg_l : ∀ j : Fin 13, HasWdeg (fun _ : Fin 1 => 3) 1 (negZ (Sum.inr j)) := fun j => by
      change HasWdeg _ 1 (-(MvPolynomial.X (Sum.inr j))); rw [← neg_one_smul ℝ]; exact hasWdeg_smul (-1) (hasWdeg_X_inr _ j)
    exact hasWdeg_bind1_linear negZ hneg_h hneg_l hQ0_deg
  have hQ_deg : HasWdeg (fun _ : Fin 1 => 3) 6 Q := hasWdeg_smul _ (hasWdeg_add hQ0_deg hQ1_deg)
  have hQ1_coeff : ∀ m : (Fin 1 ⊕ Fin 13) →₀ ℕ,
      Q1.coeff m = (-1 : ℝ) ^ (∑ v : Fin 1 ⊕ Fin 13, m v) * Q0.coeff m := by
    intro m
    have hEq : Q1 = ∑ m' ∈ Q0.support,
        MvPolynomial.monomial m' ((-1 : ℝ) ^ (∑ v : Fin 1 ⊕ Fin 13, m' v) * Q0.coeff m') := by
      change MvPolynomial.bind₁ negZ Q0 = _
      conv_lhs => rw [MvPolynomial.as_sum (p := Q0)]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro m' _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
      have hprod :
          ∏ v ∈ m'.support, MvPolynomial.bind₁ negZ (MvPolynomial.X v ^ m' v) =
          MvPolynomial.C ((-1 : ℝ) ^ (∑ v : Fin 1 ⊕ Fin 13, m' v)) *
            ∏ v ∈ m'.support, MvPolynomial.X v ^ m' v := by
        have hstep : ∀ v ∈ m'.support,
            MvPolynomial.bind₁ negZ (MvPolynomial.X v ^ m' v) =
            MvPolynomial.C ((-1 : ℝ) ^ m' v) * MvPolynomial.X v ^ m' v := by
          intro v _
          rw [map_pow, MvPolynomial.bind₁_X_right]
          change (-(MvPolynomial.X v)) ^ m' v = _
          rw [neg_eq_neg_one_mul, mul_pow]
          have hc1 : ((-1 : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ) ^ m' v) = MvPolynomial.C ((-1 : ℝ) ^ m' v) := by
            rw [← MvPolynomial.C_1, ← map_neg, ← map_pow]
          rw [hc1]
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ← map_prod]
        congr 1; congr 1; rw [Finset.prod_pow_eq_pow_sum]
        congr 1; apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hnot; exact Finsupp.notMem_support_iff.mp hnot
      rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.C_mul, Finsupp.prod]; ring
    rw [hEq, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro m' _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hm_not; simp [MvPolynomial.notMem_support_iff.mp hm_not]
  have hQ_even_supp : ∀ m ∈ Q.support, Even (∑ v : Fin 1 ⊕ Fin 13, m v) := by
    intro m hm
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hne : Q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hc : Q.coeff m = 0 := by
      change ((1 / 2 : ℝ) • (Q0 + Q1)).coeff m = 0
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_add, hQ1_coeff m, Odd.neg_one_pow hodd, smul_eq_mul]
      ring
    exact hne hc
  have hQ0_eval : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) Q0 =
        (hInt (F b) y : ℝ) := by
    intro b y; unfold Q0
    rw [MvPolynomial.smul_eq_C_mul, map_sub, map_one, map_mul, MvPolynomial.eval_C, eval_bind1_ev]
    have hfn : (fun s => MvPolynomial.eval
        (Sum.elim (fun _ : Fin 1 => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) (toZ s)) =
        Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j)) := by
      funext v; cases v with
      | inl i =>
        simp only [toZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl]
        cases b <;> norm_num [boolToReal]
      | inr j =>
        simp only [toZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
        cases y j <;> norm_num [boolToReal]
    rw [hfn, hrep b y]; cases hf : F b y <;> norm_num [hf, hInt, boolToInt, boolToReal]
  have hQ_eval : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) Q =
        (hInt (F b) y : ℝ) := by
    intro b y
    have hQ1_ev : MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) Q1 =
        (hInt (F (!b)) (fun j => !y j) : ℝ) := by
      unfold Q1; rw [eval_bind1_ev, ← hQ0_eval (!b) (fun j => !y j)]
      have hfn : (fun s => MvPolynomial.eval
          (Sum.elim (fun _ : Fin 1 => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) (negZ s)) =
          Sum.elim (fun _ => if !b then (-1 : ℝ) else 1) (fun j => if !y j then (-1 : ℝ) else 1) := by
        funext v; cases v with
        | inl i => simp only [negZ, map_neg, MvPolynomial.eval_X, Sum.elim_inl]; cases b <;> norm_num
        | inr j => simp only [negZ, map_neg, MvPolynomial.eval_X, Sum.elim_inr]; cases y j <;> norm_num
      rw [hfn]
    unfold Q
    rw [MvPolynomial.smul_eq_C_mul, map_mul, map_add, MvPolynomial.eval_C, hQ0_eval b y, hQ1_ev]
    have heq : hInt (F (!b)) (fun j => !y j) = hInt (F b) y := by unfold hInt; rw [heven b y]
    rw [heq]; ring
  suffices hR : ((∑ l : Fin 14, (W false l * layerH13 F false l.val + W true l * layerH13 F true l.val) : ℤ) : ℝ) = 0 by
    exact_mod_cast hR
  push_cast
  have hterm_zero : ∀ m ∈ Q.support,
      ∑ l : Fin 14,
        ((W false l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m))) +
         (W true l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)))) = 0 := by
    intro m hm
    have hm_wdeg := hQ_deg m hm
    have hm_ev := hQ_even_supp m hm
    let a : Fin 2 := ⟨m (Sum.inl 0) % 2, Nat.mod_lt _ (by decide)⟩
    let T : Finset (Fin 13) := Finset.univ.filter (fun j : Fin 13 => m (Sum.inr j) % 2 = 1)
    have hT_le : T.card ≤ ∑ j : Fin 13, m (Sum.inr j) := by
      calc T.card = ∑ _j ∈ T, 1 := by simp
        _ ≤ ∑ j ∈ T, m (Sum.inr j) := Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
        _ ≤ ∑ j : Fin 13, m (Sum.inr j) := Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    have ha_le : 3 * a.val ≤ ∑ i : Fin 1, 3 * m (Sum.inl i) := by
      rw [Fin.sum_univ_one]; have : a.val ≤ m (Sum.inl 0) := Nat.mod_le (m (Sum.inl 0)) 2; omega
    have h3a_T : 3 * a.val + T.card ≤ 6 := by
      rw [Fin.sum_univ_one] at hm_wdeg ha_le
      dsimp only at hm_wdeg
      omega
    have hT_lt7 : T.card < 7 := by omega
    have haT_even : (a.val + T.card) % 2 = 0 := by
      have hmod_l : (∑ j : Fin 13, m (Sum.inr j)) % 2 = T.card % 2 := by
        rw [Finset.sum_nat_mod]
        have hs : ∑ j : Fin 13, m (Sum.inr j) % 2 = T.card := by
          have h1 : ∀ j : Fin 13, m (Sum.inr j) % 2 = if m (Sum.inr j) % 2 = 1 then 1 else 0 := by
            intro j; have := Nat.mod_lt (m (Sum.inr j)) (by decide : 0 < 2); split_ifs <;> omega
          rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hs]
      rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hm_ev
      rcases hm_ev with ⟨t, ht⟩
      have ha_def : a.val = m (Sum.inl 0) % 2 := rfl
      omega
    have hev_m : ∀ (b : Bool) (y : Fin 13 → Bool),
        MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
          (MvPolynomial.monomial m (Q.coeff m)) =
        Q.coeff m * (if b then (-1 : ℝ) ^ a.val else 1) * (walshSign T y : ℝ) := by
      intro b y
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      have hfull : ∏ v ∈ m.support, (Sum.elim (fun _ : Fin 1 => if b then (-1 : ℝ) else 1)
            (fun j : Fin 13 => if y j then (-1 : ℝ) else 1) v) ^ m v =
          ∏ v : Fin 1 ⊕ Fin 13, (Sum.elim (fun _ : Fin 1 => if b then (-1 : ℝ) else 1)
            (fun j : Fin 13 => if y j then (-1 : ℝ) else 1) v) ^ m v := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro v _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
      rw [hfull, Fintype.prod_sum_type, Fin.prod_univ_one]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hpm : ∀ (s : Bool) (e : ℕ), (if s then (-1 : ℝ) else 1) ^ e = (if s then (-1 : ℝ) ^ (e % 2) else 1) := by
        intro s e; cases s
        · simp
        · simp only [↓reduceIte]; conv_lhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul]; norm_num
      have hhead : (if b then (-1 : ℝ) else 1) ^ m (Sum.inl 0) = (if b then (-1 : ℝ) ^ a.val else 1) :=
        hpm b (m (Sum.inl 0))
      have htail : ∏ j : Fin 13, (if y j then (-1 : ℝ) else 1) ^ m (Sum.inr j) = (walshSign T y : ℝ) := by
        unfold walshSign; push_cast
        rw [← Finset.prod_subset (Finset.subset_univ T)]
        · apply Finset.prod_congr rfl; intro j hj
          have h1 : m (Sum.inr j) % 2 = 1 := (Finset.mem_filter.mp hj).2
          rw [hpm (y j) (m (Sum.inr j)), h1, pow_one]
        · intro j _ hnot
          have h0 : m (Sum.inr j) % 2 = 0 := by
            have hne : m (Sum.inr j) % 2 ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            omega
          rw [hpm (y j) (m (Sum.inr j)), h0, pow_zero]; cases y j <;> rfl
      rw [hhead, htail]; ring
    have hfactor :
        ∑ l : Fin 14,
          ((W false l : ℝ) *
            (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m (Q.coeff m))) +
           (W true l : ℝ) *
            (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m (Q.coeff m)))) =
        Q.coeff m * ((∑ l : Fin 14,
          (W false l * krawSum13 T.card l.val +
           W true l * (-1 : ℤ) ^ a.val * krawSum13 T.card l.val) : ℤ) : ℝ) := by
      push_cast; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      have hf0 : ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) = Q.coeff m * (krawSum13 T.card l.val : ℝ) := by
        have h1 : ∀ y, MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) = Q.coeff m * (walshSign T y : ℝ) := by
          intro y; simpa using hev_m false y
        simp_rw [h1, ← Finset.mul_sum]; congr 1; exact_mod_cast sum_layer_walshSign_13 T l.val
      have hf1 : ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) = Q.coeff m * (-1 : ℝ) ^ a.val * (krawSum13 T.card l.val : ℝ) := by
        have h1 : ∀ y, MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)) = Q.coeff m * (-1 : ℝ) ^ a.val * (walshSign T y : ℝ) := by
          intro y; simpa using hev_m true y
        simp_rw [h1, ← Finset.mul_sum]; congr 1; exact_mod_cast sum_layer_walshSign_13 T l.val
      rw [hf0, hf1]; ring
    rw [hfactor]
    have h0 := horth a ⟨T.card, hT_lt7⟩ h3a_T haT_even
    rw [h0]; simp
  have hsum_eq :
      ∑ l : Fin 14, ((W false l : ℝ) * (layerH13 F false l.val : ℝ) + (W true l : ℝ) * (layerH13 F true l.val : ℝ)) =
      ∑ m ∈ Q.support, ∑ l : Fin 14,
        ((W false l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m))) +
         (W true l : ℝ) *
          (∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun _ => (-1 : ℝ)) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m)))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    have hL : ∀ b : Bool,
        (layerH13 F b l.val : ℝ) =
        ∑ m ∈ Q.support, ∑ y ∈ Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = l.val),
          MvPolynomial.eval (Sum.elim (fun _ => if b then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
            (MvPolynomial.monomial m (Q.coeff m)) := by
      intro b; unfold layerH13; push_cast; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [← hQ_eval b y]; conv_lhs => rw [MvPolynomial.as_sum (p := Q)]; rw [map_sum]
    have hL0 := hL false
    have hL1 := hL true
    simp only [Bool.false_eq_true, ↓reduceIte] at hL0
    simp only [↓reduceIte] at hL1
    rw [hL0, hL1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  exact Finset.sum_eq_zero hterm_zero

/-- Cleared pure-integer dual weights `W1` certifying `∃ k, F true (1 ⊕ e_k) = true`. -/
private def dualW1 (b : Bool) (l : Fin 14) : ℤ :=
  match b, l.val with
  | false, 0 => -7392
  | false, 1 => 1232
  | false, 2 => -105
  | false, 6 => -1
  | false, 10 => 7
  | false, 13 => -720
  | true, 0 => 5775
  | true, 1 => -720
  | true, 4 => 7
  | true, 8 => -1
  | true, 12 => -105
  | true, 13 => 1232
  | _, _ => 0

private lemma dualW1_orth : ∀ (a : Fin 2) (bl : Fin 7), 3 * a.val + bl.val ≤ 6 →
    ∑ l : Fin 14,
      (dualW1 false l * krawSum13 bl.val l.val +
       dualW1 true l * (-1 : ℤ) ^ a.val * krawSum13 bl.val l.val) = 0 := by
  decide

/-- Cleared pure-integer dual weights `W2` (evenized) certifying `∀ j, F true e_j = true`. -/
private def dualW2 (b : Bool) (l : Fin 14) : ℤ :=
  match b, l.val with
  | false, 0 => -5544
  | false, 1 => 1050
  | false, 2 => -105
  | false, 5 => -1
  | false, 10 => 21
  | true, 0 => 4725
  | true, 1 => -720
  | _, _ => 0

private lemma dualW2_orth : ∀ (a : Fin 2) (bl : Fin 7), 3 * a.val + bl.val ≤ 6 → (a.val + bl.val) % 2 = 0 →
    ∑ l : Fin 14,
      (dualW2 false l * krawSum13 bl.val l.val +
       dualW2 true l * (-1 : ℤ) ^ a.val * krawSum13 bl.val l.val) = 0 := by
  decide

private lemma layerH13_zero (F : Bool → (Fin 13 → Bool) → Bool) (b : Bool) :
    layerH13 F b 0 = hInt (F b) (fun _ => false) := by
  unfold layerH13
  have hset : Finset.univ.filter (fun y : Fin 13 → Bool => (supportOf y).card = 0) = {fun _ => false} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro h; funext j
      by_contra hne
      have ht : y j = true := by cases hy : y j <;> simp_all
      have : j ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩
      rw [h] at this; exact Finset.notMem_empty j this
    · intro h; subst h; ext j; simp [supportOf]
  rw [hset, Finset.sum_singleton]

private lemma layerH13_one (F : Bool → (Fin 13 → Bool) → Bool) (b : Bool) :
    layerH13 F b 1 = ∑ j : Fin 13, hInt (F b) (fun m => decide (m = j)) := by
  unfold layerH13
  symm
  refine Finset.sum_bij (fun j _ => fun m : Fin 13 => decide (m = j)) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsupp : supportOf (fun m : Fin 13 => decide (m = j)) = {j} := by
      ext m; simp [supportOf]
    rw [hsupp, Finset.card_singleton]
  · intro j₁ _ j₂ _ hEq
    have h := congrFun hEq j₁
    simp only [decide_true] at h
    exact of_decide_eq_true h.symm
  · intro y hy
    have hcard : (supportOf y).card = 1 := (Finset.mem_filter.mp hy).2
    rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    funext m
    have hm : y m = true ↔ m = j := by
      have : m ∈ supportOf y ↔ m = j := by rw [hj, Finset.mem_singleton]
      simpa [supportOf] using this
    by_cases hmj : m = j
    · rw [hm.mpr hmj]; simp [hmj]
    · cases hym : y m
      · simp [hmj]
      · exact absurd (hm.mp hym) hmj
  · intro _ _; rfl

private lemma layerH13_twelve (F : Bool → (Fin 13 → Bool) → Bool) (b : Bool) :
    layerH13 F b 12 = ∑ j : Fin 13, hInt (F b) (fun m => decide (m ≠ j)) := by
  unfold layerH13
  symm
  refine Finset.sum_bij (fun j _ => fun m : Fin 13 => decide (m ≠ j)) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsupp : supportOf (fun m : Fin 13 => decide (m ≠ j)) = Finset.univ.erase j := by
      ext m; simp [supportOf]
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  · intro j₁ _ j₂ _ hEq
    have h := congrFun hEq j₁
    simp only [ne_eq, not_true_eq_false, decide_false] at h
    exact Classical.byContradiction (fun hne => by
      have ht : decide (j₁ ≠ j₂) = true := decide_eq_true hne
      rw [ht] at h; cases h)
  · intro y hy
    have hcard : (supportOf y).card = 12 := (Finset.mem_filter.mp hy).2
    have hcompl : (supportOf y)ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    rcases Finset.card_eq_one.mp hcompl with ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    funext m
    have hm : y m = false ↔ m = j := by
      have : m ∈ (supportOf y)ᶜ ↔ m = j := by rw [hj, Finset.mem_singleton]
      simpa [supportOf] using this
    by_cases hmj : m = j
    · rw [hm.mpr hmj]; simp [hmj]
    · cases hym : y m
      · exact absurd (hm.mp hym) hmj
      · simp [hmj]
  · intro _ _; rfl

private lemma sum_fin14_dualW1 (g : Bool → ℕ → ℤ) :
    ∑ l : Fin 14, (dualW1 false l * g false l.val + dualW1 true l * g true l.val) =
    -7392 * g false 0 + 1232 * g false 1 - 105 * g false 2 - g false 6 + 7 * g false 10 - 720 * g false 13 +
    5775 * g true 0 - 720 * g true 1 + 7 * g true 4 - g true 8 - 105 * g true 12 + 1232 * g true 13 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
  change (-7392 * g false 0 + 5775 * g true 0) +
    ((1232 * g false 1 + -720 * g true 1) +
    ((-105 * g false 2 + 0 * g true 2) +
    ((0 * g false 3 + 0 * g true 3) +
    ((0 * g false 4 + 7 * g true 4) +
    ((0 * g false 5 + 0 * g true 5) +
    ((-1 * g false 6 + 0 * g true 6) +
    ((0 * g false 7 + 0 * g true 7) +
    ((0 * g false 8 + -1 * g true 8) +
    ((0 * g false 9 + 0 * g true 9) +
    ((7 * g false 10 + 0 * g true 10) +
    ((0 * g false 11 + 0 * g true 11) +
    ((0 * g false 12 + -105 * g true 12) +
    (-720 * g false 13 + 1232 * g true 13))))))))))))) = _
  ring

private lemma sum_fin14_dualW2 (g : Bool → ℕ → ℤ) :
    ∑ l : Fin 14, (dualW2 false l * g false l.val + dualW2 true l * g true l.val) =
    -5544 * g false 0 + 1050 * g false 1 - 105 * g false 2 - g false 5 + 21 * g false 10 +
    4725 * g true 0 - 720 * g true 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
  change (-5544 * g false 0 + 4725 * g true 0) +
    ((1050 * g false 1 + -720 * g true 1) +
    ((-105 * g false 2 + 0 * g true 2) +
    ((0 * g false 3 + 0 * g true 3) +
    ((0 * g false 4 + 0 * g true 4) +
    ((-1 * g false 5 + 0 * g true 5) +
    ((0 * g false 6 + 0 * g true 6) +
    ((0 * g false 7 + 0 * g true 7) +
    ((0 * g false 8 + 0 * g true 8) +
    ((0 * g false 9 + 0 * g true 9) +
    ((21 * g false 10 + 0 * g true 10) +
    ((0 * g false 11 + 0 * g true 11) +
    ((0 * g false 12 + 0 * g true 12) +
    (0 * g false 13 + 0 * g true 13))))))))))))) = _
  ring

/-- From Dual #1 (`W1`): any normalized, origin-sensitive `(3, 1^{13})` degree-`≤ 6` Boolean function
satisfies `∃ k : Fin 13, F true (1 ⊕ e_k) = true` (in fact at least 5 such coordinates exist). -/
private lemma d6_exists_evenization_coord
    (F : Bool → (Fin 13 → Bool) → Bool)
    (P : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ)
    (hwdeg : HasWdeg (fun _ : Fin 1 => 3) 6 P)
    (hrep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P =
        boolToReal (F b y))
    (hF00 : F false (fun _ => false) = false)
    (hF10 : F true (fun _ => false) = true)
    (hF01 : ∀ j : Fin 13, F false (fun m => decide (m = j)) = true) :
    ∃ k : Fin 13, F true (fun m => decide (m ≠ k)) = true := by
  have horth := walsh_orthogonality_w6_13 F P hwdeg hrep dualW1 dualW1_orth
  rw [sum_fin14_dualW1 (layerH13 F)] at horth
  have h00 : layerH13 F false 0 = 1 := by rw [layerH13_zero]; unfold hInt; rw [hF00]; rfl
  have h10 : layerH13 F true 0 = -1 := by rw [layerH13_zero]; unfold hInt; rw [hF10]; rfl
  have h01 : layerH13 F false 1 = -13 := by
    rw [layerH13_one]
    have : ∑ j : Fin 13, hInt (F false) (fun m => decide (m = j)) = ∑ _j : Fin 13, (-1 : ℤ) :=
      Finset.sum_congr rfl (fun j _ => by unfold hInt; rw [hF01 j]; rfl)
    rw [this]; decide
  have hb02 := abs_layerH13_le F false 2
  have hb06 := abs_layerH13_le F false 6
  have hb010 := abs_layerH13_le F false 10
  have hb013 := abs_layerH13_le F false 13
  have hb11 := abs_layerH13_le F true 1
  have hb14 := abs_layerH13_le F true 4
  have hb18 := abs_layerH13_le F true 8
  have hb113 := abs_layerH13_le F true 13
  have hc2 : (Nat.choose 13 2 : ℤ) = 78 := by decide
  have hc6 : (Nat.choose 13 6 : ℤ) = 1716 := by decide
  have hc10 : (Nat.choose 13 10 : ℤ) = 286 := by decide
  have hc13 : (Nat.choose 13 13 : ℤ) = 1 := by decide
  have hc1 : (Nat.choose 13 1 : ℤ) = 13 := by decide
  have hc4 : (Nat.choose 13 4 : ℤ) = 715 := by decide
  have hc8 : (Nat.choose 13 8 : ℤ) = 1287 := by decide
  rw [hc2] at hb02; rw [hc6] at hb06; rw [hc10] at hb010; rw [hc13] at hb013 hb113
  rw [hc1] at hb11; rw [hc4] at hb14; rw [hc8] at hb18
  rw [h00, h10, h01] at horth
  -- `horth` gives `105 * layerH13 F true 12 ≤ 329`, so `layerH13 F true 12 ≤ 3 < 13`!
  have hL12_lt : layerH13 F true 12 < 13 := by linarith
  by_contra hnone
  push Not at hnone
  have hall_false : ∀ k : Fin 13, F true (fun m => decide (m ≠ k)) = false := by
    intro k; cases h : F true (fun m => decide (m ≠ k))
    · rfl
    · exact absurd h (hnone k)
  have hL12_eq : layerH13 F true 12 = 13 := by
    rw [layerH13_twelve]
    have : ∑ j : Fin 13, hInt (F true) (fun m => decide (m ≠ j)) = ∑ _j : Fin 13, (1 : ℤ) :=
      Finset.sum_congr rfl (fun j _ => by unfold hInt; rw [hall_false j]; rfl)
    rw [this]; decide
  omega

/-- From Dual #2 (`W2`) on an evenized `(3, 1^{13})` function: `∀ j : Fin 13, F true e_j = true`. -/
private lemma d6_even_forces_F1_units
    (F : Bool → (Fin 13 → Bool) → Bool)
    (P : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ)
    (hwdeg : HasWdeg (fun _ : Fin 1 => 3) 6 P)
    (hrep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P =
        boolToReal (F b y))
    (hF00 : F false (fun _ => false) = false)
    (hF10 : F true (fun _ => false) = true)
    (hF01 : ∀ j : Fin 13, F false (fun m => decide (m = j)) = true)
    (heven : ∀ (b : Bool) (y : Fin 13 → Bool), F (!b) (fun j => !y j) = F b y) :
    ∀ j : Fin 13, F true (fun m => decide (m = j)) = true := by
  have horth := walsh_orthogonality_w6_13_even F P hwdeg hrep heven dualW2 dualW2_orth
  rw [sum_fin14_dualW2 (layerH13 F)] at horth
  have h00 : layerH13 F false 0 = 1 := by rw [layerH13_zero]; unfold hInt; rw [hF00]; rfl
  have h10 : layerH13 F true 0 = -1 := by rw [layerH13_zero]; unfold hInt; rw [hF10]; rfl
  have h01 : layerH13 F false 1 = -13 := by
    rw [layerH13_one]
    have : ∑ j : Fin 13, hInt (F false) (fun m => decide (m = j)) = ∑ _j : Fin 13, (-1 : ℤ) :=
      Finset.sum_congr rfl (fun j _ => by unfold hInt; rw [hF01 j]; rfl)
    rw [this]; decide
  have hb02 := abs_layerH13_le F false 2
  have hb05 := abs_layerH13_le F false 5
  have hb010 := abs_layerH13_le F false 10
  have hc2 : (Nat.choose 13 2 : ℤ) = 78 := by decide
  have hc5 : (Nat.choose 13 5 : ℤ) = 1287 := by decide
  have hc10 : (Nat.choose 13 10 : ℤ) = 286 := by decide
  rw [hc2] at hb02; rw [hc5] at hb05; rw [hc10] at hb010
  rw [h00, h10, h01] at horth
  -- `horth` gives `720 * layerH13 F true 1 ≤ -8436`, so `layerH13 F true 1 ≤ -12`!
  -- Since `layerH13 F true 1 = ∑_{j=0}^{12} (±1)` is `≥ -13` and if any term is `+1`, sum `≥ -11`, impossible!
  have hL11_le : layerH13 F true 1 ≤ -12 := by
    have : 720 * layerH13 F true 1 ≤ -8436 := by linarith
    omega
  intro j0
  by_contra hne
  have hfalse : F true (fun m => decide (m = j0)) = false := by
    cases h : F true (fun m => decide (m = j0)) <;> simp_all
  have hge_neg11 : (-11 : ℤ) ≤ layerH13 F true 1 := by
    rw [layerH13_one]
    have hsplit : ∑ j : Fin 13, hInt (F true) (fun m => decide (m = j)) =
        hInt (F true) (fun m => decide (m = j0)) +
          ∑ j ∈ Finset.univ.erase j0, hInt (F true) (fun m => decide (m = j)) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)).symm
    have hrest : (-12 : ℤ) ≤ ∑ j ∈ Finset.univ.erase j0, hInt (F true) (fun m => decide (m = j)) := by
      have hge1 : ∀ j ∈ Finset.univ.erase j0, (-1 : ℤ) ≤ hInt (F true) (fun m => decide (m = j)) :=
        fun j _ => by cases hf : F true (fun m => decide (m = j)) <;> simp [hf, hInt, boolToInt]
      have hle := Finset.sum_le_sum hge1
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin] at hle
      norm_num at hle; linarith
    have h0val : hInt (F true) (fun m => decide (m = j0)) = 1 := by unfold hInt; rw [hfalse]; rfl
    rw [hsplit, h0val]; omega
  omega

/-! ### Part 3: Cubic Difference `Δ = F₁ - F₀` + Complement-Graph Triangle Contradiction (`64 ≤ E_Δ < 64`) -/

/-- Exact integer slice difference `Δ(y) = F₁(y) - F₀(y) ∈ {-1, 0, 1}` on `Fin 13 → Bool`. -/
private def delta13 (F : Bool → (Fin 13 → Bool) → Bool) (y : Fin 13 → Bool) : ℤ :=
  boolToInt (F true y) - boolToInt (F false y)

/-- Scaled integer Walsh coefficient `u_T = 8 Δ̂(T)` on `Fin 13`. -/
private def uCoeff13 (F : Bool → (Fin 13 → Bool) → Bool) (T : Finset (Fin 13)) : ℤ :=
  (∑ y : Fin 13 → Bool, delta13 F y * walshSign T y) / 1024

/-- Cubic polynomial representation of `Δ(y) = F₁(y) - F₀(y)` has `totalDegree ≤ 3`, so its
integer Möbius coefficients `c_U(Δ) = c_U(F₁) - c_U(F₀)` vanish for `|U| > 3`, giving exact
`1024 ∣ ∑_y Δ(y) χ_T(y)` and exact Fourier inversion `8 Δ(y) = ∑_{|T|∈{1,3}} u_T χ_T(y)`. -/
private lemma delta13_mobius_zero_gt3
    (F : Bool → (Fin 13 → Bool) → Bool)
    (P : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ)
    (hwdeg : HasWdeg (fun _ : Fin 1 => 3) 6 P)
    (hrep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P =
        boolToReal (F b y))
    (U : Finset (Fin 13)) (hU : 3 < U.card) :
    mobiusCoeff (F true) U - mobiusCoeff (F false) U = 0 := by
  -- Construct `D_poly : MvPolynomial (Fin 13) ℝ := P(1, y) - P(0, y)` of totalDegree ≤ 3!
  let sub1 : (Fin 1 ⊕ Fin 13) → MvPolynomial (Fin 13) ℝ := Sum.elim (fun _ => 1) MvPolynomial.X
  let sub0 : (Fin 1 ⊕ Fin 13) → MvPolynomial (Fin 13) ℝ := Sum.elim (fun _ => 0) MvPolynomial.X
  let Dp : MvPolynomial (Fin 13) ℝ := MvPolynomial.bind₁ sub1 P - MvPolynomial.bind₁ sub0 P
  have hDp_eval : ∀ y : Fin 13 → Bool,
      MvPolynomial.eval (fun j => boolToReal (y j)) Dp = (delta13 F y : ℝ) := by
    intro y; unfold Dp
    rw [map_sub, eval_bind1_ev, eval_bind1_ev]
    have hf1 : (fun s => MvPolynomial.eval (fun j => boolToReal (y j)) (sub1 s)) =
        Sum.elim (fun _ => boolToReal true) (fun j => boolToReal (y j)) := by
      funext v; cases v <;> simp [sub1, boolToReal]
    have hf0 : (fun s => MvPolynomial.eval (fun j => boolToReal (y j)) (sub0 s)) =
        Sum.elim (fun _ => boolToReal false) (fun j => boolToReal (y j)) := by
      funext v; cases v <;> simp [sub0, boolToReal]
    rw [hf1, hf0, hrep true y, hrep false y]
    unfold delta13; cases F true y <;> cases F false y <;> norm_num [boolToReal, boolToInt]
  have hDp_deg : Dp.totalDegree ≤ 3 := by
    -- Express `Dp` monomial-by-monomial from `P`: any `m` with `m(inl 0) = 0` cancels between `sub1` and `sub0`;
    -- any `m` with `m(inl 0) ≥ 1` has `∑_j m(inr j) ≤ 6 - 3 * m(inl 0) ≤ 3`!
    have hDp_eq : Dp = ∑ m ∈ P.support,
        (if m (Sum.inl 0) = 0 then 0 else
          MvPolynomial.C (P.coeff m) * ∏ j ∈ (Finset.univ.filter (fun j : Fin 13 => m (Sum.inr j) ≠ 0)),
            MvPolynomial.X j ^ m (Sum.inr j)) := by
      unfold Dp
      conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_C_right,
        Finsupp.prod, map_prod, map_prod]
      have hprod_sub : ∀ (sub : (Fin 1 ⊕ Fin 13) → MvPolynomial (Fin 13) ℝ),
          ∏ v ∈ m.support, MvPolynomial.bind₁ sub (MvPolynomial.X v ^ m v) =
          (sub (Sum.inl 0)) ^ m (Sum.inl 0) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin 13 => m (Sum.inr j) ≠ 0),
              (sub (Sum.inr j)) ^ m (Sum.inr j) := by
        intro sub
        have hstep : ∀ v ∈ m.support, MvPolynomial.bind₁ sub (MvPolynomial.X v ^ m v) = sub v ^ m v := by
          intro v _; rw [map_pow, MvPolynomial.bind₁_X_right]
        rw [Finset.prod_congr rfl hstep]
        have hfull : ∏ v ∈ m.support, sub v ^ m v = ∏ v : Fin 1 ⊕ Fin 13, sub v ^ m v := by
          apply Finset.prod_subset (Finset.subset_univ _)
          intro v _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
        rw [hfull, Fintype.prod_sum_type, Fin.prod_univ_one]
        congr 1
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro j _ hnot
        have h0 : m (Sum.inr j) = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        rw [h0, pow_zero]
      rw [hprod_sub sub1, hprod_sub sub0]
      simp only [sub1, sub0, Sum.elim_inl, Sum.elim_inr, one_pow, one_mul]
      by_cases h0 : m (Sum.inl 0) = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, zero_pow h0, zero_mul, mul_zero, sub_zero]
    rw [hDp_eq]
    apply le_trans (MvPolynomial.totalDegree_finsetSum _ _)
    apply Finset.sup_le; intro m hm
    by_cases h0 : m (Sum.inl 0) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hmw := hwdeg m hm
      have hlight_le : ∑ j : Fin 13, m (Sum.inr j) ≤ 3 := by
        simp only [Fin.sum_univ_one] at hmw
        omega
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (MvPolynomial.totalDegree_finset_prod _ _) ?_
      have hstep : ∑ j ∈ Finset.univ.filter (fun j : Fin 13 => m (Sum.inr j) ≠ 0),
            (MvPolynomial.X j ^ m (Sum.inr j) : MvPolynomial (Fin 13) ℝ).totalDegree ≤
          ∑ j : Fin 13, m (Sum.inr j) := by
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin 13 => m (Sum.inr j) ≠ 0),
                (MvPolynomial.X j ^ m (Sum.inr j) : MvPolynomial (Fin 13) ℝ).totalDegree
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 13 => m (Sum.inr j) ≠ 0), m (Sum.inr j) := by
              apply Finset.sum_le_sum; intro j _
              exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
          _ ≤ ∑ j : Fin 13, m (Sum.inr j) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  -- Now the Möbius coefficient of `Δ` at `U` (`|U| > 3`) equals `∑_{S ⊆ U} (-1)^{|U|-|S|} Dp(1_S)`,
  -- which vanishes monomial-by-monomial because every monomial of `Dp` has support size `≤ 3 < |U|`!
  suffices hR : ((mobiusCoeff (F true) U - mobiusCoeff (F false) U : ℤ) : ℝ) = 0 by exact_mod_cast hR
  have hm_eq : ((mobiusCoeff (F true) U - mobiusCoeff (F false) U : ℤ) : ℝ) =
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * MvPolynomial.eval (fun j => boolToReal (indicator S j)) Dp := by
    unfold mobiusCoeff
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro S _
    rw [hDp_eval (indicator S)]
    unfold delta13; push_cast; ring
  rw [hm_eq]
  have hsum_m :
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * MvPolynomial.eval (fun j => boolToReal (indicator S j)) Dp =
      ∑ m ∈ Dp.support,
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun j => boolToReal (indicator S j)) (MvPolynomial.monomial m (Dp.coeff m)) := by
    have hpt : ∀ S ∈ U.powerset,
        (-1 : ℝ) ^ (U.card - S.card) * MvPolynomial.eval (fun j => boolToReal (indicator S j)) Dp =
        ∑ m ∈ Dp.support, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun j => boolToReal (indicator S j)) (MvPolynomial.monomial m (Dp.coeff m)) := by
      intro S _
      conv_lhs => rw [MvPolynomial.as_sum (p := Dp)]
      rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  rw [hsum_m]
  apply Finset.sum_eq_zero; intro m hm
  have hm_card : m.support.card ≤ 3 := by
    have h1 : m.support.card ≤ m.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc m.support.card = ∑ _j ∈ m.support, 1 := by simp
        _ ≤ ∑ j ∈ m.support, m j := Finset.sum_le_sum (fun j hj => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    have h2 : m.sum (fun _ e => e) ≤ Dp.totalDegree := Finset.le_sup (f := fun s : Fin 13 →₀ ℕ => s.sum fun _ e => e) hm
    omega
  -- Since `m.support.card ≤ 3 < U.card`, pick `e ∈ U \ m.support`: the monomial is independent of `e`!
  obtain ⟨e, heU, henot⟩ : ∃ e ∈ U, e ∉ m.support := by
    by_contra hall; push Not at hall
    have : U.card ≤ m.support.card := Finset.card_le_card hall
    omega
  have hindep : ∀ S ∈ U.powerset,
      MvPolynomial.eval (fun j => boolToReal (indicator S j)) (MvPolynomial.monomial m (Dp.coeff m)) =
      MvPolynomial.eval (fun j => boolToReal (indicator (S.erase e) j)) (MvPolynomial.monomial m (Dp.coeff m)) := by
    intro S _
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
    congr 1; apply Finset.prod_congr rfl; intro j hj
    have hne : j ≠ e := fun h => henot (h ▸ hj)
    simp [indicator, Finset.mem_erase, hne]
  -- Pair `S` with `S.erase e` via alternating-sum cancellation!
  have hpart : U.powerset = (U.powerset.filter (fun S => e ∈ S)) ∪ (U.powerset.filter (fun S => e ∉ S)) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (U.powerset.filter (fun S => e ∈ S)) (U.powerset.filter (fun S => e ∉ S)) := by
    rw [Finset.disjoint_left]; intro S h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hpart, Finset.sum_union hdisj]
  have hmatch :
      ∑ S ∈ U.powerset.filter (fun S => e ∈ S),
        (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun j => boolToReal (indicator S j)) (MvPolynomial.monomial m (Dp.coeff m)) =
      - ∑ S ∈ U.powerset.filter (fun S => e ∉ S),
        (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun j => boolToReal (indicator S j)) (MvPolynomial.monomial m (Dp.coeff m)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun S _ => S.erase e) ?_ ?_ ?_ ?_
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.Subset.trans (Finset.erase_subset e S) hS.1, Finset.notMem_erase e S⟩
    · intro S₁ hS₁ S₂ hS₂ hEq; simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨insert e S, ?_, Finset.erase_insert hS.2⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset heU hS.1, Finset.mem_insert_self e S⟩
    · intro S hS
      rw [hindep S (Finset.mem_filter.mp hS).1]
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hle := Finset.card_le_card hS.1
      have hpos := Finset.card_pos.mpr ⟨e, hS.2⟩
      have hce := Finset.card_erase_of_mem hS.2
      have hexp : U.card - (S.erase e).card = (U.card - S.card) + 1 := by omega
      rw [hexp, pow_succ]; ring
  linarith

/-- Isolated combinatorial graph lemma (zero dependency on Walsh sums):
Any simple graph on `Fin 13` with `m ≥ 45` edges contains at least `13` triangles
(via double counting common neighbors + Cauchy–Schwarz: `39 τ ≥ 4 m² - 169 m ≥ 495`). -/
private lemma triangle_count_ge_13_of_edges_ge_45
    (E_bar : Finset (Finset (Fin 13)))
    (hE_card2 : ∀ e ∈ E_bar, e.card = 2)
    (hE_ge45 : 45 ≤ E_bar.card) :
    13 ≤ ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 13))).filter
      (fun T => ∀ e ∈ Finset.powersetCard 2 T, e ∈ E_bar)).card := by
  classical
  let S3 : Finset (Finset (Fin 13)) := Finset.powersetCard 3 (Finset.univ : Finset (Fin 13))
  let T_bar : Finset (Finset (Fin 13)) := S3.filter (fun T => ∀ e ∈ Finset.powersetCard 2 T, e ∈ E_bar)
  let adjBar : Fin 13 → Fin 13 → Prop := fun u v => u ≠ v ∧ ({u, v} : Finset (Fin 13)) ∈ E_bar
  let degBar : Fin 13 → ℕ := fun u => (Finset.univ.filter (fun v : Fin 13 => adjBar u v)).card
  have hsum_deg : ∑ u : Fin 13, degBar u = 2 * E_bar.card := by
    have h1 : ∑ u : Fin 13, degBar u = ∑ u : Fin 13, ∑ e ∈ E_bar, (if u ∈ e then 1 else 0) := by
      apply Finset.sum_congr rfl; intro u _
      unfold degBar
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_bij (fun v _ => ({u, v} : Finset (Fin 13))) ?_ ?_ ?_ ?_
      · intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨_, he⟩
        exact Finset.mem_filter.mpr ⟨he, Finset.mem_insert_self u {v}⟩
      · intro v₁ hv₁ v₂ _ hEq
        have h1 := (Finset.mem_filter.mp hv₁).2.1
        have hv1m : v₁ ∈ ({u, v₂} : Finset (Fin 13)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1m
        rcases hv1m with rfl | rfl
        · exact absurd rfl h1
        · rfl
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heBar, hue⟩
        rcases Finset.card_eq_two.mp (hE_card2 e heBar) with ⟨a, b, hab, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hue
        rcases hue with h_ua | h_ub
        · subst h_ua; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab, heBar⟩, rfl⟩
        · subst h_ub
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.symm, ?_⟩, Finset.pair_comm u a⟩
          rwa [Finset.pair_comm]
      · intro _ _; rfl
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ E_bar, ∑ u : Fin 13, (if u ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.sum_filter]
      have hf : (Finset.univ : Finset (Fin 13)).filter (fun u => u ∈ e) = e := by ext u; simp
      rw [hf, Finset.sum_const, smul_eq_mul, mul_one, hE_card2 e he]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have htri_dc : ∑ u : Fin 13, (degBar u : ℤ) ^ 2 - 13 * (E_bar.card : ℤ) ≤ 3 * (T_bar.card : ℤ) := by
    let triCount : Finset (Fin 13) → ℤ := fun e =>
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ e),
        (if insert v e ∈ T_bar then (1 : ℤ) else 0)
    have hsum_tri : ∑ e ∈ E_bar, triCount e = 3 * (T_bar.card : ℤ) := by
      unfold triCount
      have h1 : ∑ e ∈ E_bar, ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ e),
            (if insert v e ∈ T_bar then (1 : ℤ) else 0) =
          ∑ T ∈ T_bar, ∑ e ∈ E_bar, (if e ⊆ T then (1 : ℤ) else 0) := by
        have hL : ∀ e ∈ E_bar,
            ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ e), (if insert v e ∈ T_bar then (1 : ℤ) else 0) =
            ∑ T ∈ T_bar, (if e ⊆ T then (1 : ℤ) else 0) := by
          intro e he
          rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
          have hcb : ((Finset.univ.filter (fun v : Fin 13 => v ∉ e)).filter (fun v => insert v e ∈ T_bar)).card =
              (T_bar.filter (fun T => e ⊆ T)).card := by
            have he2 : e.card = 2 := hE_card2 e he
            refine Finset.card_bij (fun v _ => insert v e) ?_ ?_ ?_
            · intro v hv
              rcases Finset.mem_filter.mp hv with ⟨_, hins⟩
              exact Finset.mem_filter.mpr ⟨hins, Finset.subset_insert v e⟩
            · intro v₁ hv₁ v₂ _ hEq
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
              have hm : v₁ ∈ insert v₂ e := by rw [← hEq]; exact Finset.mem_insert_self v₁ e
              rcases Finset.mem_insert.mp hm with rfl | hm2
              · rfl
              · exact absurd hm2 h1
            · intro T hT
              rcases Finset.mem_filter.mp hT with ⟨hTbar, heT⟩
              have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTbar).1).2
              have hsd : (T \ e).card = 1 := by
                have := Finset.card_sdiff_add_card_eq_card heT; omega
              rcases Finset.card_eq_one.mp hsd with ⟨v, hv⟩
              have hvmem : v ∈ T \ e := by rw [hv]; exact Finset.mem_singleton_self v
              have hvT : v ∈ T := (Finset.mem_sdiff.mp hvmem).1
              have hvne : v ∉ e := (Finset.mem_sdiff.mp hvmem).2
              have hins : insert v e = T := by
                ext x; simp only [Finset.mem_insert]
                constructor
                · rintro (rfl | hxe); exact hvT; exact heT hxe
                · intro hxT
                  by_cases hxe : x ∈ e
                  · exact Or.inr hxe
                  · have : x ∈ T \ e := Finset.mem_sdiff.mpr ⟨hxT, hxe⟩
                    rw [hv, Finset.mem_singleton] at this; exact Or.inl this
              refine ⟨v, ?_, hins⟩
              rw [Finset.mem_filter, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ v, hvne⟩, by rw [hins]; exact hTbar⟩
          exact_mod_cast hcb
        rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      rw [h1]
      have h3 : ∀ T ∈ T_bar, ∑ e ∈ E_bar, (if e ⊆ T then (1 : ℤ) else 0) = 3 := by
        intro T hT
        rw [← Finset.sum_filter]
        have hflt : E_bar.filter (fun e => e ⊆ T) = Finset.powersetCard 2 T := by
          ext e; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨heBar, heT⟩; exact ⟨heT, hE_card2 e heBar⟩
          · rintro ⟨heT, he2⟩
            exact ⟨(Finset.mem_filter.mp hT).2 e (Finset.mem_powersetCard.mpr ⟨heT, he2⟩), heT⟩
        rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]; norm_num
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have htri_e : ∀ e ∈ E_bar, (∑ u ∈ e, (degBar u : ℤ)) - 13 ≤ triCount e := by
      intro e he
      rcases Finset.card_eq_two.mp (hE_card2 e he) with ⟨u, w, huw, rfl⟩
      rw [Finset.sum_pair huw]
      have hpt : ∀ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ ({u, w} : Finset (Fin 13))),
          (if adjBar u v then (1 : ℤ) else 0) + (if adjBar w v then (1 : ℤ) else 0) - 1 ≤
          (if insert v ({u, w} : Finset (Fin 13)) ∈ T_bar then (1 : ℤ) else 0) := by
        intro v hv
        have hvne : v ∉ ({u, w} : Finset (Fin 13)) := (Finset.mem_filter.mp hv).2
        by_cases h1 : adjBar u v <;> by_cases h2 : adjBar w v
        · have hins : insert v ({u, w} : Finset (Fin 13)) ∈ T_bar := by
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem hvne, Finset.card_pair huw]
            · intro e' he'
              rcases Finset.mem_powersetCard.mp he' with ⟨he'sub, he'2⟩
              rcases Finset.card_eq_two.mp he'2 with ⟨a, b, hab, rfl⟩
              have ha := he'sub (Finset.mem_insert_self a {b})
              have hb := he'sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
              · exact absurd rfl hab
              · rw [Finset.pair_comm]; exact h1.2
              · rw [Finset.pair_comm]; exact h2.2
              · exact h1.2
              · exact absurd rfl hab
              · exact he
              · exact h2.2
              · rw [Finset.pair_comm]; exact he
              · exact absurd rfl hab
          simp [h1, h2, hins]
        · simp [h1, h2]; split_ifs <;> omega
        · simp [h1, h2]; split_ifs <;> omega
        · simp [h1, h2]; split_ifs <;> omega
      have hsum_le := Finset.sum_le_sum hpt
      have hsum_u : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ ({u, w} : Finset (Fin 13))),
          (if adjBar u v then (1 : ℤ) else 0) = (degBar u : ℤ) - 1 := by
        have hadj_uw : adjBar u w := ⟨huw, he⟩
        have hnot_uu : ¬ adjBar u u := fun h => h.1 rfl
        have hall : ∑ v : Fin 13, (if adjBar u v then (1 : ℤ) else 0) = (degBar u : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 13)))
          (p := fun v => v ∉ ({u, w} : Finset (Fin 13))) (f := fun v => if adjBar u v then (1 : ℤ) else 0)
        have hpair : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => ¬ v ∉ ({u, w} : Finset (Fin 13))),
            (if adjBar u v then (1 : ℤ) else 0) = 1 := by
          have hf : Finset.univ.filter (fun v : Fin 13 => ¬ v ∉ ({u, w} : Finset (Fin 13))) = {u, w} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rw [hf, Finset.sum_pair huw, if_neg hnot_uu, if_pos hadj_uw]; omega
        linarith
      have hsum_w : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ ({u, w} : Finset (Fin 13))),
          (if adjBar w v then (1 : ℤ) else 0) = (degBar w : ℤ) - 1 := by
        have hadj_wu : adjBar w u := ⟨huw.symm, by rw [Finset.pair_comm]; exact he⟩
        have hnot_ww : ¬ adjBar w w := fun h => h.1 rfl
        have hall : ∑ v : Fin 13, (if adjBar w v then (1 : ℤ) else 0) = (degBar w : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 13)))
          (p := fun v => v ∉ ({u, w} : Finset (Fin 13))) (f := fun v => if adjBar w v then (1 : ℤ) else 0)
        have hpair : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => ¬ v ∉ ({u, w} : Finset (Fin 13))),
            (if adjBar w v then (1 : ℤ) else 0) = 1 := by
          have hf : Finset.univ.filter (fun v : Fin 13 => ¬ v ∉ ({u, w} : Finset (Fin 13))) = {u, w} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rw [hf, Finset.sum_pair huw, if_pos hadj_wu, if_neg hnot_ww]; omega
        linarith
      have hcard_rest : (Finset.univ.filter (fun v : Fin 13 => v ∉ ({u, w} : Finset (Fin 13)))).card = 11 := by
        have hf : Finset.univ.filter (fun v : Fin 13 => v ∉ ({u, w} : Finset (Fin 13))) = ({u, w} : Finset (Fin 13))ᶜ := by
          ext v; simp
        rw [hf, Finset.card_compl, Fintype.card_fin, Finset.card_pair huw]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_u, hsum_w, Finset.sum_const,
        hcard_rest, nsmul_eq_mul, mul_one] at hsum_le
      have h11 : ((11 : ℕ) : ℤ) = 11 := rfl
      rw [h11] at hsum_le
      unfold triCount; linarith
    have hsum_deg_sq : ∑ e ∈ E_bar, ∑ u ∈ e, (degBar u : ℤ) = ∑ u : Fin 13, (degBar u : ℤ) ^ 2 := by
      have h1 : ∑ e ∈ E_bar, ∑ u ∈ e, (degBar u : ℤ) =
          ∑ e ∈ E_bar, ∑ u : Fin 13, (if u ∈ e then (degBar u : ℤ) else 0) := by
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.sum_filter]; congr 1; ext u; simp
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      have hinc : (E_bar.filter (fun e => u ∈ e)).card = degBar u := by
        unfold degBar; symm
        refine Finset.card_bij (fun v _ => ({u, v} : Finset (Fin 13))) ?_ ?_ ?_
        · intro v hv; rcases (Finset.mem_filter.mp hv).2 with ⟨_, he⟩
          exact Finset.mem_filter.mpr ⟨he, Finset.mem_insert_self u {v}⟩
        · intro v₁ hv₁ v₂ _ hEq
          have h1 := (Finset.mem_filter.mp hv₁).2.1
          have hm : v₁ ∈ ({u, v₂} : Finset (Fin 13)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hm with rfl | hm2
          · exact absurd rfl h1
          · exact Finset.mem_singleton.mp hm2
        · intro e he; rcases Finset.mem_filter.mp he with ⟨heBar, hue⟩
          rcases Finset.card_eq_two.mp (hE_card2 e heBar) with ⟨a, b, hab, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hue
          rcases hue with h_ua | h_ub
          · subst h_ua; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab, heBar⟩, rfl⟩
          · subst h_ub
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.symm, by rwa [Finset.pair_comm]⟩, Finset.pair_comm u a⟩
      rw [← Finset.sum_filter, Finset.sum_const, hinc, nsmul_eq_mul]; ring
    have htot := Finset.sum_le_sum htri_e
    rw [Finset.sum_sub_distrib, hsum_deg_sq, Finset.sum_const, nsmul_eq_mul, hsum_tri] at htot
    linarith
  have hCS : (∑ u : Fin 13, (degBar u : ℤ)) ^ 2 ≤ 13 * ∑ u : Fin 13, (degBar u : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u : Fin 13, ∑ v : Fin 13, ((degBar u : ℤ) - (degBar v : ℤ)) ^ 2 :=
      Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
    have hexp : ∑ u : Fin 13, ∑ v : Fin 13, ((degBar u : ℤ) - (degBar v : ℤ)) ^ 2 =
        26 * (∑ u : Fin 13, (degBar u : ℤ) ^ 2) - 2 * (∑ u : Fin 13, (degBar u : ℤ)) ^ 2 := by
      have h1 : ∀ u v : Fin 13, ((degBar u : ℤ) - (degBar v : ℤ)) ^ 2 =
          (degBar u : ℤ) ^ 2 - 2 * (degBar u : ℤ) * (degBar v : ℤ) + (degBar v : ℤ) ^ 2 := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcross : ∑ u : Fin 13, ∑ v : Fin 13, 2 * (degBar u : ℤ) * (degBar v : ℤ) =
          2 * (∑ u : Fin 13, (degBar u : ℤ)) ^ 2 := by
        have : ∀ u : Fin 13, ∑ v : Fin 13, 2 * (degBar u : ℤ) * (degBar v : ℤ) =
            2 * (degBar u : ℤ) * ∑ v : Fin 13, (degBar v : ℤ) := fun u => by rw [← Finset.mul_sum]
        simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [← Finset.mul_sum, hcross]; ring
    linarith
  have hsum_deg_Z : (∑ u : Fin 13, (degBar u : ℤ)) = 2 * (E_bar.card : ℤ) := by exact_mod_cast hsum_deg
  rw [hsum_deg_Z] at hCS
  have hm_ge : (45 : ℤ) ≤ (E_bar.card : ℤ) := by exact_mod_cast hE_ge45
  have h39 : 4 * (E_bar.card : ℤ) ^ 2 - 169 * (E_bar.card : ℤ) ≤ 39 * (T_bar.card : ℤ) := by nlinarith
  have h495 : (495 : ℤ) ≤ 4 * (E_bar.card : ℤ) ^ 2 - 169 * (E_bar.card : ℤ) := by nlinarith
  exact_mod_cast (show (13 : ℤ) ≤ (T_bar.card : ℤ) by omega)

/-- **Main Combinatorial Contradiction on Evenized Cubic `Δ`**:
If `F : Bool → (Fin 13 → Bool) → Bool` has weighted degree `≤ 6` under `(3, 1^{13})`,
is normalized (`F false 0 = false`, `F true 0 = true`, `F false e_j = true`),
globally complement-even (`F (!b) (!y) = F b y`), and satisfies `F true e_j = true` for all `j`,
then `False` (via `64 ≤ E_Δ < 64`). -/
private lemma d6_even_cubic_triangle_contradiction
    (F : Bool → (Fin 13 → Bool) → Bool)
    (P : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ)
    (hwdeg : HasWdeg (fun _ : Fin 1 => 3) 6 P)
    (hrep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P =
        boolToReal (F b y))
    (hF00 : F false (fun _ => false) = false)
    (hF10 : F true (fun _ => false) = true)
    (hF01 : ∀ j : Fin 13, F false (fun m => decide (m = j)) = true)
    (hF11 : ∀ j : Fin 13, F true (fun m => decide (m = j)) = true)
    (heven : ∀ (b : Bool) (y : Fin 13 → Bool), F (!b) (fun j => !y j) = F b y) :
    False := by
  let S1 : Finset (Finset (Fin 13)) := Finset.powersetCard 1 (Finset.univ : Finset (Fin 13))
  let S3 : Finset (Finset (Fin 13)) := Finset.powersetCard 3 (Finset.univ : Finset (Fin 13))
  let subLe3 : Finset (Finset (Fin 13)) := (Finset.univ : Finset (Finset (Fin 13))).filter (fun U => U.card ≤ 3)
  let cDelta : Finset (Fin 13) → ℤ := fun U => mobiusCoeff (F true) U - mobiusCoeff (F false) U
  -- Step 1: Exact Möbius-to-Walsh expansion `8 * Δ(y) = ∑_{T ∈ subLe3} u_exact T * χ_T(y)`
  let uExact : Finset (Fin 13) → ℤ := fun T =>
    (-1 : ℤ) ^ T.card * ∑ U ∈ subLe3.filter (fun U => T ⊆ U), (2 : ℤ) ^ (3 - U.card) * cDelta U
  have hDelta_mob : ∀ y : Fin 13 → Bool,
      delta13 F y = ∑ U ∈ subLe3, (if U ⊆ supportOf y then (1 : ℤ) else 0) * cDelta U := by
    intro y
    have hm1 := representsPoly_mobius (F true) y
    have hm0 := representsPoly_mobius (F false) y
    change MvPolynomial.eval (fun j => boolToReal (y j)) (multilinearPoly (fun U => (mobiusCoeff (F true) U : ℝ))) =
      boolToReal (F true y) at hm1
    change MvPolynomial.eval (fun j => boolToReal (y j)) (multilinearPoly (fun U => (mobiusCoeff (F false) U : ℝ))) =
      boolToReal (F false y) at hm0
    rw [eval_multilinearPoly] at hm1 hm0
    have hR : (delta13 F y : ℝ) = ∑ U ∈ (supportOf y).powerset, (cDelta U : ℝ) := by
      have hd : (delta13 F y : ℝ) = boolToReal (F true y) - boolToReal (F false y) := by
        unfold delta13; cases h1 : F true y <;> cases h0 : F false y <;> norm_num [h1, h0, boolToInt, boolToReal]
      rw [hd, ← hm1, ← hm0, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro U _; simp [cDelta]
    have hZ : delta13 F y = ∑ U ∈ (supportOf y).powerset, cDelta U := by exact_mod_cast hR
    rw [hZ]
    have hflt : ∑ U ∈ subLe3, (if U ⊆ supportOf y then (1 : ℤ) else 0) * cDelta U =
        ∑ U ∈ subLe3.filter (fun U => U ⊆ supportOf y), cDelta U := by
      rw [Finset.sum_filter (s := subLe3)]; apply Finset.sum_congr rfl; intro U _; split_ifs <;> simp
    rw [hflt]
    symm; apply Finset.sum_subset
    · intro U hU; exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hU).2
    · intro U hU hnot
      have hsub : U ⊆ supportOf y := Finset.mem_powerset.mp hU
      have hgt : 3 < U.card := by
        by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ U, by omega⟩, hsub⟩)
      exact delta13_mobius_zero_gt3 F P hwdeg hrep U hgt
  have h8Delta : ∀ y : Fin 13 → Bool, 8 * delta13 F y = ∑ T ∈ subLe3, uExact T * walshSign T y := by
    intro y
    rw [hDelta_mob y, Finset.mul_sum]
    have hterm : ∀ U ∈ subLe3,
        8 * ((if U ⊆ supportOf y then (1 : ℤ) else 0) * cDelta U) =
        ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * (2 : ℤ) ^ (3 - U.card) * cDelta U * walshSign T y := by
      intro U hU
      have hUle : U.card ≤ 3 := (Finset.mem_filter.mp hU).2
      have hind := prod_one_sub_walsh_eq_indicator U y
      have hsum := prod_one_sub_walsh_eq_sum U y
      have hpow : (8 : ℤ) = (2 : ℤ) ^ (3 - U.card) * (2 : ℤ) ^ U.card := by
        rw [← pow_add, Nat.sub_add_cancel hUle]; norm_num
      have hmul : 8 * ((if U ⊆ supportOf y then (1 : ℤ) else 0) * cDelta U) =
          (2 : ℤ) ^ (3 - U.card) * cDelta U * ((2 : ℤ) ^ U.card * (if U ⊆ supportOf y then (1 : ℤ) else 0)) := by
        rw [hpow]; ring
      rw [hmul, ← hind, hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T _; ring
    rw [Finset.sum_congr rfl hterm]
    -- Swap sums over `U ∈ subLe3` and `T ⊆ U`!
    have hswap :
        ∑ U ∈ subLe3, ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * (2 : ℤ) ^ (3 - U.card) * cDelta U * walshSign T y =
        ∑ U ∈ subLe3, ∑ T ∈ subLe3,
          (if T ⊆ U then (-1 : ℤ) ^ T.card * (2 : ℤ) ^ (3 - U.card) * cDelta U * walshSign T y else 0) := by
      apply Finset.sum_congr rfl; intro U hU
      have hUle : U.card ≤ 3 := (Finset.mem_filter.mp hU).2
      rw [← Finset.sum_filter]
      congr 1; ext T; simp only [Finset.mem_powerset, Finset.mem_filter, subLe3, Finset.mem_univ, true_and]
      exact ⟨fun hTU => ⟨le_trans (Finset.card_le_card hTU) hUle, hTU⟩, fun h => h.2⟩
    rw [hswap, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    rw [← Finset.sum_filter]
    unfold uExact
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro U _; ring
  -- Step 2: By orthogonality, `uExact T = uCoeff13 F T` and `uExact T = 0` for even `|T|` (since `Δ(!y) = -Δ(y)`)!
  have hDelta_odd : ∀ y : Fin 13 → Bool, delta13 F (fun j => !y j) = -delta13 F y := by
    intro y; unfold delta13
    have h1 := heven true y
    have h0 := heven false y
    simp only [Bool.not_true, Bool.not_false] at h1 h0
    rw [h0, h1]; ring
  have hu_sum : ∀ T ∈ subLe3, ∑ y : Fin 13 → Bool, delta13 F y * walshSign T y = 1024 * uExact T := by
    intro T hT
    have h8 : 8 * (∑ y : Fin 13 → Bool, delta13 F y * walshSign T y) = 8192 * uExact T := by
      calc 8 * (∑ y : Fin 13 → Bool, delta13 F y * walshSign T y)
          = ∑ y : Fin 13 → Bool, (8 * delta13 F y) * walshSign T y := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
        _ = ∑ y : Fin 13 → Bool, (∑ S ∈ subLe3, uExact S * walshSign S y) * walshSign T y := by
            apply Finset.sum_congr rfl; intro y _; rw [h8Delta y]
        _ = ∑ S ∈ subLe3, uExact S * (∑ y : Fin 13 → Bool, walshSign S y * walshSign T y) := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro S _; rw [← Finset.mul_sum]
        _ = ∑ S ∈ subLe3, uExact S * (if S = T then (2 : ℤ) ^ 13 else 0) := by
            apply Finset.sum_congr rfl; intro S _; rw [sum_walshSign_mul]
        _ = 8192 * uExact T := by
            rw [Finset.sum_eq_single T]
            · norm_num; ring
            · intro S _ hne; simp [hne]
            · intro hnot; exact absurd hT hnot
    omega
  have hu_even_zero : ∀ T ∈ subLe3, Even T.card → uExact T = 0 := by
    intro T hT hTeven
    let bnot : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
    have hinv : ∑ y : Fin 13 → Bool, delta13 F y * walshSign T y =
        ∑ y : Fin 13 → Bool, delta13 F (fun j => !y j) * walshSign T (fun j => !y j) :=
      (Fintype.sum_equiv (Equiv.piCongrRight (fun _ => bnot)) _ _ (fun _ => rfl)).symm
    have hw_inv : ∀ y : Fin 13 → Bool, walshSign T (fun j => !y j) = walshSign T y := by
      intro y
      have : walshSign T (fun j => !y j) = (-1 : ℤ) ^ T.card * walshSign T y := by
        unfold walshSign; rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _; cases hyi : y i <;> simp [hyi]
      rw [this, Even.neg_one_pow hTeven, one_mul]
    simp_rw [hDelta_odd, hw_inv, neg_mul, Finset.sum_neg_distrib] at hinv
    have h0 : ∑ y : Fin 13 → Bool, delta13 F y * walshSign T y = 0 := by linarith
    have hs := hu_sum T hT
    omega
  have hdisj13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro T h1 h3
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c3 := (Finset.mem_powersetCard.mp h3).2; omega
  have h8Delta_odd : ∀ y : Fin 13 → Bool,
      8 * delta13 F y = (∑ T ∈ S1, uExact T * walshSign T y) + (∑ T ∈ S3, uExact T * walshSign T y) := by
    intro y
    rw [h8Delta y, ← Finset.sum_union hdisj13]
    symm; apply Finset.sum_subset
    · intro T hT; rcases Finset.mem_union.mp hT with h1 | h3
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, by have := (Finset.mem_powersetCard.mp h1).2; omega⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, by have := (Finset.mem_powersetCard.mp h3).2; omega⟩
    · intro T hT hnot
      have hle3 : T.card ≤ 3 := (Finset.mem_filter.mp hT).2
      have hne1 : T.card ≠ 1 := fun h => hnot (Finset.mem_union_left S3 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, h⟩))
      have hne3 : T.card ≠ 3 := fun h => hnot (Finset.mem_union_right S1 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, h⟩))
      have hev : Even T.card := by
        have : T.card = 0 ∨ T.card = 2 := by omega
        rcases this with h | h <;> simp [h]
      rw [hu_even_zero T hT hev, zero_mul]
  -- Step 3: Exact moments `U₁ = -14`, `U₃ = 22`, and `R₁ ≥ 2`!
  let U1 : ℤ := ∑ T ∈ S1, uExact T
  let U3 : ℤ := ∑ T ∈ S3, uExact T
  let R1 : ℤ := ∑ T ∈ S1, uExact T * (uExact T + 1)
  let R3 : ℤ := ∑ T ∈ S3, uExact T * (uExact T - 1)
  let E_delta : ℤ := (∑ T ∈ S1, (uExact T) ^ 2) + (∑ T ∈ S3, (uExact T) ^ 2)
  have hD0 : delta13 F (fun _ => false) = 1 := by unfold delta13; rw [hF10, hF00]; rfl
  have hDe : ∀ i : Fin 13, delta13 F (fun m => decide (m = i)) = 0 := by
    intro i; unfold delta13; rw [hF11 i, hF01 i]; rfl
  have hU1_add_U3 : U1 + U3 = 8 := by
    have h0 := h8Delta_odd (fun _ => false)
    have hw0 : ∀ T : Finset (Fin 13), walshSign T (fun _ => false) = 1 := fun T => by simp [walshSign]
    simp_rw [hD0, hw0, mul_one] at h0
    linarith
  have hU1_add_3U3 : U1 + 3 * U3 = 52 := by
    have hdiff : ∀ i : Fin 13,
        (∑ T ∈ S1, uExact T * (1 - walshSign T (fun m => decide (m = i)))) +
        (∑ T ∈ S3, uExact T * (1 - walshSign T (fun m => decide (m = i)))) = 8 := by
      intro i
      have hi := h8Delta_odd (fun m => decide (m = i))
      rw [hDe i] at hi
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    have hsum_i := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 13))) => hdiff i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_i
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := S1),
      Finset.sum_comm (s := Finset.univ) (t := S3)] at hsum_i
    have hinner : ∀ T : Finset (Fin 13),
        ∑ i : Fin 13, uExact T * (1 - walshSign T (fun m => decide (m = i))) = 2 * (T.card : ℤ) * uExact T := by
      intro T; rw [← Finset.mul_sum]
      have hw1 : ∀ i : Fin 13, (1 - walshSign T (fun m => decide (m = i))) = if i ∈ T then (2 : ℤ) else 0 := by
        intro i
        have hws : walshSign T (fun m => decide (m = i)) = if i ∈ T then (-1 : ℤ) else 1 := by
          rw [walshSign_eq_prod_univ, Finset.prod_eq_single i]
          · by_cases hi : i ∈ T <;> simp [hi]
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hws]; by_cases hi : i ∈ T <;> simp [hi]
      have hsum2 : ∑ i : Fin 13, (1 - walshSign T (fun m => decide (m = i))) = 2 * (T.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun i _ => hw1 i), ← Finset.sum_filter]
        have hf : (Finset.univ : Finset (Fin 13)).filter (fun i => i ∈ T) = T := by ext i; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum2]; ring
    have hs1 : ∑ T ∈ S1, ∑ i : Fin 13, uExact T * (1 - walshSign T (fun m => decide (m = i))) = 2 * U1 := by
      calc _ = ∑ T ∈ S1, 2 * uExact T := Finset.sum_congr rfl (fun T hT => by rw [hinner T, (Finset.mem_powersetCard.mp hT).2]; push_cast; ring)
        _ = 2 * U1 := by rw [← Finset.mul_sum]
    have hs3 : ∑ T ∈ S3, ∑ i : Fin 13, uExact T * (1 - walshSign T (fun m => decide (m = i))) = 6 * U3 := by
      calc _ = ∑ T ∈ S3, 6 * uExact T := Finset.sum_congr rfl (fun T hT => by rw [hinner T, (Finset.mem_powersetCard.mp hT).2]; push_cast; ring)
        _ = 6 * U3 := by rw [← Finset.mul_sum]
    rw [hs1, hs3] at hsum_i; norm_num at hsum_i; omega
  have hU1 : U1 = -14 := by omega
  have hU3 : U3 = 22 := by omega
  have hR1_ge2 : 2 ≤ R1 := by
    have hnn : ∀ T ∈ S1, 0 ≤ uExact T * (uExact T + 1) := fun T _ => by
      by_cases h : uExact T ≤ -1 <;> nlinarith
    by_contra hlt
    have hex_ge2 : ∃ T ∈ S1, 2 ≤ uExact T * (uExact T + 1) := by
      by_contra hnone; push Not at hnone
      have hall_ge_neg1 : ∀ T ∈ S1, (-1 : ℤ) ≤ uExact T := by
        intro T hT
        have hlt2 := hnone T hT
        by_contra hlt_neg1
        have : uExact T ≤ -2 := by omega
        nlinarith
      have hlb : (-13 : ℤ) ≤ U1 := by
        have hc1 : (S1.card : ℤ) = 13 := by
          have : S1.card = Nat.choose 13 1 := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [this]; decide
        calc (-13 : ℤ) = ∑ _T ∈ S1, (-1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hc1]; ring
          _ ≤ ∑ T ∈ S1, uExact T := Finset.sum_le_sum hall_ge_neg1
      omega
    rcases hex_ge2 with ⟨T0, hT0, h2⟩
    have hle : uExact T0 * (uExact T0 + 1) ≤ R1 :=
      Finset.single_le_sum hnn hT0
    omega
  -- Step 4: Pair degrees `d(e) = ∑_{T ∈ S3, e ⊆ T} uExact T = 2 * (1 + Δ(1_e)) ∈ {0, 2, 4}`!
  let S2 : Finset (Finset (Fin 13)) := Finset.powersetCard 2 (Finset.univ : Finset (Fin 13))
  let pairDeg : Finset (Fin 13) → ℤ := fun e => ∑ T ∈ S3.filter (fun T => e ⊆ T), uExact T
  have hpairDeg_eq : ∀ e ∈ S2, pairDeg e = 2 * (1 + delta13 F (indicator e)) := by
    intro e he
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2 with ⟨i, j, hij, rfl⟩
    -- 2nd-order discrete difference `Δ(0) - Δ(e_i) - Δ(e_j) + Δ(e_i + e_j)`!
    have h0 := h8Delta_odd (fun _ => false)
    have hi := h8Delta_odd (fun m => decide (m = i))
    have hj := h8Delta_odd (fun m => decide (m = j))
    have hij_ev := h8Delta_odd (indicator ({i, j} : Finset (Fin 13)))
    have hdiff2 : ∀ T : Finset (Fin 13),
        walshSign T (fun _ => false) - walshSign T (fun m => decide (m = i)) -
        walshSign T (fun m => decide (m = j)) + walshSign T (indicator ({i, j} : Finset (Fin 13))) =
        if ({i, j} : Finset (Fin 13)) ⊆ T then (4 : ℤ) else 0 := by
      intro T
      have h0w : walshSign T (fun _ => false) = 1 := by simp [walshSign]
      have hiw : walshSign T (fun m => decide (m = i)) = if i ∈ T then (-1 : ℤ) else 1 := by
        rw [walshSign_eq_prod_univ, Finset.prod_eq_single i]
        · by_cases h : i ∈ T <;> simp [h]
        · intro m _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hjw : walshSign T (fun m => decide (m = j)) = if j ∈ T then (-1 : ℤ) else 1 := by
        rw [walshSign_eq_prod_univ, Finset.prod_eq_single j]
        · by_cases h : j ∈ T <;> simp [h]
        · intro m _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hijw : walshSign T (indicator ({i, j} : Finset (Fin 13))) =
          (if i ∈ T then (-1 : ℤ) else 1) * (if j ∈ T then (-1 : ℤ) else 1) := by
        rw [walshSign_eq_prod_univ]
        have hpt : ∀ m : Fin 13,
            (if m ∈ T then (if indicator ({i, j} : Finset (Fin 13)) m = true then (-1 : ℤ) else 1) else 1) =
            (if m ∈ ({i, j} : Finset (Fin 13)) then (if m ∈ T then (-1 : ℤ) else 1) else 1) := by
          intro m; by_cases hm : m ∈ ({i, j} : Finset (Fin 13)) <;> by_cases hmT : m ∈ T <;> simp [indicator, hm, hmT]
        rw [Finset.prod_congr rfl (fun m _ => hpt m),
          ← Finset.prod_filter (s := Finset.univ) (p := fun m => m ∈ ({i, j} : Finset (Fin 13)))]
        have hf : (Finset.univ : Finset (Fin 13)).filter (fun m => m ∈ ({i, j} : Finset (Fin 13))) = {i, j} := by
          ext m; simp
        rw [hf, Finset.prod_pair hij]
      rw [h0w, hiw, hjw, hijw]
      have hsub : ({i, j} : Finset (Fin 13)) ⊆ T ↔ i ∈ T ∧ j ∈ T := by
        simp [Finset.insert_subset_iff]
      by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;> simp [hsub, hiT, hjT]
    have hcomb :
        8 * (delta13 F (fun _ => false) - delta13 F (fun m => decide (m = i)) -
             delta13 F (fun m => decide (m = j)) + delta13 F (indicator ({i, j} : Finset (Fin 13)))) =
        (∑ T ∈ S1, uExact T * (if ({i, j} : Finset (Fin 13)) ⊆ T then (4 : ℤ) else 0)) +
        (∑ T ∈ S3, uExact T * (if ({i, j} : Finset (Fin 13)) ⊆ T then (4 : ℤ) else 0)) := by
      have hlin :
          8 * (delta13 F (fun _ => false) - delta13 F (fun m => decide (m = i)) -
               delta13 F (fun m => decide (m = j)) + delta13 F (indicator ({i, j} : Finset (Fin 13)))) =
          8 * delta13 F (fun _ => false) - 8 * delta13 F (fun m => decide (m = i)) -
          8 * delta13 F (fun m => decide (m = j)) + 8 * delta13 F (indicator ({i, j} : Finset (Fin 13))) := by ring
      rw [hlin, h0, hi, hj, hij_ev]
      have hs : ∀ A : Finset (Finset (Fin 13)),
          (∑ T ∈ A, uExact T * walshSign T (fun _ => false)) -
          (∑ T ∈ A, uExact T * walshSign T (fun m => decide (m = i))) -
          (∑ T ∈ A, uExact T * walshSign T (fun m => decide (m = j))) +
          (∑ T ∈ A, uExact T * walshSign T (indicator ({i, j} : Finset (Fin 13)))) =
          ∑ T ∈ A, uExact T * (if ({i, j} : Finset (Fin 13)) ⊆ T then (4 : ℤ) else 0) := by
        intro A
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro T _
        rw [← hdiff2 T]; ring
      linarith [hs S1, hs S3]
    have hs1_zero : ∑ T ∈ S1, uExact T * (if ({i, j} : Finset (Fin 13)) ⊆ T then (4 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      have hcard1 : T.card = 1 := (Finset.mem_powersetCard.mp hT).2
      have hnot : ¬ ({i, j} : Finset (Fin 13)) ⊆ T := by
        intro hsub; have := Finset.card_le_card hsub; rw [Finset.card_pair hij, hcard1] at this; omega
      simp [hnot]
    have hs3_eq : ∑ T ∈ S3, uExact T * (if ({i, j} : Finset (Fin 13)) ⊆ T then (4 : ℤ) else 0) = 4 * pairDeg {i, j} := by
      unfold pairDeg; rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro T _; split_ifs <;> ring
    rw [hD0, hDe i, hDe j, hs1_zero, hs3_eq] at hcomb
    omega
  have hpairDeg_vals : ∀ e ∈ S2, pairDeg e = 0 ∨ pairDeg e = 2 ∨ pairDeg e = 4 := by
    intro e he
    rw [hpairDeg_eq e he]
    unfold delta13
    cases F true (indicator e) <;> cases F false (indicator e) <;> simp [boolToInt]
  have hsum_pairDeg : ∑ e ∈ S2, pairDeg e = 66 := by
    unfold pairDeg
    have hswap : ∑ e ∈ S2, ∑ T ∈ S3.filter (fun T => e ⊆ T), uExact T =
        ∑ T ∈ S3, ∑ e ∈ S2.filter (fun e => e ⊆ T), uExact T := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    have hcard3 : ∀ T ∈ S3, (S2.filter (fun e => e ⊆ T)).card = 3 := by
      intro T hT
      have hflt : S2.filter (fun e => e ⊆ T) = Finset.powersetCard 2 T := by
        ext e; simp only [Finset.mem_filter, S2, Finset.mem_powersetCard, Finset.subset_univ, true_and, and_comm]
      rw [hflt, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hT).2]; decide
    have h3 : ∑ T ∈ S3, ∑ _e ∈ S2.filter (fun e => e ⊆ T), uExact T = 3 * U3 := by
      calc _ = ∑ T ∈ S3, 3 * uExact T := Finset.sum_congr rfl (fun T hT => by rw [Finset.sum_const, hcard3 T hT, nsmul_eq_mul]; rfl)
        _ = 3 * U3 := by rw [← Finset.mul_sum]
    rw [h3, hU3]; rfl
  -- Step 5: Positive-degree graph `E_pos` has `≤ 33` edges ⇒ complement `E_bar` has `m ≥ 45` edges!
  let E_pos : Finset (Finset (Fin 13)) := S2.filter (fun e => pairDeg e ≠ 0)
  let E_bar : Finset (Finset (Fin 13)) := S2.filter (fun e => pairDeg e = 0)
  have hE_pos_le : E_pos.card ≤ 33 := by
    have hge2 : ∑ e ∈ E_pos, (2 : ℤ) ≤ ∑ e ∈ E_pos, pairDeg e := by
      apply Finset.sum_le_sum; intro e he
      rcases Finset.mem_filter.mp he with ⟨heS2, hne0⟩
      rcases hpairDeg_vals e heS2 with h0 | h2 | h4
      · exact absurd h0 hne0
      · omega
      · omega
    have hsum_pos : ∑ e ∈ E_pos, pairDeg e = 66 := by
      rw [← hsum_pairDeg]; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e heS2 hnot
      by_contra hne0; exact hnot (Finset.mem_filter.mpr ⟨heS2, hne0⟩)
    rw [Finset.sum_const, nsmul_eq_mul, hsum_pos] at hge2
    omega
  have hE_bar_ge45 : 45 ≤ E_bar.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S2) (p := fun e => pairDeg e = 0)
    have hS2_card : S2.card = 78 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    have heq_pos : S2.filter (fun e => ¬ pairDeg e = 0) = E_pos := rfl
    have heq_bar : S2.filter (fun e => pairDeg e = 0) = E_bar := rfl
    rw [heq_pos, heq_bar, hS2_card] at hpart
    omega
  -- Step 6: Complement-graph triangle lower bound `τ(Ḡ) ≥ 13` via isolated graph lemma!
  let T_bar : Finset (Finset (Fin 13)) := S3.filter (fun T => ∀ e ∈ Finset.powersetCard 2 T, e ∈ E_bar)
  have hT_bar_ge13 : 13 ≤ T_bar.card :=
    triangle_count_ge_13_of_edges_ge_45 E_bar
      (fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2)
      hE_bar_ge45
  -- Step 7: Every independent triple `T ∈ T_bar` satisfies `uExact T ≤ -1` via 3rd-order discrete difference!
  have hT_bar_neg : ∀ T ∈ T_bar, uExact T ≤ -1 := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTS3, hall_bar⟩
    rcases Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hTS3).2 with ⟨i, j, k, hij, hik, hjk, rfl⟩
    have hD_ij : delta13 F (indicator ({i, j} : Finset (Fin 13))) = -1 := by
      have he : ({i, j} : Finset (Fin 13)) ∈ E_bar := hall_bar {i, j} (Finset.mem_powersetCard.mpr ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp, Finset.card_pair hij⟩)
      have h0 : pairDeg {i, j} = 0 := (Finset.mem_filter.mp he).2
      have hpe := hpairDeg_eq {i, j} (Finset.mem_filter.mp he).1
      omega
    have hD_ik : delta13 F (indicator ({i, k} : Finset (Fin 13))) = -1 := by
      have he : ({i, k} : Finset (Fin 13)) ∈ E_bar := hall_bar {i, k} (Finset.mem_powersetCard.mpr ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp, Finset.card_pair hik⟩)
      have h0 : pairDeg {i, k} = 0 := (Finset.mem_filter.mp he).2
      have hpe := hpairDeg_eq {i, k} (Finset.mem_filter.mp he).1
      omega
    have hD_jk : delta13 F (indicator ({j, k} : Finset (Fin 13))) = -1 := by
      have he : ({j, k} : Finset (Fin 13)) ∈ E_bar := hall_bar {j, k} (Finset.mem_powersetCard.mpr ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp, Finset.card_pair hjk⟩)
      have h0 : pairDeg {j, k} = 0 := (Finset.mem_filter.mp he).2
      have hpe := hpairDeg_eq {j, k} (Finset.mem_filter.mp he).1
      omega
    -- Direct 8-term identity on `{i, j, k}`!
    have h8id :
        delta13 F (fun _ => false) -
        delta13 F (fun m => decide (m = i)) -
        delta13 F (fun m => decide (m = j)) -
        delta13 F (fun m => decide (m = k)) +
        delta13 F (indicator ({i, j} : Finset (Fin 13))) +
        delta13 F (indicator ({i, k} : Finset (Fin 13))) +
        delta13 F (indicator ({j, k} : Finset (Fin 13))) -
        delta13 F (indicator ({i, j, k} : Finset (Fin 13))) = uExact {i, j, k} := by
      have hw8 : ∀ U : Finset (Fin 13),
          walshSign U (fun _ => false) -
          walshSign U (fun m => decide (m = i)) -
          walshSign U (fun m => decide (m = j)) -
          walshSign U (fun m => decide (m = k)) +
          walshSign U (indicator ({i, j} : Finset (Fin 13))) +
          walshSign U (indicator ({i, k} : Finset (Fin 13))) +
          walshSign U (indicator ({j, k} : Finset (Fin 13))) -
          walshSign U (indicator ({i, j, k} : Finset (Fin 13))) =
          if ({i, j, k} : Finset (Fin 13)) ⊆ U then (8 : ℤ) else 0 := by
        intro U
        have hws_ind : ∀ S : Finset (Fin 13), walshSign U (indicator S) = ∏ m ∈ S, (if m ∈ U then (-1 : ℤ) else 1) := by
          intro S
          rw [walshSign_eq_prod_univ]
          have hpt : ∀ m : Fin 13,
              (if m ∈ U then (if indicator S m = true then (-1 : ℤ) else 1) else 1) =
              (if m ∈ S then (if m ∈ U then (-1 : ℤ) else 1) else 1) := by
            intro m; by_cases hmS : m ∈ S <;> by_cases hmU : m ∈ U <;> simp [indicator, hmS, hmU]
          simp_rw [hpt, ← Finset.prod_filter]
          have hf : (Finset.univ : Finset (Fin 13)).filter (fun m => m ∈ S) = S := by ext m; simp
          rw [hf]
        have h0w : walshSign U (fun _ => false) = 1 := by simp [walshSign]
        have hiw : walshSign U (fun m => decide (m = i)) = if i ∈ U then (-1 : ℤ) else 1 := by
          have : (fun m : Fin 13 => decide (m = i)) = indicator ({i} : Finset (Fin 13)) := by funext m; simp [indicator]
          rw [this, hws_ind, Finset.prod_singleton]
        have hjw : walshSign U (fun m => decide (m = j)) = if j ∈ U then (-1 : ℤ) else 1 := by
          have : (fun m : Fin 13 => decide (m = j)) = indicator ({j} : Finset (Fin 13)) := by funext m; simp [indicator]
          rw [this, hws_ind, Finset.prod_singleton]
        have hkw : walshSign U (fun m => decide (m = k)) = if k ∈ U then (-1 : ℤ) else 1 := by
          have : (fun m : Fin 13 => decide (m = k)) = indicator ({k} : Finset (Fin 13)) := by funext m; simp [indicator]
          rw [this, hws_ind, Finset.prod_singleton]
        have hijw : walshSign U (indicator ({i, j} : Finset (Fin 13))) =
            (if i ∈ U then (-1 : ℤ) else 1) * (if j ∈ U then (-1 : ℤ) else 1) := by
          rw [hws_ind, Finset.prod_pair hij]
        have hikw : walshSign U (indicator ({i, k} : Finset (Fin 13))) =
            (if i ∈ U then (-1 : ℤ) else 1) * (if k ∈ U then (-1 : ℤ) else 1) := by
          rw [hws_ind, Finset.prod_pair hik]
        have hjkw : walshSign U (indicator ({j, k} : Finset (Fin 13))) =
            (if j ∈ U then (-1 : ℤ) else 1) * (if k ∈ U then (-1 : ℤ) else 1) := by
          rw [hws_ind, Finset.prod_pair hjk]
        have hijkw : walshSign U (indicator ({i, j, k} : Finset (Fin 13))) =
            (if i ∈ U then (-1 : ℤ) else 1) * ((if j ∈ U then (-1 : ℤ) else 1) * (if k ∈ U then (-1 : ℤ) else 1)) := by
          rw [hws_ind, Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk]
        rw [h0w, hiw, hjw, hkw, hijw, hikw, hjkw, hijkw]
        have hsub : ({i, j, k} : Finset (Fin 13)) ⊆ U ↔ i ∈ U ∧ j ∈ U ∧ k ∈ U := by
          simp [Finset.insert_subset_iff]
        by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U <;> by_cases hkU : k ∈ U <;> simp [hsub, hiU, hjU, hkU]
      have hcomb :
          8 * (delta13 F (fun _ => false) - delta13 F (fun m => decide (m = i)) -
               delta13 F (fun m => decide (m = j)) - delta13 F (fun m => decide (m = k)) +
               delta13 F (indicator ({i, j} : Finset (Fin 13))) +
               delta13 F (indicator ({i, k} : Finset (Fin 13))) +
               delta13 F (indicator ({j, k} : Finset (Fin 13))) -
               delta13 F (indicator ({i, j, k} : Finset (Fin 13)))) =
          (∑ U ∈ S1, uExact U * (if ({i, j, k} : Finset (Fin 13)) ⊆ U then (8 : ℤ) else 0)) +
          (∑ U ∈ S3, uExact U * (if ({i, j, k} : Finset (Fin 13)) ⊆ U then (8 : ℤ) else 0)) := by
        have h0 := h8Delta_odd (fun _ => false)
        have hi := h8Delta_odd (fun m => decide (m = i))
        have hj := h8Delta_odd (fun m => decide (m = j))
        have hk := h8Delta_odd (fun m => decide (m = k))
        have hij_e := h8Delta_odd (indicator ({i, j} : Finset (Fin 13)))
        have hik_e := h8Delta_odd (indicator ({i, k} : Finset (Fin 13)))
        have hjk_e := h8Delta_odd (indicator ({j, k} : Finset (Fin 13)))
        have hijk_e := h8Delta_odd (indicator ({i, j, k} : Finset (Fin 13)))
        have hs : ∀ A : Finset (Finset (Fin 13)),
            (∑ U ∈ A, uExact U * walshSign U (fun _ => false)) -
            (∑ U ∈ A, uExact U * walshSign U (fun m => decide (m = i))) -
            (∑ U ∈ A, uExact U * walshSign U (fun m => decide (m = j))) -
            (∑ U ∈ A, uExact U * walshSign U (fun m => decide (m = k))) +
            (∑ U ∈ A, uExact U * walshSign U (indicator ({i, j} : Finset (Fin 13)))) +
            (∑ U ∈ A, uExact U * walshSign U (indicator ({i, k} : Finset (Fin 13)))) +
            (∑ U ∈ A, uExact U * walshSign U (indicator ({j, k} : Finset (Fin 13)))) -
            (∑ U ∈ A, uExact U * walshSign U (indicator ({i, j, k} : Finset (Fin 13)))) =
            ∑ U ∈ A, uExact U * (if ({i, j, k} : Finset (Fin 13)) ⊆ U then (8 : ℤ) else 0) := by
          intro A
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro U _; rw [← hw8 U]; ring
        linarith [hs S1, hs S3]
      have hcard_ijk : ({i, j, k} : Finset (Fin 13)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
      have hs1_0 : ∑ U ∈ S1, uExact U * (if ({i, j, k} : Finset (Fin 13)) ⊆ U then (8 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro U hU
        have hnot : ¬ ({i, j, k} : Finset (Fin 13)) ⊆ U := by
          intro hsub; have := Finset.card_le_card hsub; rw [hcard_ijk, (Finset.mem_powersetCard.mp hU).2] at this; omega
        simp [hnot]
      have hs3_eq : ∑ U ∈ S3, uExact U * (if ({i, j, k} : Finset (Fin 13)) ⊆ U then (8 : ℤ) else 0) = 8 * uExact {i, j, k} := by
        rw [Finset.sum_eq_single ({i, j, k} : Finset (Fin 13))]
        · simp [mul_comm]
        · intro U hU hne
          have hnot : ¬ ({i, j, k} : Finset (Fin 13)) ⊆ U := by
            intro hsub
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_ijk, (Finset.mem_powersetCard.mp hU).2])
            exact hne heq.symm
          simp [hnot]
        · intro hnot
          exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_ijk⟩) hnot
      rw [hs1_0, hs3_eq] at hcomb
      omega
    have hD_ge_neg1 : (-1 : ℤ) ≤ delta13 F (indicator ({i, j, k} : Finset (Fin 13))) := by
      unfold delta13; cases F true _ <;> cases F false _ <;> simp [boolToInt]
    rw [hD0, hDe i, hDe j, hDe k, hD_ij, hD_ik, hD_jk] at h8id
    omega
  -- Step 8: `R₃ ≥ 26`, `E_Δ = 36 + R₁ + R₃ ≥ 64`, contradicting strict Parseval `128 E_Δ < 8192`!
  have hR3_ge26 : 26 ≤ R3 := by
    have hnn : ∀ T ∈ S3, 0 ≤ uExact T * (uExact T - 1) := fun T _ => by
      by_cases h : uExact T ≤ 0 <;> nlinarith
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun T => ∀ e ∈ Finset.powersetCard 2 T, e ∈ E_bar) S3)
      (fun T hT _ => hnn T hT)
    have h2 : ∑ _T ∈ T_bar, (2 : ℤ) ≤ ∑ T ∈ T_bar, uExact T * (uExact T - 1) := by
      apply Finset.sum_le_sum; intro T hT
      have hle := hT_bar_neg T hT
      nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h13 : (13 : ℤ) ≤ (T_bar.card : ℤ) := by exact_mod_cast hT_bar_ge13
    dsimp only [R3]; linarith
  have hE_ge64 : 64 ≤ E_delta := by
    have h1 : ∑ T ∈ S1, (uExact T) ^ 2 = -U1 + R1 := by
      dsimp only [U1, R1]; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T _; ring
    have h3 : ∑ T ∈ S3, (uExact T) ^ 2 = U3 + R3 := by
      dsimp only [U3, R3]; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T _; ring
    dsimp only [E_delta]; rw [h1, h3, hU1, hU3]; omega
  -- Parseval: `64 * ∑_y Δ(y)^2 = ∑_y (8 Δ(y))^2 = 8192 * E_delta`, hence `∑_y Δ(y)^2 = 128 * E_delta`!
  have hParseval : ∑ y : Fin 13 → Bool, (delta13 F y) ^ 2 = 128 * E_delta := by
    have h64 : 64 * ∑ y : Fin 13 → Bool, (delta13 F y) ^ 2 = 8192 * E_delta := by
      calc 64 * ∑ y : Fin 13 → Bool, (delta13 F y) ^ 2
          = ∑ y : Fin 13 → Bool, (8 * delta13 F y) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
        _ = ∑ y : Fin 13 → Bool, (∑ T ∈ S1 ∪ S3, uExact T * walshSign T y) ^ 2 := by
            apply Finset.sum_congr rfl; intro y _
            rw [h8Delta_odd y, Finset.sum_union hdisj13]
        _ = ∑ T ∈ S1 ∪ S3, ∑ U ∈ S1 ∪ S3, uExact T * uExact U *
              (∑ y : Fin 13 → Bool, walshSign T y * walshSign U y) := by
            have hsq : ∀ y : Fin 13 → Bool, (∑ T ∈ S1 ∪ S3, uExact T * walshSign T y) ^ 2 =
                ∑ T ∈ S1 ∪ S3, ∑ U ∈ S1 ∪ S3, uExact T * uExact U * (walshSign T y * walshSign U y) := by
              intro y; rw [sq, Finset.sum_mul_sum]
              apply Finset.sum_congr rfl; intro T _; apply Finset.sum_congr rfl; intro U _; ring
            simp_rw [hsq]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro T _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro U _; rw [← Finset.mul_sum]
        _ = ∑ T ∈ S1 ∪ S3, 8192 * (uExact T) ^ 2 := by
            apply Finset.sum_congr rfl; intro T hT
            have hinner : ∀ U ∈ S1 ∪ S3, uExact T * uExact U * (∑ y : Fin 13 → Bool, walshSign T y * walshSign U y) =
                if U = T then 8192 * (uExact T) ^ 2 else 0 := by
              intro U _; rw [sum_walshSign_mul]
              by_cases hUT : U = T
              · subst hUT; simp; ring
              · have hTU : T ≠ U := Ne.symm hUT; simp [hUT, hTU]
            rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (S1 ∪ S3) T, if_pos hT]
        _ = 8192 * E_delta := by
            rw [← Finset.mul_sum, Finset.sum_union hdisj13]
    omega
  -- Strict upper bound: `Δ(y)^2 ≤ 1` for all `y` and `Δ(e_0)^2 = 0`, so `∑_y Δ(y)^2 ≤ 8191`!
  have hsum_lt : ∑ y : Fin 13 → Bool, (delta13 F y) ^ 2 ≤ 8191 := by
    let e0 : Fin 13 → Bool := fun m => decide (m = 0)
    have hsplit : ∑ y : Fin 13 → Bool, (delta13 F y) ^ 2 =
        (delta13 F e0) ^ 2 + ∑ y ∈ Finset.univ.erase e0, (delta13 F y) ^ 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)).symm
    have h0 : (delta13 F e0) ^ 2 = 0 := by rw [hDe 0]; norm_num
    have hle1 : ∑ y ∈ Finset.univ.erase e0, (delta13 F y) ^ 2 ≤ ∑ _y ∈ Finset.univ.erase e0, (1 : ℤ) := by
      apply Finset.sum_le_sum; intro y _
      unfold delta13; cases F true y <;> cases F false y <;> norm_num [boolToInt]
    have hcard_er : ((Finset.univ : Finset (Fin 13 → Bool)).erase e0).card = 8191 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ e0), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      decide
    rw [Finset.sum_const, hcard_er, nsmul_eq_mul, mul_one] at hle1
    omega
  omega

/-- **Unconditional End-to-End No-Go Theorem for `D = 6, w = (3, 1^{13})`**:
No normalized, origin-sensitive Boolean function `F : {0,1}^{14} → {0,1}` admits a real
polynomial representation of weighted degree `≤ 6` under weights `w = (3, 1^{13})`. -/
theorem weighted_d6_no_3_1_13_poly_proof
    (F : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 14, (if i.val = 0 then 3 else 1) * m i) ≤ 6)
    (hrep : ∀ x : Fin 14 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 14, F (fun j => decide (j = i)) = true) :
    False := by
  -- Transport `F` and `P` to `(Fin 1 → Bool) → (Fin 13 → Bool) → Bool` and `MvPolynomial (Fin 1 ⊕ Fin 13) ℝ`
  let F2 : (Fin 1 → Bool) → (Fin 13 → Bool) → Bool := fun x y => F (Fin.cons (x 0) y)
  let equiv14 : Fin 14 ≃ (Fin 1 ⊕ Fin 13) :=
    { toFun := fun i => if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
      invFun := Sum.elim (fun _ => 0) Fin.succ
      left_inv := fun i => by
        by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; simp; omega
      right_inv := fun v => by
        cases v with
        | inl a => fin_cases a; simp
        | inr j => simp [Fin.succ_ne_zero] }
  let P2 : MvPolynomial (Fin 1 ⊕ Fin 13) ℝ := MvPolynomial.rename equiv14 P
  have hP2_deg : HasWdeg (fun _ : Fin 1 => 3) 6 P2 := by
    intro m hm
    unfold P2 at hm
    have hmem : ∃ m0 ∈ P.support, Finsupp.mapDomain equiv14 m0 = m := by
      refine ⟨Finsupp.mapDomain equiv14.symm m, ?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff] at hm ⊢
        have hcomp : Finsupp.mapDomain equiv14 (Finsupp.mapDomain equiv14.symm m) = m := by
          rw [← Finsupp.mapDomain_comp]
          have hid : (⇑equiv14 ∘ ⇑equiv14.symm) = id := funext (fun x => equiv14.apply_symm_apply x)
          rw [hid, Finsupp.mapDomain_id]
        have hc : (MvPolynomial.rename equiv14 P).coeff m = P.coeff (Finsupp.mapDomain equiv14.symm m) := by
          have h1 := MvPolynomial.coeff_rename_mapDomain equiv14 equiv14.injective P (Finsupp.mapDomain equiv14.symm m)
          rw [hcomp] at h1; exact h1
        rw [← hc]; exact hm
      · rw [← Finsupp.mapDomain_comp]
        have hid : (⇑equiv14 ∘ ⇑equiv14.symm) = id := funext (fun x => equiv14.apply_symm_apply x)
        rw [hid, Finsupp.mapDomain_id]
    rcases hmem with ⟨m0, hm0, rfl⟩
    have hle := hwdeg m0 hm0
    have heq : (∑ i : Fin 1, (fun _ : Fin 1 => 3) i * (Finsupp.mapDomain equiv14 m0) (Sum.inl i)) +
        (∑ j : Fin 13, (Finsupp.mapDomain equiv14 m0) (Sum.inr j)) =
        ∑ i : Fin 14, (if i.val = 0 then 3 else 1) * m0 i := by
      have hmap : ∀ (m : Fin 14 →₀ ℕ) (i : Fin 14), (Finsupp.mapDomain equiv14 m) (equiv14 i) = m i := by
        intro m; induction m using Finsupp.induction with
        | zero => intro i; simp
        | single_add a b f _ _ ih =>
          intro i; rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih i]
          simp [Finsupp.single_apply, equiv14.injective.eq_iff]
      have hsum := (Fintype.sum_equiv equiv14
        (fun i : Fin 14 => (if i.val = 0 then 3 else 1) * m0 i)
        (fun v : Fin 1 ⊕ Fin 13 => (Sum.elim (fun _ => 3) (fun _ => 1) v) * (Finsupp.mapDomain equiv14 m0) v)
        (fun i => by
          rw [hmap m0 i]
          by_cases h : i.val = 0
          · have h0 : i = 0 := Fin.ext h; subst h0; simp [equiv14]
          · simp only [h, ↓reduceIte, equiv14, Equiv.coe_fn_mk, ↓reduceDIte, Sum.elim_inr, one_mul])).symm
      rw [← hsum, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, one_mul]
    omega
  have hP2_rep : ∀ (x : Fin 1 → Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P2 =
        boolToReal (F2 x y) := by
    intro x y; unfold P2 F2
    rw [MvPolynomial.eval_rename, ← hrep (Fin.cons (x 0) y)]
    have hfn : (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) ∘ equiv14) =
        (fun i : Fin 14 => boolToReal (Fin.cons (α := fun _ => Bool) (x 0) y i)) := by
      funext i; simp only [Function.comp_apply, equiv14, Equiv.coe_fn_mk]
      by_cases hi : i.val = 0
      · have h0 : i = 0 := Fin.ext hi; subst h0; simp
      · have hj_lt : i.val - 1 < 13 := by omega
        have hi_eq : i = Fin.succ ⟨i.val - 1, hj_lt⟩ := by ext; simp; omega
        conv_rhs => rw [hi_eq, Fin.cons_succ]
        simp [hi]
    rw [hfn]
  have hF2_0 : F2 (fun _ => false) (fun _ => false) = false := by
    unfold F2
    have : Fin.cons false (fun _ : Fin 13 => false) = (fun _ : Fin 14 => false) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [this]; exact hF0
  have hF2_h : ∀ i : Fin 1, F2 (fun a => decide (a = i)) (fun _ => false) = true := by
    intro i; have hi : i = 0 := Fin.eq_zero i; subst hi; unfold F2
    have harg : Fin.cons (decide ((0 : Fin 1) = 0)) (fun _ : Fin 13 => false) =
        (fun m : Fin 14 => decide (m = 0)) := by
      funext m; refine Fin.cases ?_ ?_ m <;> simp [Fin.succ_ne_zero]
    rw [harg]; exact hF1 0
  have hF2_l : ∀ j : Fin 13, F2 (fun _ => false) (fun b => decide (b = j)) = true := by
    intro j; unfold F2
    have : Fin.cons false (fun b : Fin 13 => decide (b = j)) = (fun m : Fin 14 => decide (m = j.succ)) := by
      funext m; refine Fin.cases ?_ ?_ m
      · simp [Ne.symm (Fin.succ_ne_zero j)]
      · intro b; simp [Fin.succ_inj]
    rw [this]; exact hF1 j.succ
  -- Apply Dual #1 (`d6_exists_evenization_coord`) to get `k : Fin 13` with `F2 1 (1 ⊕ e_k) = true`!
  let Fb : Bool → (Fin 13 → Bool) → Bool := fun b y => F2 (fun _ => b) y
  have hFb_rep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P2 =
        boolToReal (Fb b y) := fun b y => hP2_rep (fun _ => b) y
  have hex_k : ∃ k : Fin 13, F2 (fun _ => true) (fun m => decide (m ≠ k)) = true :=
    d6_exists_evenization_coord Fb P2 hP2_deg hFb_rep hF2_0 (hF2_h 0) hF2_l
  rcases hex_k with ⟨k, hk⟩
  -- Apply General Weighted Evenization (`weighted_evenization_general_proof`)!
  have hev := weighted_evenization_general_proof (w_h := fun _ : Fin 1 => 3) (D := 6)
    ⟨3, rfl⟩ (fun _ => ⟨1, rfl⟩) F2 P2 hP2_deg hP2_rep hF2_0 hF2_h hF2_l k hk
  rcases hev with ⟨h0', hh', hl', hev', ⟨P', hP'_deg, hP'_rep⟩⟩
  let Ft : Bool → (Fin 13 → Bool) → Bool := fun b y =>
    (if y k then F2 (fun _ => !b) (fun m => !y m) else F2 (fun _ => b) y)
  have hFt_rep : ∀ (b : Bool) (y : Fin 13 → Bool),
      MvPolynomial.eval (Sum.elim (fun _ => boolToReal b) (fun j => boolToReal (y j))) P' =
        boolToReal (Ft b y) := fun b y => hP'_rep (fun _ => b) y
  have hFt_ev : ∀ (b : Bool) (y : Fin 13 → Bool), Ft (!b) (fun m => !y m) = Ft b y := fun b y =>
    hev' (fun _ => b) y
  -- Apply Dual #2 (`d6_even_forces_F1_units`)!
  have hFt_11 : ∀ j : Fin 13, Ft true (fun m => decide (m = j)) = true :=
    d6_even_forces_F1_units Ft P' hP'_deg hFt_rep h0' (hh' 0) hl' hFt_ev
  -- Apply the cubic difference + complement-graph triangle contradiction!
  exact d6_even_cubic_triangle_contradiction Ft P' hP'_deg hFt_rep h0' (hh' 0) hl' hFt_11 hFt_ev

/-! ### Part 4: Self-Contained Public Signatures for `Challenge.lean` / `Solution.lean` -/

theorem weighted_evenization_general_raw :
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
  intro n_h n_l D w_h hD hw F P hwdeg hrep hF0 hFh hFl k hk
  exact weighted_evenization_general_proof w_h hD hw F P hwdeg hrep hF0 hFh hFl k hk

theorem weighted_d6_no_3_1_13_poly_raw :
    ∀ (F : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 14, (if i.val = 0 then 3 else 1) * m i) ≤ 6) →
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 14, F (fun j => decide (j = i)) = true) →
      False := by
  intro F P hwdeg hrep hF0 hF1
  exact weighted_d6_no_3_1_13_poly_proof F P hwdeg hrep hF0 hF1

end DegreeSensitivity

