module

public import DegreeSensitivity.KasamiTokuraRM
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-!
# NAE₃ Lifting, General Weighted Self-Dualization, and Triple-Replication Spectral Rigidity

Self-contained Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) unifying Track A (`(14, 5)` extremal Boolean
functions) and Track B (`D = 5, w = (2, 1^{11})` weighted composition):

1. **General Weighted Self-Dualization Lemma** (`weighted_self_dualization_general_proof`)
2. **NAE₃ Lifting & Forced Slice Endpoints** (`nae_lifting_forced_endpoints_proof`)
3. **Triple-Replication Spectral Rigidity** (`nae_triple_replication_spectral_rigidity_proof`)
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: General Weighted Self-Dualization Lemma -/

/-- Weighted degree condition on a real multivariate polynomial `P` over `Fin n_h ⊕ Fin n_l`
with heavy weights `w_h : Fin n_h → ℕ` and light weights `1`. -/
def HasWeightedDeg {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (D : ℕ)
    (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) : Prop :=
  ∀ m ∈ P.support,
    (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D

private lemma hasWeightedDeg_zero {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (D : ℕ) :
    HasWeightedDeg w_h D (0 : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
  intro m hm; simp at hm

private lemma hasWeightedDeg_C {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (D : ℕ) (c : ℝ) :
    HasWeightedDeg w_h D (MvPolynomial.C c : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
  intro m hm
  have hne : (MvPolynomial.C c : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  have h0 : m = 0 := by
    by_contra hne0
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne0)] at hne
    exact hne rfl
  subst h0; simp

private lemma hasWeightedDeg_add {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D : ℕ}
    {P Q : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ}
    (hP : HasWeightedDeg w_h D P) (hQ : HasWeightedDeg w_h D Q) :
    HasWeightedDeg w_h D (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma hasWeightedDeg_smul {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D : ℕ}
    (c : ℝ) {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ}
    (hP : HasWeightedDeg w_h D P) :
    HasWeightedDeg w_h D (c • P) := by
  intro m hm
  exact hP m (MvPolynomial.support_smul hm)

private lemma hasWeightedDeg_sub {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D : ℕ}
    {P Q : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ}
    (hP : HasWeightedDeg w_h D P) (hQ : HasWeightedDeg w_h D Q) :
    HasWeightedDeg w_h D (P - Q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Q]
  exact hasWeightedDeg_add hP (hasWeightedDeg_smul (-1) hQ)

private lemma hasWeightedDeg_mul {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D₁ D₂ : ℕ}
    {P Q : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ}
    (hP : HasWeightedDeg w_h D₁ P) (hQ : HasWeightedDeg w_h D₂ Q) :
    HasWeightedDeg w_h (D₁ + D₂) (P * Q) := by
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have h1 := hP m₁ hm₁
  have h2 := hQ m₂ hm₂
  simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  omega

private lemma hasWeightedDeg_X_inl {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (i : Fin n_h) :
    HasWeightedDeg w_h (w_h i) (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
  intro m hm
  have hne : (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  have hmeq : m = Finsupp.single (Sum.inl i : Fin n_h ⊕ Fin n_l) 1 := by
    by_contra hne'
    rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne')] at hne
    exact hne rfl
  subst hmeq
  have h1 : ∑ a : Fin n_h, w_h a * (Finsupp.single (Sum.inl i : Fin n_h ⊕ Fin n_l) 1) (Sum.inl a) = w_h i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hne_a
      have : (Sum.inl a : Fin n_h ⊕ Fin n_l) ≠ Sum.inl i := fun h => hne_a (Sum.inl.inj h)
      rw [Finsupp.single_eq_of_ne this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∑ b : Fin n_l, (Finsupp.single (Sum.inl i : Fin n_h ⊕ Fin n_l) 1) (Sum.inr b) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    exact Finsupp.single_eq_of_ne (by simp)
  omega

private lemma hasWeightedDeg_X_inr {n_h n_l : ℕ} (w_h : Fin n_h → ℕ) (j : Fin n_l) :
    HasWeightedDeg w_h 1 (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
  intro m hm
  have hne : (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  have hmeq : m = Finsupp.single (Sum.inr j : Fin n_h ⊕ Fin n_l) 1 := by
    by_contra hne'
    rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne')] at hne
    exact hne rfl
  subst hmeq
  have h1 : ∑ a : Fin n_h, w_h a * (Finsupp.single (Sum.inr j : Fin n_h ⊕ Fin n_l) 1) (Sum.inl a) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [Finsupp.single_eq_of_ne (by simp), mul_zero]
  have h2 : ∑ b : Fin n_l, (Finsupp.single (Sum.inr j : Fin n_h ⊕ Fin n_l) 1) (Sum.inr b) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne_b
      have : (Sum.inr b : Fin n_h ⊕ Fin n_l) ≠ Sum.inr j := fun h => hne_b (Sum.inr.inj h)
      exact Finsupp.single_eq_of_ne this
    · intro h; exact absurd (Finset.mem_univ j) h
  omega

private lemma hasWeightedDeg_mono {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D₁ D₂ : ℕ}
    {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (h : HasWeightedDeg w_h D₁ P) (hle : D₁ ≤ D₂) :
    HasWeightedDeg w_h D₂ P :=
  fun m hm => le_trans (h m hm) hle

private lemma hasWeightedDeg_pow {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D : ℕ}
    {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWeightedDeg w_h D P) (k : ℕ) :
    HasWeightedDeg w_h (k * D) (P ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    simpa [MvPolynomial.C_1] using hasWeightedDeg_C w_h 0 (1 : ℝ)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasWeightedDeg_mul ih hP

private lemma hasWeightedDeg_finset_prod {ι : Type*} {n_h n_l : ℕ} {w_h : Fin n_h → ℕ}
    (s : Finset ι) (d : ι → ℕ) (f : ι → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hf : ∀ a ∈ s, HasWeightedDeg w_h (d a) (f a)) :
    HasWeightedDeg w_h (∑ a ∈ s, d a) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    simpa [MvPolynomial.C_1] using hasWeightedDeg_C w_h 0 (1 : ℝ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact hasWeightedDeg_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma hasWeightedDeg_finset_sum {ι : Type*} {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hf : ∀ a ∈ s, HasWeightedDeg w_h D (f a)) :
    HasWeightedDeg w_h D (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasWeightedDeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWeightedDeg_add (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma hasWeightedDeg_bind1_light_linear {n_h n_l : ℕ} {w_h : Fin n_h → ℕ} {D : ℕ}
    (g : Fin n_l → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hg : ∀ j, HasWeightedDeg w_h 1 (g j))
    {P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ} (hP : HasWeightedDeg w_h D P) :
    HasWeightedDeg w_h D (MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) g) P) := by
  rw [MvPolynomial.as_sum (p := P), map_sum]
  apply hasWeightedDeg_finset_sum
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, ← smul_eq_C_mul]
  apply hasWeightedDeg_smul
  rw [Finsupp.prod, map_prod]
  have hterm : HasWeightedDeg w_h
      (∑ v ∈ m.support, m v * Sum.elim w_h (fun _ => 1) v)
      (∏ v ∈ m.support,
        (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) g v) ^ (m v)) := by
    apply hasWeightedDeg_finset_prod
    intro v _
    cases v with
    | inl i => exact hasWeightedDeg_pow (hasWeightedDeg_X_inl w_h i) (m (Sum.inl i))
    | inr j => exact hasWeightedDeg_pow (hg j) (m (Sum.inr j))
  have hle : ∑ v ∈ m.support, m v * Sum.elim w_h (fun _ => 1) v ≤ D := by
    have hsplit : ∑ v ∈ m.support, m v * Sum.elim w_h (fun _ => 1) v =
        (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) := by
      rw [Finset.sum_subset (Finset.subset_univ m.support)]
      · rw [Fintype.sum_sum_type]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; simp [mul_comm]
        · apply Finset.sum_congr rfl; intro j _; simp
      · intro v _ hnot
        have hv0 : m v = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [hv0]
    rw [hsplit]; exact hP m hm
  have hprod_eq :
      ∏ v ∈ m.support, MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) g) (MvPolynomial.X v ^ m v) =
      ∏ v ∈ m.support, (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) g v) ^ m v := by
    apply Finset.prod_congr rfl; intro v _
    rw [map_pow, MvPolynomial.bind₁_X_right]
  rw [hprod_eq]
  exact hasWeightedDeg_mono hterm hle

private lemma eval_bind1 {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (x : τ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) = MvPolynomial.eval (fun s => MvPolynomial.eval x (f s)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.eval_C,
      map_mul, MvPolynomial.eval_C, Finsupp.prod, map_prod, map_prod, map_prod]
    congr 1; apply Finset.prod_congr rfl; intro s _
    rw [map_pow, map_pow, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]

/-- **General Weighted Self-Dualization Lemma**:
For ANY odd weighted degree `D`, ANY `n_h` heavy variables with even integer weights `w_h`,
and ANY `n_l` weight-`1` light variables: if `F` is normalized, origin-sensitive, has a real
polynomial representation of weighted degree `≤ D`, and satisfies `F 0 (1 ⊕ e_k) = false`
for some light coordinate `k : Fin n_l`, then `F̃(x, y) := if y k then !(F x (!y)) else F x y`
is normalized, origin-sensitive, pointwise self-dual in the light variables, and still admits
a real polynomial representation of weighted degree `≤ D`. -/
theorem weighted_self_dualization_general_proof
    {n_h n_l D : ℕ} (w_h : Fin n_h → ℕ)
    (hD_odd : Odd D) (hw_even : ∀ i : Fin n_h, Even (w_h i))
    (F : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool)
    (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ)
    (hwdeg : HasWeightedDeg w_h D P)
    (hrep : ∀ (x : Fin n_h → Bool) (y : Fin n_l → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (hF0 : F (fun _ => false) (fun _ => false) = false)
    (hFh : ∀ i : Fin n_h, F (fun a => decide (a = i)) (fun _ => false) = true)
    (hFl : ∀ j : Fin n_l, F (fun _ => false) (fun b => decide (b = j)) = true)
    (k : Fin n_l) (hk : F (fun _ => false) (fun b => decide (b ≠ k)) = false) :
    let Ftilde : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool :=
      fun x y => if y k then !(F x (fun b => !y b)) else F x y
    Ftilde (fun _ => false) (fun _ => false) = false ∧
    (∀ i : Fin n_h, Ftilde (fun a => decide (a = i)) (fun _ => false) = true) ∧
    (∀ j : Fin n_l, Ftilde (fun _ => false) (fun b => decide (b = j)) = true) ∧
    (∀ x y, Ftilde x (fun b => !y b) = !(Ftilde x y)) ∧
    ∃ Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ,
      HasWeightedDeg w_h D Ptilde ∧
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
  have hsd : ∀ x y, Ftilde x (fun b => !y b) = !(Ftilde x y) := by
    intro x y
    have hnotnot : (fun b : Fin n_l => !(!y b)) = y := by funext b; simp
    cases hyk : y k <;> simp [Ftilde, hyk, hnotnot]
  refine ⟨h0, hh, hl, hsd, ?_⟩
  let toZ : Fin n_l → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    fun j => (1 / 2 : ℝ) • (1 - MvPolynomial.X (Sum.inr j))
  let fromZ : Fin n_l → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    fun j => 1 - (2 : ℝ) • MvPolynomial.X (Sum.inr j)
  let negZ : Fin n_l → MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    fun j => -(MvPolynomial.X (Sum.inr j))
  have htoZ_deg : ∀ j, HasWeightedDeg w_h 1 (toZ j) := fun j =>
    hasWeightedDeg_smul _ (hasWeightedDeg_sub (by simpa [MvPolynomial.C_1] using hasWeightedDeg_C w_h 1 (1 : ℝ)) (hasWeightedDeg_X_inr w_h j))
  have hfromZ_deg : ∀ j, HasWeightedDeg w_h 1 (fromZ j) := fun j =>
    hasWeightedDeg_sub (by simpa [MvPolynomial.C_1] using hasWeightedDeg_C w_h 1 (1 : ℝ)) (hasWeightedDeg_smul 2 (hasWeightedDeg_X_inr w_h j))
  have hnegZ_deg : ∀ j, HasWeightedDeg w_h 1 (negZ j) := fun j => by
    change HasWeightedDeg w_h 1 (-(MvPolynomial.X (Sum.inr j)))
    rw [← neg_one_smul ℝ]
    exact hasWeightedDeg_smul (-1) (hasWeightedDeg_X_inr w_h j)
  let A : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) toZ) P
  let B : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) negZ) A
  have hA_deg : HasWeightedDeg w_h D A := hasWeightedDeg_bind1_light_linear toZ htoZ_deg hwdeg
  have hB_deg : HasWeightedDeg w_h D B := hasWeightedDeg_bind1_light_linear negZ hnegZ_deg hA_deg
  let A_odd : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := (1 / 2 : ℝ) • (A - B + 1)
  let A_even : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := (1 / 2 : ℝ) • (A + B - 1)
  have h1_deg : HasWeightedDeg w_h D (1 : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) := by
    simpa [MvPolynomial.C_1] using hasWeightedDeg_C w_h D (1 : ℝ)
  have hA_odd_deg : HasWeightedDeg w_h D A_odd :=
    hasWeightedDeg_smul _ (hasWeightedDeg_add (hasWeightedDeg_sub hA_deg hB_deg) h1_deg)
  have hB_coeff : ∀ m : (Fin n_h ⊕ Fin n_l) →₀ ℕ,
      B.coeff m = (-1 : ℝ) ^ (∑ j : Fin n_l, m (Sum.inr j)) * A.coeff m := by
    intro m
    have hB_eq : B = ∑ m' ∈ A.support,
        MvPolynomial.monomial m' ((-1 : ℝ) ^ (∑ j : Fin n_l, m' (Sum.inr j)) * A.coeff m') := by
      change MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) negZ) A = _
      conv_lhs => rw [MvPolynomial.as_sum (p := A)]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro m' _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
      have hprod :
          ∏ v ∈ m'.support,
            MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) negZ) (MvPolynomial.X v ^ m' v) =
          MvPolynomial.C ((-1 : ℝ) ^ (∑ j : Fin n_l, m' (Sum.inr j))) *
            ∏ v ∈ m'.support, MvPolynomial.X v ^ m' v := by
        have hstep : ∀ v ∈ m'.support,
            MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) negZ) (MvPolynomial.X v ^ m' v) =
            MvPolynomial.C (match v with | Sum.inl _ => (1 : ℝ) | Sum.inr j => (-1 : ℝ) ^ (m' (Sum.inr j))) *
              MvPolynomial.X v ^ m' v := by
          intro v _
          rw [map_pow, MvPolynomial.bind₁_X_right]
          cases v with
          | inl i => simp
          | inr j =>
            simp only [Sum.elim_inr, negZ]
            rw [neg_eq_neg_one_mul, mul_pow]
            have hc1 : ((-1 : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) ^ m' (Sum.inr j)) =
                MvPolynomial.C ((-1 : ℝ) ^ m' (Sum.inr j)) := by
              rw [← MvPolynomial.C_1, ← map_neg, ← map_pow]
            rw [hc1]
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ← map_prod]
        congr 1; congr 1
        rw [Finset.prod_subset (Finset.subset_univ m'.support)]
        · rw [Fintype.prod_sum_type, Finset.prod_const_one, one_mul, Finset.prod_pow_eq_pow_sum]
        · intro v _ hnot
          have hv0 : m' v = 0 := Finsupp.notMem_support_iff.mp hnot
          cases v with
          | inl _ => rfl
          | inr j => simp [hv0]
      rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.C_mul, Finsupp.prod]
      ring
    rw [hB_eq, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro m' _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hm_not
      have h0 : A.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm_not
      simp [h0]
  have hA_even_deg : HasWeightedDeg w_h (D - 1) A_even := by
    intro m hm
    have hleD : (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D :=
      (hasWeightedDeg_smul _ (hasWeightedDeg_sub (hasWeightedDeg_add hA_deg hB_deg) h1_deg)) m hm
    have hne0 : A_even.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hlight_even : Even (∑ j : Fin n_l, m (Sum.inr j)) := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have hpow : (-1 : ℝ) ^ (∑ j : Fin n_l, m (Sum.inr j)) = -1 := Odd.neg_one_pow hodd
      have hm_ne0 : m ≠ 0 := by
        intro h0; subst h0; simp at hodd
      have h1coeff : (1 : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ).coeff m = 0 := by
        rw [MvPolynomial.coeff_one, if_neg hm_ne0.symm]
      have hc : A_even.coeff m = 0 := by
        have hsub : A + B - (1 : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ) = A + B + MvPolynomial.C (-1) := by
          rw [sub_eq_add_neg, ← MvPolynomial.C_1, ← map_neg]
        change ((1 / 2 : ℝ) • (A + B - 1)).coeff m = 0
        rw [hsub, MvPolynomial.coeff_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
          MvPolynomial.coeff_C, if_neg hm_ne0.symm, hB_coeff m, hpow, smul_eq_mul]
        ring
      exact hne0 hc
    have hheavy_even : Even (∑ i : Fin n_h, w_h i * m (Sum.inl i)) := by
      have : ∀ i ∈ (Finset.univ : Finset (Fin n_h)), Even (w_h i * m (Sum.inl i)) :=
        fun i _ => Even.mul_right (hw_even i) _
      exact Finset.even_sum _ this
    have htot_even : Even ((∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j))) :=
      hheavy_even.add hlight_even
    rcases htot_even with ⟨a, ha⟩
    rcases hD_odd with ⟨b, hb⟩
    omega
  let P_Z : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ := A_odd + MvPolynomial.X (Sum.inr k) * A_even
  have hPZ_deg : HasWeightedDeg w_h D P_Z := by
    apply hasWeightedDeg_add hA_odd_deg
    have hmul := hasWeightedDeg_mul (hasWeightedDeg_X_inr w_h k) hA_even_deg
    have hD_pos : 1 ≤ D := by rcases hD_odd with ⟨b, hb⟩; omega
    exact hasWeightedDeg_mono hmul (by omega)
  let Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ :=
    MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) fromZ) P_Z
  refine ⟨Ptilde, hasWeightedDeg_bind1_light_linear fromZ hfromZ_deg hPZ_deg, ?_⟩
  intro x y
  let env : (Fin n_h ⊕ Fin n_l) → ℝ := Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))
  let envZ : (Fin n_h ⊕ Fin n_l) → ℝ := Sum.elim (fun i => boolToReal (x i)) (fun j => 1 - 2 * boolToReal (y j))
  have hbind_fromZ : MvPolynomial.eval env Ptilde = MvPolynomial.eval envZ P_Z := by
    unfold Ptilde
    rw [eval_bind1]
    have hfn : (fun s => MvPolynomial.eval env (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) fromZ s)) = envZ := by
      funext v
      cases v with
      | inl i => simp [env, envZ]
      | inr j => simp [env, envZ, fromZ, smul_eq_mul]
    rw [hfn]
  have heval_A : MvPolynomial.eval envZ A = boolToReal (F x y) := by
    unfold A
    rw [eval_bind1, ← hrep x y]
    have hfn : (fun s => MvPolynomial.eval envZ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) toZ s)) = env := by
      funext v
      cases v with
      | inl i => simp [env, envZ]
      | inr j => simp [env, envZ, toZ, smul_eq_mul]
    rw [hfn]
  have heval_B : MvPolynomial.eval envZ B = boolToReal (F x (fun b => !y b)) := by
    unfold B A
    rw [eval_bind1, eval_bind1, ← hrep x (fun b => !y b)]
    have hfn :
        (fun s => MvPolynomial.eval
          (fun t => MvPolynomial.eval envZ (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) negZ t))
          (Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) toZ s)) =
        Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (!y j)) := by
      funext v
      cases v with
      | inl i => simp [envZ]
      | inr j =>
        simp only [Sum.elim_inr, toZ, map_smul, map_sub, map_one, MvPolynomial.eval_X, smul_eq_mul,
          negZ, map_neg, envZ]
        cases hyj : y j <;> simp [hyj, boolToReal] <;> ring
    rw [hfn]
  rw [hbind_fromZ]
  simp only [P_Z, A_odd, A_even, MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_sub, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, heval_A, heval_B]
  simp only [envZ, Sum.elim_inr]
  cases hyk : y k
  · simp only [Ftilde, hyk, Bool.false_eq_true, ↓reduceIte]
    simp only [boolToReal, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Ftilde, hyk, ↓reduceIte]
    cases hfb : F x (fun b => !y b) <;> cases hfa : F x y <;> simp [hfb, hfa, boolToReal] <;> ring

/-! ### Part 2: NAE₃ Lifting & Forced Slice Endpoints for `D = 5, w = (2, 1^{11})` -/

/-- Classic 3-variable Not-All-Equal Boolean function: `NAE₃(x₀,x₁,x₂) = (x₀∨x₁∨x₂) ∧ ¬(x₀∧x₁∧x₂)`. -/
def nae3 (x0 x1 x2 : Bool) : Bool :=
  (x0 || x1 || x2) && !(x0 && x1 && x2)

/-- Lift a `12`-variable weighted Boolean function `F(b, y)` (`w = (2, 1^{11})`) to `14` variables via `b = NAE₃(x₀,x₁,x₂)`. -/
def naeLift (F : BooleanFun 12) : BooleanFun 14 :=
  fun x => F (Fin.cons (nae3 (x 0) (x 1) (x 2)) (fun j : Fin 11 => x (Fin.natAdd 3 j)))

private lemma boolToReal_nae3 (x0 x1 x2 : Bool) :
    boolToReal (nae3 x0 x1 x2) =
      boolToReal x0 + boolToReal x1 + boolToReal x2 -
      boolToReal x0 * boolToReal x1 - boolToReal x0 * boolToReal x2 - boolToReal x1 * boolToReal x2 := by
  cases x0 <;> cases x1 <;> cases x2 <;> simp [nae3, boolToReal] <;> norm_num

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [← neg_one_smul ℝ q]
    exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q
  exact le_trans (MvPolynomial.totalDegree_add p (-q)) (max_le (le_max_left _ _) (le_trans hneg (le_max_right _ _)))

private lemma nae3_poly_totalDegree_le_two :
    let gP : MvPolynomial (Fin 14) ℝ :=
      X 0 + X 1 + X 2 - X 0 * X 1 - X 0 * X 2 - X 1 * X 2
    gP.totalDegree ≤ 2 := by
  intro gP
  have hd0 : (X (0 : Fin 14) : MvPolynomial (Fin 14) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hd1 : (X (1 : Fin 14) : MvPolynomial (Fin 14) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hd2 : (X (2 : Fin 14) : MvPolynomial (Fin 14) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have h01 : ((X 0 : MvPolynomial (Fin 14) ℝ) * X 1).totalDegree ≤ 2 :=
    le_trans (totalDegree_mul _ _) (by omega)
  have h02 : ((X 0 : MvPolynomial (Fin 14) ℝ) * X 2).totalDegree ≤ 2 :=
    le_trans (totalDegree_mul _ _) (by omega)
  have h12 : ((X 1 : MvPolynomial (Fin 14) ℝ) * X 2).totalDegree ≤ 2 :=
    le_trans (totalDegree_mul _ _) (by omega)
  have ha1 : ((X 0 : MvPolynomial (Fin 14) ℝ) + X 1).totalDegree ≤ 2 :=
    le_trans (totalDegree_add _ _) (max_le (by omega) (by omega))
  have ha2 : ((X 0 : MvPolynomial (Fin 14) ℝ) + X 1 + X 2).totalDegree ≤ 2 :=
    le_trans (totalDegree_add _ _) (max_le ha1 (by omega))
  have hs1 : ((X 0 : MvPolynomial (Fin 14) ℝ) + X 1 + X 2 - X 0 * X 1).totalDegree ≤ 2 :=
    le_trans (totalDegree_sub_le _ _) (max_le ha2 h01)
  have hs2 : ((X 0 : MvPolynomial (Fin 14) ℝ) + X 1 + X 2 - X 0 * X 1 - X 0 * X 2).totalDegree ≤ 2 :=
    le_trans (totalDegree_sub_le _ _) (max_le hs1 h02)
  exact le_trans (totalDegree_sub_le _ _) (max_le hs2 h12)

private lemma totalDegree_finset_prod_le {ι σ : Type*} (s : Finset ι) (d : ι → ℕ)
    (f : ι → MvPolynomial σ ℝ) (hf : ∀ a ∈ s, (f a).totalDegree ≤ d a) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, d a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (totalDegree_mul _ _)
      (Nat.add_le_add (hf a (Finset.mem_insert_self a s)) (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))))

private lemma totalDegree_pow_le {σ : Type*} (p : MvPolynomial σ ℝ) (k d : ℕ)
    (hp : p.totalDegree ≤ d) : (p ^ k).totalDegree ≤ k * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (totalDegree_mul _ _) (Nat.add_le_add ih hp)

private lemma polyDegree_naeLift_le_5 (F : BooleanFun 12) (P : MvPolynomial (Fin 12) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i) ≤ 5)
    (hrep : ∀ x : Fin 12 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x)) :
    polyDegree (naeLift F) ≤ 5 := by
  let gP : MvPolynomial (Fin 14) ℝ := X 0 + X 1 + X 2 - X 0 * X 1 - X 0 * X 2 - X 1 * X 2
  let substFn : Fin 12 → MvPolynomial (Fin 14) ℝ :=
    fun i => if h : i.val = 0 then gP else X ⟨i.val + 2, by omega⟩
  let Q : MvPolynomial (Fin 14) ℝ := MvPolynomial.bind₁ substFn P
  have hQ_deg : Q.totalDegree ≤ 5 := by
    unfold Q
    rw [MvPolynomial.as_sum (p := P), map_sum]
    refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
    rw [Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    have hprod_deg :
        (∏ v ∈ m.support, MvPolynomial.bind₁ substFn (X v ^ m v)).totalDegree ≤
        ∑ v ∈ m.support, m v * (if v.val = 0 then 2 else 1) := by
      apply totalDegree_finset_prod_le
      intro v _
      rw [map_pow, MvPolynomial.bind₁_X_right]
      apply totalDegree_pow_le
      by_cases hv0 : v.val = 0
      · simp only [substFn, hv0, ↓reduceDIte, ↓reduceIte]; exact nae3_poly_totalDegree_le_two
      · simp only [substFn, hv0, ↓reduceDIte, ↓reduceIte, totalDegree_X, le_refl]
    refine le_trans hprod_deg ?_
    have hsum_eq : ∑ v ∈ m.support, m v * (if v.val = 0 then 2 else 1) =
        ∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i := by
      rw [← Finset.sum_subset (Finset.subset_univ m.support)]
      · apply Finset.sum_congr rfl; intro i _; ring
      · intro v _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
    rw [hsum_eq]; exact hwdeg m hm
  have hQ_rep : ∀ x : Fin 14 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) Q = boolToReal (naeLift F x) := by
    intro x
    unfold Q naeLift
    rw [eval_bind1, ← hrep]
    have hfn : (fun s => MvPolynomial.eval (fun i => boolToReal (x i)) (substFn s)) =
        (fun i : Fin 12 => boolToReal (Fin.cons (α := fun _ => Bool) (nae3 (x 0) (x 1) (x 2)) (fun j : Fin 11 => x (Fin.natAdd 3 j)) i)) := by
      funext i
      by_cases hi0 : i.val = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        simp only [substFn, Fin.val_zero, ↓reduceDIte, Fin.cons_zero, gP, map_sub, map_add, map_mul,
          MvPolynomial.eval_X]
        exact (boolToReal_nae3 (x 0) (x 1) (x 2)).symm
      · have hj_lt : i.val - 1 < 11 := by omega
        have hi_eq : i = Fin.succ ⟨i.val - 1, hj_lt⟩ := by ext; simp; omega
        rw [hi_eq, Fin.cons_succ]
        have hsucc0 : (Fin.succ (⟨i.val - 1, hj_lt⟩ : Fin 11)).val ≠ 0 := by simp
        simp only [substFn, hsucc0, ↓reduceDIte, MvPolynomial.eval_X]
        congr 1; congr 1; ext; simp [Fin.natAdd]; omega
    rw [hfn]
  exact Nat.sInf_le ⟨Q, hQ_rep, hQ_deg⟩

private lemma layer2_univ_card14 :
    (Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)).card = 91 := by
  have hbij : (Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)).card =
      ((Finset.univ : Finset (Fin 14)).powersetCard 2).card := by
    refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq
      rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
    · intro P hP
      refine ⟨indicator P, ?_, supportOf_indicator P⟩
      have hP2 := (Finset.mem_powersetCard.mp hP).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [supportOf] using (show (supportOf (indicator P)).card = 2 by rw [supportOf_indicator]; exact hP2)⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- **NAE₃ Lifting & Forced Slice Endpoints (`D = 5, w = (2, 1^{11})`)**. -/
theorem nae_lifting_forced_endpoints_proof
    (F : BooleanFun 12) (P : MvPolynomial (Fin 12) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i) ≤ 5)
    (hrep : ∀ x : Fin 12 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 12, F (fun j => decide (j = i)) = true) :
    polyDegree (naeLift F) ≤ 5 ∧
    naeLift F (fun _ => false) = false ∧
    (∀ j : Fin 14, naeLift F (fun m => decide (m = j)) = true) ∧
    (∀ i : Fin 11, F (Fin.cons true (fun j => decide (j = i))) = true) ∧
    F (Fin.cons false (fun _ => true)) = true ∧
    F (Fin.cons true (fun _ => true)) = false ∧
    (∃ k : Fin 11, F (Fin.cons false (fun j => decide (j ≠ k))) = false) := by
  have hdeg : polyDegree (naeLift F) ≤ 5 := polyDegree_naeLift_le_5 F P hwdeg hrep
  have hf0 : naeLift F (fun _ => false) = false := by
    have harg : Fin.cons (nae3 false false false) (fun _ : Fin 11 => false) = (fun _ : Fin 12 => false) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp [nae3]
    unfold naeLift; rw [harg]; exact hF0
  have hf1 : ∀ j : Fin 14, naeLift F (fun m => decide (m = j)) = true := by
    intro j
    unfold naeLift
    by_cases hj : j.val < 3
    · have hnae : nae3 (decide ((0 : Fin 14) = j)) (decide ((1 : Fin 14) = j)) (decide ((2 : Fin 14) = j)) = true := by
        fin_cases j <;> simp_all [nae3]
      have harg : Fin.cons true (fun l : Fin 11 => decide (Fin.natAdd 3 l = j)) =
          (fun m : Fin 12 => decide (m = 0)) := by
        funext m; refine Fin.cases ?_ ?_ m
        · simp
        · intro l; simp only [Fin.cons_succ, Fin.succ_ne_zero, decide_false]
          have hne : Fin.natAdd 3 l ≠ j := by intro heq; have := congrArg Fin.val heq; simp [Fin.natAdd] at this; omega
          simp [hne]
      rw [hnae, harg]; exact hF1 0
    · have hnae : nae3 (decide ((0 : Fin 14) = j)) (decide ((1 : Fin 14) = j)) (decide ((2 : Fin 14) = j)) = false := by
        have h0 : (0 : Fin 14) ≠ j := by intro heq; subst heq; omega
        have h1 : (1 : Fin 14) ≠ j := by intro heq; subst heq; omega
        have h2 : (2 : Fin 14) ≠ j := by intro heq; subst heq; omega
        simp [nae3, h0, h1, h2]
      let k : Fin 11 := ⟨j.val - 3, by omega⟩
      have harg : Fin.cons false (fun l : Fin 11 => decide (Fin.natAdd 3 l = j)) =
          (fun m : Fin 12 => decide (m = k.succ)) := by
        funext m; refine Fin.cases ?_ ?_ m
        · simp [Ne.symm (Fin.succ_ne_zero k)]
        · intro l; simp only [Fin.cons_succ]
          have hiff : Fin.natAdd 3 l = j ↔ l.succ = k.succ := by
            constructor
            · intro heq; have hv := congrArg Fin.val heq; simp [Fin.natAdd] at hv; ext; simp [k]; omega
            · intro heq; have hv := congrArg Fin.val heq; simp [k] at hv; ext; simp [Fin.natAdd]; omega
          simp [hiff]
      rw [hnae, harg]; exact hF1 k.succ
  have hantipode := forced_antipode_deg5_dim14_proof (naeLift F) hdeg hf0 hf1
  have hS2_S13 := antipodal_defect_sum_le_two_deg5_dim14_proof (naeLift F) hdeg hf0 hf1
  have hS13_le1 := layer13_le_one_deg5_dim14_proof (naeLift F) hdeg hf0 hf1
  have hF0_one : F (Fin.cons false (fun _ => true)) = true := by
    have : naeLift F (fun _ => true) = F (Fin.cons false (fun _ => true)) := by
      unfold naeLift; simp [nae3]
    rw [← this]; exact hantipode
  have hF1_unit : ∀ i : Fin 11, F (Fin.cons true (fun j => decide (j = i))) = true := by
    intro i
    by_contra hne
    have hfalse : F (Fin.cons true (fun j => decide (j = i))) = false := by
      cases h : F (Fin.cons true (fun j => decide (j = i))) <;> simp_all
    let j3 : Fin 14 := Fin.natAdd 3 i
    let p0 : Fin 14 → Bool := fun m => decide (m = 0 ∨ m = j3)
    let p1 : Fin 14 → Bool := fun m => decide (m = 1 ∨ m = j3)
    let p2 : Fin 14 → Bool := fun m => decide (m = 2 ∨ m = j3)
    have hp_val : ∀ a : Fin 3,
        naeLift F (fun m => decide (m = ⟨a.val, by omega⟩ ∨ m = j3)) = false := by
      intro a
      unfold naeLift
      have hj0 : (0 : Fin 14) ≠ j3 := by intro h; have := congrArg Fin.val h; simp [j3, Fin.natAdd] at this; omega
      have hj1 : (1 : Fin 14) ≠ j3 := by intro h; have := congrArg Fin.val h; simp [j3, Fin.natAdd] at this; omega
      have hj2 : (2 : Fin 14) ≠ j3 := by intro h; have := congrArg Fin.val h; simp [j3, Fin.natAdd] at this; omega
      have hnae : nae3 (decide ((0 : Fin 14) = ⟨a.val, by omega⟩ ∨ (0 : Fin 14) = j3))
          (decide ((1 : Fin 14) = ⟨a.val, by omega⟩ ∨ (1 : Fin 14) = j3))
          (decide ((2 : Fin 14) = ⟨a.val, by omega⟩ ∨ (2 : Fin 14) = j3)) = true := by
        fin_cases a <;> simp [nae3, hj0, hj1, hj2]
      have htail : (fun l : Fin 11 => decide (Fin.natAdd 3 l = ⟨a.val, by omega⟩ ∨ Fin.natAdd 3 l = j3)) =
          (fun l => decide (l = i)) := by
        funext l
        have hne_a : Fin.natAdd 3 l ≠ ⟨a.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
        have hiff : Fin.natAdd 3 l = j3 ↔ l = i := by
          constructor
          · intro h; have := congrArg Fin.val h; simp [j3, Fin.natAdd] at this; exact Fin.ext this
          · intro h; subst h; rfl
        simp [hne_a, hiff]
      rw [hnae, htail]; exact hfalse
    let bad3 : Finset (Fin 14 → Bool) := {p0, p1, p2}
    have hj0_ne : (0 : Fin 14) ≠ j3 := by intro h; have := congrArg Fin.val h; simp [j3, Fin.natAdd] at this; omega
    have hj1_ne : (1 : Fin 14) ≠ j3 := by intro h; have := congrArg Fin.val h; simp [j3, Fin.natAdd] at this; omega
    have h01 : p0 ≠ p1 := by intro h; have := congrFun h 0; simp [p0, p1, hj0_ne] at this
    have h02 : p0 ≠ p2 := by intro h; have := congrFun h 0; simp [p0, p2, hj0_ne] at this
    have h12 : p1 ≠ p2 := by intro h; have := congrFun h 1; simp [p1, p2, hj1_ne] at this
    have hbad_card : bad3.card = 3 := by simp [bad3, h01, h02, h12]
    have hwt2 : ∀ x ∈ bad3, (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ naeLift F x = false := by
      intro x hx
      simp only [bad3, Finset.mem_insert, Finset.mem_singleton] at hx
      have hw_pair : ∀ a : Fin 3,
          (Finset.univ.filter (fun m : Fin 14 => decide (m = ⟨a.val, by omega⟩ ∨ m = j3) = true)).card = 2 := by
        intro a
        have hne_aj : (⟨a.val, by omega⟩ : Fin 14) ≠ j3 := by
          intro h; have := congrArg Fin.val h; simp [j3, Fin.natAdd] at this; omega
        have hset : Finset.univ.filter (fun m : Fin 14 => decide (m = ⟨a.val, by omega⟩ ∨ m = j3) = true) =
            {⟨a.val, by omega⟩, j3} := by
          ext m; simp
        rw [hset, Finset.card_pair hne_aj]
      rcases hx with rfl | rfl | rfl
      · exact ⟨hw_pair 0, hp_val 0⟩
      · exact ⟨hw_pair 1, hp_val 1⟩
      · exact ⟨hw_pair 2, hp_val 2⟩
    let L2 := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)
    let L2T := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ naeLift F x = true)
    have hsub : bad3 ⊆ L2 \ L2T := by
      intro x hx
      obtain ⟨hw, hf⟩ := hwt2 x hx
      simp [L2, L2T, hw, hf]
    have hsub_true : L2T ⊆ L2 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
    have hdiff : (L2 \ L2T).card + L2T.card = L2.card := Finset.card_sdiff_add_card_eq_card hsub_true
    have hle := Finset.card_le_card hsub
    have hcard_all2 : L2.card = 91 := layer2_univ_card14
    have hS2_eq : layerTrueCard (naeLift F) 2 = L2T.card := rfl
    have hS2_ge89 : 89 ≤ layerTrueCard (naeLift F) 2 := by
      have : layerTrueCard (naeLift F) 2 = L2T.card := rfl
      have h89 : 89 + layerTrueCard (naeLift F) 13 ≤ layerTrueCard (naeLift F) 2 := hS2_S13
      omega
    omega
  have hF1_one : F (Fin.cons true (fun _ => true)) = false := by
    by_contra hne
    have htrue : F (Fin.cons true (fun _ => true)) = true := by
      cases h : F (Fin.cons true (fun _ => true)) <;> simp_all
    have hq_val : ∀ a : Fin 3, naeLift F (fun m => decide (m ≠ ⟨a.val, by omega⟩)) = true := by
      intro a
      unfold naeLift
      have hnae : nae3 (decide ((0 : Fin 14) ≠ ⟨a.val, by omega⟩))
          (decide ((1 : Fin 14) ≠ ⟨a.val, by omega⟩))
          (decide ((2 : Fin 14) ≠ ⟨a.val, by omega⟩)) = true := by
        fin_cases a <;> simp [nae3]
      have htail : (fun l : Fin 11 => decide (Fin.natAdd 3 l ≠ ⟨a.val, by omega⟩)) = (fun _ => true) := by
        funext l
        have hne_a : Fin.natAdd 3 l ≠ ⟨a.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
        simp [hne_a]
      rw [hnae, htail]; exact htrue
    have hS13_sum := layerTrueCard_thirteen_eq_sum (naeLift F)
    have hge3 : (3 : ℤ) ≤ ∑ i : Fin 14, boolToInt (naeLift F (fun m => decide (m ≠ i))) := by
      have hsub3 : ({0, 1, 2} : Finset (Fin 14)) ⊆ Finset.univ := Finset.subset_univ _
      have hnonneg : ∀ i : Fin 14, (0 : ℤ) ≤ boolToInt (naeLift F (fun m => decide (m ≠ i))) :=
        fun i => by cases naeLift F (fun m => decide (m ≠ i)) <;> simp [boolToInt]
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun i _ _ => hnonneg i)
      have h01 : (0 : Fin 14) ≠ 1 := by decide
      have h02 : (0 : Fin 14) ≠ 2 := by decide
      have h12 : (1 : Fin 14) ≠ 2 := by decide
      have hv0 : naeLift F (fun m => decide (m ≠ 0)) = true := hq_val 0
      have hv1 : naeLift F (fun m => decide (m ≠ 1)) = true := hq_val 1
      have hv2 : naeLift F (fun m => decide (m ≠ 2)) = true := hq_val 2
      have h3 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 14)), boolToInt (naeLift F (fun m => decide (m ≠ i))) = 3 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          hv0, hv1, hv2]
        norm_num [boolToInt]
      linarith
    have hle1_nat : layerTrueCard (naeLift F) 13 ≤ 1 := hS13_le1
    omega
  have hex_k : ∃ k : Fin 11, F (Fin.cons false (fun j => decide (j ≠ k))) = false := by
    by_contra hall
    push Not at hall
    have hall_true : ∀ k : Fin 11, F (Fin.cons false (fun j => decide (j ≠ k))) = true := by
      intro k; cases h : F (Fin.cons false (fun j => decide (j ≠ k)))
      · exact absurd h (hall k)
      · rfl
    have hS13_sum := layerTrueCard_thirteen_eq_sum (naeLift F)
    have hge11 : (11 : ℤ) ≤ ∑ i : Fin 14, boolToInt (naeLift F (fun m => decide (m ≠ i))) := by
      let S11 : Finset (Fin 14) := Finset.univ.filter (fun i : Fin 14 => 3 ≤ i.val)
      have hnonneg : ∀ i : Fin 14, (0 : ℤ) ≤ boolToInt (naeLift F (fun m => decide (m ≠ i))) :=
        fun i => by cases naeLift F (fun m => decide (m ≠ i)) <;> simp [boolToInt]
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S11) (fun i _ _ => hnonneg i)
      have hval1 : ∀ i ∈ S11, boolToInt (naeLift F (fun m => decide (m ≠ i))) = 1 := by
        intro i hi
        have hi3 : 3 ≤ i.val := (Finset.mem_filter.mp hi).2
        let k : Fin 11 := ⟨i.val - 3, by omega⟩
        have hnae : nae3 (decide ((0 : Fin 14) ≠ i)) (decide ((1 : Fin 14) ≠ i)) (decide ((2 : Fin 14) ≠ i)) = false := by
          have h0 : (0 : Fin 14) ≠ i := by intro h; subst h; omega
          have h1 : (1 : Fin 14) ≠ i := by intro h; subst h; omega
          have h2 : (2 : Fin 14) ≠ i := by intro h; subst h; omega
          simp [nae3, h0, h1, h2]
        have htail : (fun l : Fin 11 => decide (Fin.natAdd 3 l ≠ i)) = (fun l => decide (l ≠ k)) := by
          funext l
          have hiff : Fin.natAdd 3 l ≠ i ↔ l ≠ k := by
            constructor
            · intro hne heq; apply hne; have hv := congrArg Fin.val heq; simp [k] at hv; ext; simp [Fin.natAdd]; omega
            · intro hne heq; apply hne; have hv := congrArg Fin.val heq; simp [Fin.natAdd] at hv; ext; simp [k]; omega
          simp [hiff]
        have hf_t : naeLift F (fun m => decide (m ≠ i)) = true := by
          unfold naeLift; rw [hnae, htail]; exact hall_true k
        rw [hf_t]; rfl
      have hsum11 : ∑ i ∈ S11, boolToInt (naeLift F (fun m => decide (m ≠ i))) = (S11.card : ℤ) := by
        calc ∑ i ∈ S11, boolToInt (naeLift F (fun m => decide (m ≠ i)))
            = ∑ _i ∈ S11, (1 : ℤ) := Finset.sum_congr rfl hval1
          _ = (S11.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum11] at hle_sum
      have hcard11 : S11.card = 11 := by decide
      rw [hcard11] at hle_sum
      exact_mod_cast hle_sum
    have hle1_nat : layerTrueCard (naeLift F) 13 ≤ 1 := hS13_le1
    omega
  exact ⟨hdeg, hf0, hf1, hF1_unit, hF0_one, hF1_one, hex_k⟩

/-! ### Part 3: Triple-Replication Spectral Rigidity for Light-Self-Dual `D = 5, w = (2, 1^{11})` -/

/-- Exact integer difference `Δ(y) = F₁(y) - F₀(y) ∈ {-1, 0, 1}` on `11` light variables. -/
def sliceDelta (F : BooleanFun 12) (y : Fin 11 → Bool) : ℤ :=
  boolToInt (F (Fin.cons true y)) - boolToInt (F (Fin.cons false y))

/-- Exact scaled Walsh–Fourier coefficient `u_T = 8 * Δ̂(T) = (∑_y Δ(y) χ_T(y)) / 256` on `Fin 11`. -/
def uCoeff11 (F : BooleanFun 12) (T : Finset (Fin 11)) : ℤ :=
  (∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y) / 256

private def embed3 : Fin 3 ↪ Fin 14 :=
  ⟨fun a => ⟨a.val, by omega⟩, fun a b h => by apply Fin.ext; simpa using congrArg Fin.val h⟩

/-- Shift a subset `T ⊆ Fin 11` to light coordinates `{3..13} ⊆ Fin 14`. -/
def shift3 (T : Finset (Fin 11)) : Finset (Fin 14) :=
  T.image (Fin.natAdd 3)

private lemma natAdd3_inj : Function.Injective (Fin.natAdd (n := 3) (m := 11)) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp [Fin.natAdd] at hv
  exact Fin.ext hv

private lemma shift3_card (T : Finset (Fin 11)) : (shift3 T).card = T.card :=
  Finset.card_image_of_injective T natAdd3_inj

private lemma zero_not_mem_shift3 (T : Finset (Fin 11)) : (0 : Fin 14) ∉ shift3 T := by
  simp only [shift3, Finset.mem_image, not_exists, not_and]
  intro j _ h; have := congrArg Fin.val h; simp [Fin.natAdd] at this

private lemma one_not_mem_shift3 (T : Finset (Fin 11)) : (1 : Fin 14) ∉ shift3 T := by
  simp only [shift3, Finset.mem_image, not_exists, not_and]
  intro j _ h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega

private lemma two_not_mem_shift3 (T : Finset (Fin 11)) : (2 : Fin 14) ∉ shift3 T := by
  simp only [shift3, Finset.mem_image, not_exists, not_and]
  intro j _ h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega

private lemma hInt_naeLift_eq (F : BooleanFun 12) (x0 x1 x2 : Bool) (y : Fin 11 → Bool) :
    let x : Fin 14 → Bool := fun m =>
      if h0 : m.val = 0 then x0
      else if h1 : m.val = 1 then x1
      else if h2 : m.val = 2 then x2
      else y ⟨m.val - 3, by omega⟩
    hInt (naeLift F) x =
      hInt (fun y' => F (Fin.cons false y')) y -
        2 * boolToInt (nae3 x0 x1 x2) * sliceDelta F y := by
  intro x
  have hx : naeLift F x = F (Fin.cons (nae3 x0 x1 x2) y) := by
    unfold naeLift
    have htail : (fun j : Fin 11 => x (Fin.natAdd 3 j)) = y := by
      funext j; simp only [x]
      have h0 : (Fin.natAdd 3 j).val ≠ 0 := by simp [Fin.natAdd]
      have h1 : (Fin.natAdd 3 j).val ≠ 1 := by simp [Fin.natAdd]; omega
      have h2 : (Fin.natAdd 3 j).val ≠ 2 := by simp [Fin.natAdd]; omega
      simp only [h0, h1, h2, ↓reduceDIte]
      congr 1; ext; simp [Fin.natAdd]
    have h0 : x 0 = x0 := rfl
    have h1 : x 1 = x1 := rfl
    have h2 : x 2 = x2 := rfl
    rw [h0, h1, h2, htail]
  rw [hInt, hx]
  cases hnae : nae3 x0 x1 x2 <;> cases h1 : F (Fin.cons true y) <;> cases h2 : F (Fin.cons false y) <;>
    simp [hnae, h1, h2, hInt, sliceDelta, boolToInt] <;> ring

private lemma sum_naeLift_walsh_split (F : BooleanFun 12) (A : Finset (Fin 3)) (T : Finset (Fin 11)) :
    let S : Finset (Fin 14) := A.map embed3 ∪ shift3 T
    ∑ x : Fin 14 → Bool, hInt (naeLift F) x * walshSign S x =
      (∑ x3 : Fin 3 → Bool, walshSign A x3) *
        (∑ y : Fin 11 → Bool, hInt (fun y' => F (Fin.cons false y')) y * walshSign T y) -
      (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign A x3) *
        (∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y) := by
  intro S
  let to14 : (Fin 3 → Bool) × (Fin 11 → Bool) → (Fin 14 → Bool) := fun p m =>
    if h0 : m.val = 0 then p.1 0
    else if h1 : m.val = 1 then p.1 1
    else if h2 : m.val = 2 then p.1 2
    else p.2 ⟨m.val - 3, by omega⟩
  have hbij : ∑ x : Fin 14 → Bool, hInt (naeLift F) x * walshSign S x =
      ∑ p : (Fin 3 → Bool) × (Fin 11 → Bool),
        hInt (naeLift F) (to14 p) * walshSign S (to14 p) := by
    refine (Fintype.sum_equiv
      { toFun := to14
        invFun := fun x => (fun a : Fin 3 => x (embed3 a), fun j : Fin 11 => x (Fin.natAdd 3 j))
        left_inv := by
          rintro ⟨x3, y⟩; ext a
          · fin_cases a <;> rfl
          · simp only [to14]
            have h0 : (Fin.natAdd 3 a).val ≠ 0 := by simp [Fin.natAdd]
            have h1 : (Fin.natAdd 3 a).val ≠ 1 := by simp [Fin.natAdd]; omega
            have h2 : (Fin.natAdd 3 a).val ≠ 2 := by simp [Fin.natAdd]; omega
            simp only [h0, h1, h2, ↓reduceDIte]
            congr 1; ext; simp [Fin.natAdd]
        right_inv := by
          intro x; funext m
          by_cases hm0 : m.val = 0
          · have : m = 0 := Fin.ext hm0; subst this; rfl
          · by_cases hm1 : m.val = 1
            · have : m = 1 := Fin.ext hm1; subst this; rfl
            · by_cases hm2 : m.val = 2
              · have : m = 2 := Fin.ext hm2; subst this; rfl
              · simp only [to14, hm0, hm1, hm2, ↓reduceDIte]
                congr 1; ext; simp [Fin.natAdd]; omega } _ _ (fun _ => rfl)).symm
  have hwalsh_split : ∀ p : (Fin 3 → Bool) × (Fin 11 → Bool),
      walshSign S (to14 p) = walshSign A p.1 * walshSign T p.2 := by
    rintro ⟨x3, y⟩
    have hdisj : Disjoint (A.map embed3) (shift3 T) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rcases Finset.mem_map.mp hm1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hm2 with ⟨j, _, hEq⟩
      have ha : (embed3 a).val = a.val := rfl
      have hj : (Fin.natAdd 3 j).val = 3 + j.val := rfl
      have hv := congrArg Fin.val hEq
      omega
    unfold walshSign
    rw [Finset.prod_union hdisj, Finset.prod_map, shift3, Finset.prod_image (fun a _ b _ h => natAdd3_inj h)]
    congr 1
    · apply Finset.prod_congr rfl; intro a _
      fin_cases a <;> rfl
    · apply Finset.prod_congr rfl; intro j _
      simp only [to14]
      have h0 : (Fin.natAdd 3 j).val ≠ 0 := by simp [Fin.natAdd]
      have h1 : (Fin.natAdd 3 j).val ≠ 1 := by simp [Fin.natAdd]; omega
      have h2 : (Fin.natAdd 3 j).val ≠ 2 := by simp [Fin.natAdd]; omega
      simp only [h0, h1, h2, ↓reduceDIte]
      have hjj : (⟨(Fin.natAdd 3 j).val - 3, by omega⟩ : Fin 11) = j := by ext; simp [Fin.natAdd]
      rw [hjj]
  rw [hbij, Fintype.sum_prod_type]
  have hpoint : ∀ x3 : Fin 3 → Bool, ∀ y : Fin 11 → Bool,
      hInt (naeLift F) (to14 (x3, y)) * walshSign S (to14 (x3, y)) =
        walshSign A x3 * (hInt (fun y' => F (Fin.cons false y')) y * walshSign T y) -
        (2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign A x3) * (sliceDelta F y * walshSign T y) := by
    intro x3 y
    rw [hwalsh_split (x3, y), hInt_naeLift_eq F (x3 0) (x3 1) (x3 2) y]
    ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma nae3_walsh_sums :
    (∑ x3 : Fin 3 → Bool, walshSign ({0} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, walshSign ({1} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, walshSign ({2} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign ({0} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign ({1} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign ({2} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, walshSign ({0, 1} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, walshSign ({0, 2} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, walshSign ({1, 2} : Finset (Fin 3)) x3 = 0) ∧
    (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign ({0, 1} : Finset (Fin 3)) x3 = -4) ∧
    (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign ({0, 2} : Finset (Fin 3)) x3 = -4) ∧
    (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign ({1, 2} : Finset (Fin 3)) x3 = -4) := by
  decide

private lemma sum_zCoeff_eq_1024_mul (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) (S : Finset (Fin 14))
    (hS : S.card ≤ 5) :
    ∑ x : Fin 14 → Bool, hInt f x * walshSign S x = 1024 * zCoeff f S := by
  have hexp : ∑ x : Fin 14 → Bool, 16 * hInt f x * walshSign S x = 16384 * zCoeff f S := by
    calc ∑ x : Fin 14 → Bool, 16 * hInt f x * walshSign S x
        = ∑ x : Fin 14 → Bool, (∑ T ∈ subsetsLe5, zCoeff f T * walshSign T x) * walshSign S x := by
          apply Finset.sum_congr rfl; intro x _; rw [walsh_expansion_deg5_dim14 f hdeg x]
      _ = ∑ T ∈ subsetsLe5, zCoeff f T * (∑ x : Fin 14 → Bool, walshSign T x * walshSign S x) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro T _; rw [← Finset.mul_sum]
      _ = ∑ T ∈ subsetsLe5, zCoeff f T * (if T = S then (16384 : ℤ) else 0) := by
          apply Finset.sum_congr rfl; intro T _
          have horth : ∑ x : Fin 14 → Bool, walshSign T x * walshSign S x = if T = S then (16384 : ℤ) else 0 := by
            have := sum_walshSign_mul T S
            norm_num at this
            exact this
          rw [horth]
      _ = 16384 * zCoeff f S := by
          rw [Finset.sum_eq_single S]
          · simp [mul_comm]
          · intro T _ hne; simp [hne]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩) hnot
  have h16 : 16 * (∑ x : Fin 14 → Bool, hInt f x * walshSign S x) = 16384 * zCoeff f S := by
    rw [Finset.mul_sum]
    simpa [mul_assoc] using hexp
  omega

private lemma z_sub1_sub2_nn (z : ℤ) : 0 ≤ (z - 1) * (z - 2) := by
  rcases le_or_gt z 1 with h | h
  · nlinarith
  · have : 2 ≤ z := by omega
    nlinarith

private lemma z_add1_nn (z : ℤ) : 0 ≤ z * (z + 1) := by
  rcases le_or_gt z (-1) with h | h
  · nlinarith
  · have : 0 ≤ z := by omega
    nlinarith

private lemma z_sub1_nn (z : ℤ) : 0 ≤ z * (z - 1) := by
  rcases le_or_gt z 0 with h | h
  · nlinarith
  · have : 1 ≤ z := by omega
    nlinarith

/-- **Triple-Replication Spectral Rigidity for `D = 5, w = (2, 1^{11})`** -/
theorem nae_triple_replication_spectral_rigidity_proof
    (F : BooleanFun 12) (P : MvPolynomial (Fin 12) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i) ≤ 5)
    (hrep : ∀ x : Fin 12 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 12, F (fun j => decide (j = i)) = true)
    (hsd : ∀ (b : Bool) (y : Fin 11 → Bool), F (Fin.cons b (fun j => !y j)) = !(F (Fin.cons b y))) :
    let f := naeLift F
    let S1 : Finset (Finset (Fin 11)) := (Finset.univ : Finset (Finset (Fin 11))).filter (fun T => T.card = 1)
    let S3 : Finset (Finset (Fin 11)) := (Finset.univ : Finset (Finset (Fin 11))).filter (fun T => T.card = 3)
    let U1 : ℤ := ∑ T ∈ S1, uCoeff11 F T
    let U3 : ℤ := ∑ T ∈ S3, uCoeff11 F T
    let E_delta : ℤ := (∑ T ∈ S1, (uCoeff11 F T) ^ 2) + (∑ T ∈ S3, (uCoeff11 F T) ^ 2)
    let R_delta : ℤ :=
      (∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1)) +
      (∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1))
    zCoeff f {0} = 0 ∧ zCoeff f {1} = 0 ∧ zCoeff f {2} = 0 ∧
    (∀ T : Finset (Fin 11), T.card = 1 ∨ T.card = 3 →
      zCoeff f ({0, 1} ∪ shift3 T) = uCoeff11 F T ∧
      zCoeff f ({0, 2} ∪ shift3 T) = uCoeff11 F T ∧
      zCoeff f ({1, 2} ∪ shift3 T) = uCoeff11 F T) ∧
    U1 = -10 ∧ U3 = 18 ∧ E_delta = 28 + R_delta ∧
    6 + 3 * R_delta ≤ spectralSlack f ∧
    90 ≤ layerTrueCard f 2 ∧
    (layerTrueCard f 2 = 90 → R_delta ≤ 2 ∧ E_delta ≤ 30) ∧
    (layerTrueCard f 2 = 91 → R_delta ≤ 6 ∧ E_delta ≤ 34) := by
  intro f S1 S3 U1 U3 E_delta R_delta
  obtain ⟨hdeg, hf0, hf1, hF1_unit, hF0_one, hF1_one, _⟩ :=
    nae_lifting_forced_endpoints_proof F P hwdeg hrep hF0 hF1
  have hns := nae3_walsh_sums
  have hmap0 : ({0} : Finset (Fin 3)).map embed3 = ({0} : Finset (Fin 14)) := by decide
  have hmap1 : ({1} : Finset (Fin 3)).map embed3 = ({1} : Finset (Fin 14)) := by decide
  have hmap2 : ({2} : Finset (Fin 3)).map embed3 = ({2} : Finset (Fin 14)) := by decide
  have hmap01 : ({0, 1} : Finset (Fin 3)).map embed3 = ({0, 1} : Finset (Fin 14)) := by decide
  have hmap02 : ({0, 2} : Finset (Fin 3)).map embed3 = ({0, 2} : Finset (Fin 14)) := by decide
  have hmap12 : ({1, 2} : Finset (Fin 3)).map embed3 = ({1, 2} : Finset (Fin 14)) := by decide
  have hshift_empty : shift3 (∅ : Finset (Fin 11)) = ∅ := by simp [shift3]
  have hz0 : zCoeff f {0} = 0 := by
    have h1 := sum_zCoeff_eq_1024_mul f hdeg {0} (by decide)
    have h2 := sum_naeLift_walsh_split F {0} ∅
    rw [hmap0, hshift_empty, Finset.union_empty, hns.1, hns.2.2.2.1] at h2
    simp only [zero_mul, sub_self] at h2
    change ∑ x : Fin 14 → Bool, hInt f x * walshSign {0} x = 0 at h2
    omega
  have hz1 : zCoeff f {1} = 0 := by
    have h1 := sum_zCoeff_eq_1024_mul f hdeg {1} (by decide)
    have h2 := sum_naeLift_walsh_split F {1} ∅
    rw [hmap1, hshift_empty, Finset.union_empty, hns.2.1, hns.2.2.2.2.1] at h2
    simp only [zero_mul, sub_self] at h2
    change ∑ x : Fin 14 → Bool, hInt f x * walshSign {1} x = 0 at h2
    omega
  have hz2 : zCoeff f {2} = 0 := by
    have h1 := sum_zCoeff_eq_1024_mul f hdeg {2} (by decide)
    have h2 := sum_naeLift_walsh_split F {2} ∅
    rw [hmap2, hshift_empty, Finset.union_empty, hns.2.2.1, hns.2.2.2.2.2.1] at h2
    simp only [zero_mul, sub_self] at h2
    change ∑ x : Fin 14 → Bool, hInt f x * walshSign {2} x = 0 at h2
    omega
  have hrep_pair : ∀ (A : Finset (Fin 3)) (A14 : Finset (Fin 14)),
      A.map embed3 = A14 → A.card = 2 →
      (∑ x3 : Fin 3 → Bool, walshSign A x3 = 0) →
      (∑ x3 : Fin 3 → Bool, 2 * boolToInt (nae3 (x3 0) (x3 1) (x3 2)) * walshSign A x3 = -4) →
      ∀ T : Finset (Fin 11), T.card ≤ 3 →
        zCoeff f (A14 ∪ shift3 T) = uCoeff11 F T ∧
        256 * zCoeff f (A14 ∪ shift3 T) = ∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y := by
    intro A A14 hA14 hAc hA0 hA4 T hT
    have hcard : (A14 ∪ shift3 T).card ≤ 5 := by
      calc (A14 ∪ shift3 T).card ≤ A14.card + (shift3 T).card := Finset.card_union_le _ _
        _ = A.card + T.card := by rw [← hA14, Finset.card_map, shift3_card]
        _ ≤ 5 := by omega
    have h1 := sum_zCoeff_eq_1024_mul f hdeg (A14 ∪ shift3 T) hcard
    have h2 := sum_naeLift_walsh_split F A T
    rw [hA14, hA0, hA4] at h2
    simp only [zero_mul, zero_sub, neg_mul, neg_neg] at h2
    change ∑ x : Fin 14 → Bool, hInt f x * walshSign (A14 ∪ shift3 T) x =
      4 * ∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y at h2
    have heq256 : 256 * zCoeff f (A14 ∪ shift3 T) = ∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y := by omega
    refine ⟨?_, heq256⟩
    unfold uCoeff11; rw [← heq256, Int.mul_ediv_cancel_left _ (by decide)]
  have hrep01 := hrep_pair {0, 1} {0, 1} hmap01 (by decide) hns.2.2.2.2.2.2.1 hns.2.2.2.2.2.2.2.2.2.1
  have hrep02 := hrep_pair {0, 2} {0, 2} hmap02 (by decide) hns.2.2.2.2.2.2.2.1 hns.2.2.2.2.2.2.2.2.2.2.1
  have hrep12 := hrep_pair {1, 2} {1, 2} hmap12 (by decide) hns.2.2.2.2.2.2.2.2.1 hns.2.2.2.2.2.2.2.2.2.2.2
  have htriple : ∀ T : Finset (Fin 11), T.card = 1 ∨ T.card = 3 →
      zCoeff f ({0, 1} ∪ shift3 T) = uCoeff11 F T ∧
      zCoeff f ({0, 2} ∪ shift3 T) = uCoeff11 F T ∧
      zCoeff f ({1, 2} ∪ shift3 T) = uCoeff11 F T := by
    intro T hT
    have hle : T.card ≤ 3 := by omega
    exact ⟨(hrep01 T hle).1, (hrep02 T hle).1, (hrep12 T hle).1⟩
  have hf_sd : ∀ x : Fin 14 → Bool, f (fun m => !x m) = !(f x) := by
    intro x
    have hnae_inv : ∀ a b c : Bool, nae3 (!a) (!b) (!c) = nae3 a b c := by decide
    unfold f naeLift
    rw [hnae_inv]
    exact hsd (nae3 (x 0) (x 1) (x 2)) (fun j : Fin 11 => x (Fin.natAdd 3 j))
  have hS13_0 : layerTrueCard f 13 = 0 := by
    have hsum := layerTrueCard_thirteen_eq_sum f
    have hzero_i : ∀ i : Fin 14, f (fun m => decide (m ≠ i)) = false := by
      intro i
      have hcomp : (fun m : Fin 14 => decide (m ≠ i)) = (fun m => !decide (m = i)) := by
        funext m; by_cases h : m = i <;> simp [h]
      rw [hcomp, hf_sd]
      rw [show f (fun m => decide (m = i)) = true from hf1 i]
      rfl
    have hsum0 : ∑ i : Fin 14, boolToInt (f (fun m => decide (m ≠ i))) = 0 := by
      apply Finset.sum_eq_zero; intro i _; rw [hzero_i i]; rfl
    omega
  let boolNotEquiv : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
  have ha0 : zCoeff f ∅ = 0 := by
    have h1 := sum_zCoeff_eq_1024_mul f hdeg ∅ (by decide)
    have hsum0 : ∑ x : Fin 14 → Bool, hInt f x * walshSign (∅ : Finset (Fin 14)) x = 0 := by
      have hinv : ∑ x : Fin 14 → Bool, hInt f x = ∑ x : Fin 14 → Bool, hInt f (fun m => !x m) :=
        (Fintype.sum_equiv (Equiv.piCongrRight (fun _ => boolNotEquiv)) _ _ (fun _ => rfl)).symm
      have hneg : ∀ x : Fin 14 → Bool, hInt f (fun m => !x m) = -hInt f x := by
        intro x; unfold hInt; rw [hf_sd x]; cases f x <;> simp [boolToInt]
      simp_rw [walshSign_empty, mul_one]
      simp_rw [hneg, Finset.sum_neg_distrib] at hinv
      linarith
    linarith
  have hDelta_odd : ∀ y : Fin 11 → Bool, sliceDelta F (fun j => !y j) = -sliceDelta F y := by
    intro y; unfold sliceDelta; rw [hsd true y, hsd false y]
    cases F (Fin.cons true y) <;> cases F (Fin.cons false y) <;> simp [boolToInt]
  have hDelta_walsh_zero_gt3 : ∀ T : Finset (Fin 11), 3 < T.card →
      ∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y = 0 := by
    intro T hT
    have hcard_gt5 : 5 < (({0, 1} : Finset (Fin 14)) ∪ shift3 T).card := by
      have hdisj : Disjoint ({0, 1} : Finset (Fin 14)) (shift3 T) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        rcases hm1 with rfl | rfl
        · exact zero_not_mem_shift3 T hm2
        · exact one_not_mem_shift3 T hm2
      rw [Finset.card_union_of_disjoint hdisj, shift3_card]
      have h2 : ({0, 1} : Finset (Fin 14)).card = 2 := by decide
      omega
    have hzf0 : ∑ x : Fin 14 → Bool, hInt f x * walshSign (({0, 1} : Finset (Fin 14)) ∪ shift3 T) x = 0 := by
      have hexp : ∑ x : Fin 14 → Bool, 16 * hInt f x * walshSign (({0, 1} : Finset (Fin 14)) ∪ shift3 T) x = 0 := by
        calc ∑ x : Fin 14 → Bool, 16 * hInt f x * walshSign (({0, 1} : Finset (Fin 14)) ∪ shift3 T) x
            = ∑ x : Fin 14 → Bool, (∑ S ∈ subsetsLe5, zCoeff f S * walshSign S x) *
                walshSign (({0, 1} : Finset (Fin 14)) ∪ shift3 T) x := by
              apply Finset.sum_congr rfl; intro x _; rw [walsh_expansion_deg5_dim14 f hdeg x]
          _ = ∑ S ∈ subsetsLe5, zCoeff f S *
                (∑ x : Fin 14 → Bool, walshSign S x * walshSign (({0, 1} : Finset (Fin 14)) ∪ shift3 T) x) := by
              simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro S _; rw [← Finset.mul_sum]
          _ = 0 := by
              apply Finset.sum_eq_zero; intro S hS
              have hSle5 : S.card ≤ 5 := (Finset.mem_filter.mp hS).2
              have hne : S ≠ ({0, 1} : Finset (Fin 14)) ∪ shift3 T := by intro heq; subst heq; omega
              have horth := sum_walshSign_mul S (({0, 1} : Finset (Fin 14)) ∪ shift3 T)
              rw [if_neg hne] at horth
              rw [horth, mul_zero]
      have h16 : 16 * (∑ x : Fin 14 → Bool, hInt f x * walshSign (({0, 1} : Finset (Fin 14)) ∪ shift3 T) x) = 0 := by
        rw [Finset.mul_sum]; simpa [mul_assoc] using hexp
      omega
    have hsplit := sum_naeLift_walsh_split F {0, 1} T
    rw [hmap01, hns.2.2.2.2.2.2.1, hns.2.2.2.2.2.2.2.2.2.1] at hsplit
    simp only [zero_mul, zero_sub, neg_mul, neg_neg] at hsplit
    have hzf0' : ∑ x : Fin 14 → Bool, hInt (naeLift F) x * walshSign (({0, 1} : Finset (Fin 14)) ∪ shift3 T) x = 0 := hzf0
    linarith
  have hDelta_walsh_zero_even : ∀ T : Finset (Fin 11), Even T.card →
      ∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y = 0 := by
    intro T hTeven
    have hinv : ∑ y : Fin 11 → Bool, sliceDelta F y * walshSign T y =
        ∑ y : Fin 11 → Bool, sliceDelta F (fun j => !y j) * walshSign T (fun j => !y j) :=
      (Fintype.sum_equiv (Equiv.piCongrRight (fun _ => boolNotEquiv)) _ _ (fun _ => rfl)).symm
    have hw_inv : ∀ y : Fin 11 → Bool, walshSign T (fun j => !y j) = walshSign T y := by
      intro y
      have : walshSign T (fun j => !y j) = (-1 : ℤ) ^ T.card * walshSign T y := by
        unfold walshSign
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _; cases hyi : y i <;> simp [hyi]
      rw [this, Even.neg_one_pow hTeven, one_mul]
    simp_rw [hDelta_odd, hw_inv, neg_mul, Finset.sum_neg_distrib] at hinv
    linarith
  have hDelta_inv : ∀ y : Fin 11 → Bool,
      8 * sliceDelta F y = (∑ T ∈ S1, uCoeff11 F T * walshSign T y) + (∑ T ∈ S3, uCoeff11 F T * walshSign T y) := by
    intro y
    have h2048 : 2048 * sliceDelta F y =
        ∑ T : Finset (Fin 11), (∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z) * walshSign T y := by
      symm
      calc ∑ T : Finset (Fin 11), (∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z) * walshSign T y
          = ∑ z : Fin 11 → Bool, sliceDelta F z * (∑ T : Finset (Fin 11), walshSign T z * walshSign T y) := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _; rw [← Finset.mul_sum]
        _ = ∑ z : Fin 11 → Bool, sliceDelta F z * (if z = y then (2048 : ℤ) else 0) := by
            apply Finset.sum_congr rfl; intro z _
            have hcol : ∑ T : Finset (Fin 11), walshSign T z * walshSign T y = if z = y then (2048 : ℤ) else 0 := by
              have hprod : ∑ T : Finset (Fin 11), walshSign T z * walshSign T y =
                  ∏ i : Fin 11, ((if z i then (-1 : ℤ) else 1) * (if y i then (-1 : ℤ) else 1) + (1 : ℤ)) := by
                rw [Fintype.prod_add]
                apply Finset.sum_congr rfl; intro T _
                simp only [walshSign, ← Finset.prod_mul_distrib, Finset.prod_const_one, mul_one]
              rw [hprod]
              by_cases hzy : z = y
              · subst hzy
                have h2 : ∀ i : Fin 11, ((if z i then (-1 : ℤ) else 1) * (if z i then (-1 : ℤ) else 1) + (1 : ℤ)) = 2 :=
                  fun i => by cases z i <;> norm_num
                simp_rw [h2]
                decide
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hzy)]
                obtain ⟨i0, hi0⟩ : ∃ i : Fin 11, z i ≠ y i := by
                  by_contra hall; push Not at hall; exact hzy (funext hall)
                apply Finset.prod_eq_zero (Finset.mem_univ i0)
                cases hz : z i0 <;> cases hy : y i0 <;> simp_all
            rw [hcol]
        _ = 2048 * sliceDelta F y := by
            rw [Finset.sum_eq_single y]
            · simp [mul_comm]
            · intro z _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ y) h
    have hdisj13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro T h1 h3
      have c1 := (Finset.mem_filter.mp h1).2
      have c3 := (Finset.mem_filter.mp h3).2; omega
    have hsub13 : ∑ T : Finset (Fin 11), (∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z) * walshSign T y =
        ∑ T ∈ S1 ∪ S3, (∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z) * walshSign T y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro T _ hnot
      have hne1 : T.card ≠ 1 := fun h => hnot (Finset.mem_union_left S3 (Finset.mem_filter.mpr ⟨Finset.mem_univ T, h⟩))
      have hne3 : T.card ≠ 3 := fun h => hnot (Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ T, h⟩))
      by_cases hgt : 3 < T.card
      · rw [hDelta_walsh_zero_gt3 T hgt, zero_mul]
      · have hev : Even T.card := by
          have : T.card = 0 ∨ T.card = 2 := by omega
          rcases this with h | h <;> simp [h]
        rw [hDelta_walsh_zero_even T hev, zero_mul]
    rw [hsub13, Finset.sum_union hdisj13] at h2048
    have hdiv1 : ∀ T ∈ S1, ∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z = 256 * uCoeff11 F T := by
      intro T hT
      have hle : T.card ≤ 3 := by have := (Finset.mem_filter.mp hT).2; omega
      have h := hrep01 T hle
      rw [← h.2, h.1]
    have hdiv3 : ∀ T ∈ S3, ∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z = 256 * uCoeff11 F T := by
      intro T hT
      have hle : T.card ≤ 3 := by have := (Finset.mem_filter.mp hT).2; omega
      have h := hrep01 T hle
      rw [← h.2, h.1]
    have hsum1 : ∑ T ∈ S1, (∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z) * walshSign T y =
        256 * ∑ T ∈ S1, uCoeff11 F T * walshSign T y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro T hT; rw [hdiv1 T hT]; ring
    have hsum3 : ∑ T ∈ S3, (∑ z : Fin 11 → Bool, sliceDelta F z * walshSign T z) * walshSign T y =
        256 * ∑ T ∈ S3, uCoeff11 F T * walshSign T y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro T hT; rw [hdiv3 T hT]; ring
    rw [hsum1, hsum3] at h2048
    omega
  have hU1_add_U3 : U1 + U3 = 8 := by
    have h0 := hDelta_inv (fun _ => false)
    have hD0 : sliceDelta F (fun _ => false) = 1 := by
      unfold sliceDelta
      have hf0_c : F (Fin.cons false (fun _ => false)) = false := by
        have harg : Fin.cons false (fun _ : Fin 11 => false) = (fun _ : Fin 12 => false) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [harg]; exact hF0
      have hf1_c : F (Fin.cons true (fun _ => false)) = true := by
        have harg : Fin.cons true (fun _ : Fin 11 => false) = (fun i : Fin 12 => decide (i = 0)) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.succ_ne_zero]
        rw [harg]; exact hF1 0
      simp [hf0_c, hf1_c, boolToInt]
    have hw0 : ∀ T : Finset (Fin 11), walshSign T (fun _ => false) = 1 := by
      intro T; simp [walshSign]
    simp_rw [hD0, hw0, mul_one] at h0
    linarith
  have hU1_add_3U3 : U1 + 3 * U3 = 44 := by
    have hunit : ∀ i : Fin 11, sliceDelta F (fun j => decide (j = i)) = 0 := by
      intro i
      unfold sliceDelta
      have hf0_u : F (Fin.cons false (fun j => decide (j = i))) = true := by
        have harg : Fin.cons false (fun j : Fin 11 => decide (j = i)) = (fun m : Fin 12 => decide (m = i.succ)) := by
          funext m; refine Fin.cases ?_ ?_ m
          · simp [Ne.symm (Fin.succ_ne_zero i)]
          · intro j; simp [Fin.succ_inj]
        rw [harg]; exact hF1 i.succ
      simp [hf0_u, hF1_unit i, boolToInt]
    have hdiff : ∀ i : Fin 11,
        (∑ T ∈ S1, uCoeff11 F T * (1 - walshSign T (fun j => decide (j = i)))) +
        (∑ T ∈ S3, uCoeff11 F T * (1 - walshSign T (fun j => decide (j = i)))) = 8 := by
      intro i
      have hi := hDelta_inv (fun j => decide (j = i))
      rw [hunit i] at hi
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    have hsum_i := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 11))) => hdiff i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_i
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := S1),
      Finset.sum_comm (s := Finset.univ) (t := S3)] at hsum_i
    have hinner : ∀ T : Finset (Fin 11),
        ∑ i : Fin 11, uCoeff11 F T * (1 - walshSign T (fun j => decide (j = i))) =
        2 * (T.card : ℤ) * uCoeff11 F T := by
      intro T
      rw [← Finset.mul_sum]
      have hw1 : ∀ i : Fin 11, (1 - walshSign T (fun j => decide (j = i))) = if i ∈ T then (2 : ℤ) else 0 := by
        intro i
        have hws : walshSign T (fun j => decide (j = i)) = if i ∈ T then (-1 : ℤ) else 1 := by
          rw [walshSign_eq_prod_univ, Finset.prod_eq_single i]
          · by_cases hi : i ∈ T <;> simp [hi]
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hws]; by_cases hi : i ∈ T <;> simp [hi]
      have hs2 : ∑ i : Fin 11, (1 - walshSign T (fun j => decide (j = i))) = 2 * (T.card : ℤ) := by
        calc ∑ i : Fin 11, (1 - walshSign T (fun j => decide (j = i)))
            = ∑ i : Fin 11, (if i ∈ T then (2 : ℤ) else 0) := Finset.sum_congr rfl (fun i _ => hw1 i)
          _ = ∑ _i ∈ T, (2 : ℤ) := by rw [← Finset.sum_filter]; congr 1; ext i; simp
          _ = 2 * (T.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hs2]; ring
    have hs1 : ∑ T ∈ S1, ∑ i : Fin 11, uCoeff11 F T * (1 - walshSign T (fun j => decide (j = i))) = 2 * U1 := by
      calc ∑ T ∈ S1, ∑ i : Fin 11, uCoeff11 F T * (1 - walshSign T (fun j => decide (j = i)))
          = ∑ T ∈ S1, 2 * uCoeff11 F T := Finset.sum_congr rfl (fun T hT => by rw [hinner T, (Finset.mem_filter.mp hT).2]; push_cast; ring)
        _ = 2 * U1 := by rw [← Finset.mul_sum]
    have hs3 : ∑ T ∈ S3, ∑ i : Fin 11, uCoeff11 F T * (1 - walshSign T (fun j => decide (j = i))) = 6 * U3 := by
      calc ∑ T ∈ S3, ∑ i : Fin 11, uCoeff11 F T * (1 - walshSign T (fun j => decide (j = i)))
          = ∑ T ∈ S3, 6 * uCoeff11 F T := Finset.sum_congr rfl (fun T hT => by rw [hinner T, (Finset.mem_filter.mp hT).2]; push_cast; ring)
        _ = 6 * U3 := by rw [← Finset.mul_sum]
    rw [hs1, hs3] at hsum_i
    norm_num at hsum_i
    omega
  have hU1 : U1 = -10 := by omega
  have hU3 : U3 = 18 := by omega
  have hE_eq : E_delta = 28 + R_delta := by
    have h1 : ∑ T ∈ S1, (uCoeff11 F T) ^ 2 =
        -(∑ T ∈ S1, uCoeff11 F T) + ∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T _; ring
    have h3 : ∑ T ∈ S3, (uCoeff11 F T) ^ 2 =
        (∑ T ∈ S3, uCoeff11 F T) + ∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T _; ring
    change (∑ T ∈ S1, (uCoeff11 F T) ^ 2) + (∑ T ∈ S3, (uCoeff11 F T) ^ 2) = 28 + R_delta
    rw [h1, h3]
    change -U1 + (∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1)) +
      (U3 + ∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1)) = 28 + R_delta
    dsimp [R_delta]; omega
  have hslack_lb : 6 + 3 * R_delta ≤ spectralSlack f := by
    have hshift_inj_pair : ∀ (p : Finset (Fin 14)), (∀ j : Fin 11, Fin.natAdd 3 j ∉ p) →
        Function.Injective (fun T : Finset (Fin 11) => p ∪ shift3 T) := by
      intro p hp T₁ T₂ hEq
      dsimp only at hEq
      ext j
      have hm : Fin.natAdd 3 j ∈ p ∪ shift3 T₁ ↔ Fin.natAdd 3 j ∈ p ∪ shift3 T₂ := by
        conv_lhs => rw [hEq]
      simp only [Finset.mem_union, hp j, false_or, shift3, Finset.mem_image] at hm
      constructor
      · intro hj; obtain ⟨j', hj', hjj⟩ := hm.mp ⟨j, hj, rfl⟩; rw [natAdd3_inj hjj] at hj'; exact hj'
      · intro hj; obtain ⟨j', hj', hjj⟩ := hm.mpr ⟨j, hj, rfl⟩; rw [natAdd3_inj hjj] at hj'; exact hj'
    let emb01 : Finset (Fin 11) ↪ Finset (Fin 14) :=
      ⟨fun T => {0, 1} ∪ shift3 T, hshift_inj_pair {0, 1} (fun j => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; simp [Fin.natAdd] at this,
               fun h => by have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega⟩)⟩
    let emb02 : Finset (Fin 11) ↪ Finset (Fin 14) :=
      ⟨fun T => {0, 2} ∪ shift3 T, hshift_inj_pair {0, 2} (fun j => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; simp [Fin.natAdd] at this,
               fun h => by have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega⟩)⟩
    let emb12 : Finset (Fin 11) ↪ Finset (Fin 14) :=
      ⟨fun T => {1, 2} ∪ shift3 T, hshift_inj_pair {1, 2} (fun j => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega,
               fun h => by have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega⟩)⟩
    have hd01 : ∀ T : Finset (Fin 11), Disjoint ({0, 1} : Finset (Fin 14)) (shift3 T) := fun T => by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rcases Finset.mem_insert.mp hm1 with rfl | hm1'
      · exact zero_not_mem_shift3 T hm2
      · rw [Finset.mem_singleton.mp hm1'] at hm2; exact one_not_mem_shift3 T hm2
    have hd02 : ∀ T : Finset (Fin 11), Disjoint ({0, 2} : Finset (Fin 14)) (shift3 T) := fun T => by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rcases Finset.mem_insert.mp hm1 with rfl | hm1'
      · exact zero_not_mem_shift3 T hm2
      · rw [Finset.mem_singleton.mp hm1'] at hm2; exact two_not_mem_shift3 T hm2
    have hd12 : ∀ T : Finset (Fin 11), Disjoint ({1, 2} : Finset (Fin 14)) (shift3 T) := fun T => by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rcases Finset.mem_insert.mp hm1 with rfl | hm1'
      · exact one_not_mem_shift3 T hm2
      · rw [Finset.mem_singleton.mp hm1'] at hm2; exact two_not_mem_shift3 T hm2
    have hcard_emb : ∀ (p : Finset (Fin 14)) (T : Finset (Fin 11)),
        p.card = 2 → Disjoint p (shift3 T) → (p ∪ shift3 T).card = 2 + T.card := by
      intro p T hp hd; rw [Finset.card_union_of_disjoint hd, hp, shift3_card]
    -- Layer 1 contribution ≥ 6
    let F0 : Finset (Finset (Fin 14)) := {{0}, {1}, {2}}
    have hF0_sub : F0 ⊆ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)) := by
      intro S hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ S, ?_⟩
      simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> decide
    have hL1 : (6 : ℤ) ≤ ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
        (zCoeff f T - 1) * (zCoeff f T - 2) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hF0_sub (fun T _ _ => z_sub1_sub2_nn (zCoeff f T))
      have h01 : ({0} : Finset (Fin 14)) ≠ {1} := by decide
      have h02 : ({0} : Finset (Fin 14)) ≠ {2} := by decide
      have h12 : ({1} : Finset (Fin 14)) ≠ {2} := by decide
      have h6 : ∑ T ∈ F0, (zCoeff f T - 1) * (zCoeff f T - 2) = 6 := by
        simp [F0, h01, h02, h12, hz0, hz1, hz2]
      linarith
    -- Layer 2 contribution ≥ 0
    have hL2 : (0 : ℤ) ≤ ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T + 1) :=
      Finset.sum_nonneg (fun T _ => z_add1_nn _)
    -- Layer 3 contribution ≥ 3 * R1
    have hdisj_emb : ∀ (A : Finset (Finset (Fin 11))),
        Disjoint (A.map emb01) (A.map emb02) ∧
        Disjoint (A.map emb01) (A.map emb12) ∧
        Disjoint (A.map emb02) (A.map emb12) := by
      intro A
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro S h1 h2
        rcases Finset.mem_map.mp h1 with ⟨T1, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨T2, _, hEq⟩
        have h2m : (2 : Fin 14) ∈ emb01 T1 := by rw [← hEq]; simp [emb02]
        simp [emb01, two_not_mem_shift3] at h2m
      · rw [Finset.disjoint_left]; intro S h1 h2
        rcases Finset.mem_map.mp h1 with ⟨T1, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨T2, _, hEq⟩
        have h2m : (2 : Fin 14) ∈ emb01 T1 := by rw [← hEq]; simp [emb12]
        simp [emb01, two_not_mem_shift3] at h2m
      · rw [Finset.disjoint_left]; intro S h1 h2
        rcases Finset.mem_map.mp h1 with ⟨T1, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨T2, _, hEq⟩
        have h1m : (1 : Fin 14) ∈ emb02 T1 := by rw [← hEq]; simp [emb12]
        simp [emb02, one_not_mem_shift3] at h1m
    have hL3 : 3 * (∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1)) ≤
        ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T + 1) := by
      let U3 := (S1.map emb01 ∪ S1.map emb02) ∪ S1.map emb12
      have hsub3 : U3 ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)) := by
        intro S hS; rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ S, ?_⟩
        simp only [U3, Finset.mem_union] at hS
        rcases hS with ((h | h) | h)
        · rcases Finset.mem_map.mp h with ⟨T, hT, rfl⟩
          exact (hcard_emb {0, 1} T (by decide) (hd01 T)).trans (by rw [(Finset.mem_filter.mp hT).2])
        · rcases Finset.mem_map.mp h with ⟨T, hT, rfl⟩
          exact (hcard_emb {0, 2} T (by decide) (hd02 T)).trans (by rw [(Finset.mem_filter.mp hT).2])
        · rcases Finset.mem_map.mp h with ⟨T, hT, rfl⟩
          exact (hcard_emb {1, 2} T (by decide) (hd12 T)).trans (by rw [(Finset.mem_filter.mp hT).2])
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun T _ _ => z_add1_nn (zCoeff f T))
      obtain ⟨hd1, hd2, hd3⟩ := hdisj_emb S1
      have heq3 : ∑ S ∈ U3, zCoeff f S * (zCoeff f S + 1) =
          3 * ∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1) := by
        simp only [U3]
        rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩), Finset.sum_union hd1,
          Finset.sum_map, Finset.sum_map, Finset.sum_map]
        have hs01 : ∑ T ∈ S1, zCoeff f (emb01 T) * (zCoeff f (emb01 T) + 1) =
            ∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1) :=
          Finset.sum_congr rfl (fun T hT => by
            rw [show emb01 T = {0, 1} ∪ shift3 T from rfl, (htriple T (Or.inl (Finset.mem_filter.mp hT).2)).1])
        have hs02 : ∑ T ∈ S1, zCoeff f (emb02 T) * (zCoeff f (emb02 T) + 1) =
            ∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1) :=
          Finset.sum_congr rfl (fun T hT => by
            rw [show emb02 T = {0, 2} ∪ shift3 T from rfl, (htriple T (Or.inl (Finset.mem_filter.mp hT).2)).2.1])
        have hs12 : ∑ T ∈ S1, zCoeff f (emb12 T) * (zCoeff f (emb12 T) + 1) =
            ∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1) :=
          Finset.sum_congr rfl (fun T hT => by
            rw [show emb12 T = {1, 2} ∪ shift3 T from rfl, (htriple T (Or.inl (Finset.mem_filter.mp hT).2)).2.2])
        rw [hs01, hs02, hs12]; ring
      linarith
    -- Layer 4 contribution ≥ 0
    have hL4 : (0 : ℤ) ≤ ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T - 1) :=
      Finset.sum_nonneg (fun T _ => z_sub1_nn _)
    -- Layer 5 contribution ≥ 3 * R3
    have hL5 : 3 * (∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1)) ≤
        ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T - 1) := by
      let U5 := (S3.map emb01 ∪ S3.map emb02) ∪ S3.map emb12
      have hsub5 : U5 ⊆ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)) := by
        intro S hS; rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ S, ?_⟩
        simp only [U5, Finset.mem_union] at hS
        rcases hS with ((h | h) | h)
        · rcases Finset.mem_map.mp h with ⟨T, hT, rfl⟩
          exact (hcard_emb {0, 1} T (by decide) (hd01 T)).trans (by rw [(Finset.mem_filter.mp hT).2])
        · rcases Finset.mem_map.mp h with ⟨T, hT, rfl⟩
          exact (hcard_emb {0, 2} T (by decide) (hd02 T)).trans (by rw [(Finset.mem_filter.mp hT).2])
        · rcases Finset.mem_map.mp h with ⟨T, hT, rfl⟩
          exact (hcard_emb {1, 2} T (by decide) (hd12 T)).trans (by rw [(Finset.mem_filter.mp hT).2])
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub5 (fun T _ _ => z_sub1_nn (zCoeff f T))
      obtain ⟨hd1, hd2, hd3⟩ := hdisj_emb S3
      have heq5 : ∑ S ∈ U5, zCoeff f S * (zCoeff f S - 1) =
          3 * ∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1) := by
        simp only [U5]
        rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩), Finset.sum_union hd1,
          Finset.sum_map, Finset.sum_map, Finset.sum_map]
        have hs01 : ∑ T ∈ S3, zCoeff f (emb01 T) * (zCoeff f (emb01 T) - 1) =
            ∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1) :=
          Finset.sum_congr rfl (fun T hT => by
            rw [show emb01 T = {0, 1} ∪ shift3 T from rfl, (htriple T (Or.inr (Finset.mem_filter.mp hT).2)).1])
        have hs02 : ∑ T ∈ S3, zCoeff f (emb02 T) * (zCoeff f (emb02 T) - 1) =
            ∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1) :=
          Finset.sum_congr rfl (fun T hT => by
            rw [show emb02 T = {0, 2} ∪ shift3 T from rfl, (htriple T (Or.inr (Finset.mem_filter.mp hT).2)).2.1])
        have hs12 : ∑ T ∈ S3, zCoeff f (emb12 T) * (zCoeff f (emb12 T) - 1) =
            ∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1) :=
          Finset.sum_congr rfl (fun T hT => by
            rw [show emb12 T = {1, 2} ∪ shift3 T from rfl, (htriple T (Or.inr (Finset.mem_filter.mp hT).2)).2.2])
        rw [hs01, hs02, hs12]; ring
      linarith
    unfold spectralSlack
    dsimp only [R_delta]
    linarith
  have hrig := antipodal_spectral_rigidity_identity_deg5_dim14 f hdeg hf0 hf1
  have hla0 : layerA f 0 = 0 := by
    unfold layerA
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    exact ha0
  rw [hS13_0, hla0] at hrig
  have hR_nonneg : 0 ≤ R_delta := by
    have h1 : 0 ≤ ∑ T ∈ S1, uCoeff11 F T * (uCoeff11 F T + 1) :=
      Finset.sum_nonneg (fun T _ => z_add1_nn _)
    have h3 : 0 ≤ ∑ T ∈ S3, uCoeff11 F T * (uCoeff11 F T - 1) :=
      Finset.sum_nonneg (fun T _ => z_sub1_nn _)
    dsimp [R_delta]; omega
  have hR_even : Even R_delta := by
    have h1 : ∀ T ∈ S1, Even (uCoeff11 F T * (uCoeff11 F T + 1)) := fun T _ => by
      rcases Int.even_or_odd (uCoeff11 F T) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * k + 1), by rw [hk]; ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by rw [hk]; ring⟩
    have h3 : ∀ T ∈ S3, Even (uCoeff11 F T * (uCoeff11 F T - 1)) := fun T _ => by
      rcases Int.even_or_odd (uCoeff11 F T) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * k - 1), by rw [hk]; ring⟩
      · exact ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
    dsimp only [R_delta]
    exact (Finset.even_sum _ h1).add (Finset.even_sum _ h3)
  have hS2_ge90 : 90 ≤ layerTrueCard f 2 := by omega
  have h90 : layerTrueCard f 2 = 90 → R_delta ≤ 2 ∧ E_delta ≤ 30 := by
    intro h
    rcases hR_even with ⟨m, hm⟩
    omega
  have h91 : layerTrueCard f 2 = 91 → R_delta ≤ 6 ∧ E_delta ≤ 34 := by
    intro h
    rcases hR_even with ⟨m, hm⟩
    omega
  exact ⟨hz0, hz1, hz2, htriple, hU1, hU3, hE_eq, hslack_lb, hS2_ge90, h90, h91⟩

/-! ### Part 4: Self-Contained Public Signatures for `Challenge.lean` / `Solution.lean` -/

theorem weighted_self_dualization_general_raw :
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
  intro n_h n_l D w_h hD hw F P hwdeg hrep hF0 hFh hFl k hk
  exact weighted_self_dualization_general_proof w_h hD hw F P hwdeg hrep hF0 hFh hFl k hk

theorem nae_lifting_forced_endpoints_raw :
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
  intro F P hwdeg hrep hF0 hF1
  exact nae_lifting_forced_endpoints_proof F P hwdeg hrep hF0 hF1

theorem nae_triple_replication_spectral_rigidity_raw :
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
  intro F P hwdeg hrep hF0 hF1 hsd
  have hmain := nae_triple_replication_spectral_rigidity_proof F P hwdeg hrep hF0 hF1 hsd
  have hdeg := (nae_lifting_forced_endpoints_proof F P hwdeg hrep hF0 hF1).1
  have hrawZ : ∀ S : Finset (Fin 14), S.card ≤ 5 →
      (∑ x : Fin 14 → Bool,
        (if F (Fin.cons ((x 0 || x 1 || x 2) && !(x 0 && x 1 && x 2)) (fun j : Fin 11 => x (Fin.natAdd 3 j))) then (-1 : ℤ) else 1) *
        (∏ a ∈ S, if x a then (-1 : ℤ) else 1)) / 1024 =
      zCoeff (naeLift F) S := by
    intro S hS
    have h1 := sum_zCoeff_eq_1024_mul (naeLift F) hdeg S hS
    have hEq : (∑ x : Fin 14 → Bool,
        (if F (Fin.cons ((x 0 || x 1 || x 2) && !(x 0 && x 1 && x 2)) (fun j : Fin 11 => x (Fin.natAdd 3 j))) then (-1 : ℤ) else 1) *
        (∏ a ∈ S, if x a then (-1 : ℤ) else 1)) =
        ∑ x : Fin 14 → Bool, hInt (naeLift F) x * walshSign S x := by
      apply Finset.sum_congr rfl; intro x _; congr 1
      change (if naeLift F x then (-1 : ℤ) else 1) = hInt (naeLift F) x
      unfold hInt boolToInt
      cases naeLift F x <;> norm_num
    rw [hEq, h1, Int.mul_ediv_cancel_left _ (by decide)]
  have hrawU : ∀ T : Finset (Fin 11),
      (∑ y : Fin 11 → Bool,
        ((if F (Fin.cons true y) then (1 : ℤ) else 0) - (if F (Fin.cons false y) then (1 : ℤ) else 0)) *
        (∏ j ∈ T, if y j then (-1 : ℤ) else 1)) / 256 = uCoeff11 F T := by
    intro T
    unfold uCoeff11 sliceDelta walshSign boolToInt
    rfl
  dsimp only
  simp_rw [hrawU]
  rcases hmain with ⟨hz0, hz1, hz2, htrip, hU1, hU3, hE, _, hS2, h90, h91⟩
  refine ⟨by rw [hrawZ {0} (by decide)]; exact hz0,
          by rw [hrawZ {1} (by decide)]; exact hz1,
          by rw [hrawZ {2} (by decide)]; exact hz2,
          ?_, hU1, hU3, hE, hS2, h90, h91⟩
  intro T hT
  have hc01 : (({0, 1} : Finset (Fin 14)) ∪ T.image (Fin.natAdd 3)).card ≤ 5 := by
    have h2 : ({0, 1} : Finset (Fin 14)).card = 2 := by decide
    have hle := Finset.card_union_le ({0, 1} : Finset (Fin 14)) (T.image (Fin.natAdd 3))
    have hsc : (T.image (Fin.natAdd 3)).card = T.card := shift3_card T
    rw [h2, hsc] at hle; omega
  have hc02 : (({0, 2} : Finset (Fin 14)) ∪ T.image (Fin.natAdd 3)).card ≤ 5 := by
    have h2 : ({0, 2} : Finset (Fin 14)).card = 2 := by decide
    have hle := Finset.card_union_le ({0, 2} : Finset (Fin 14)) (T.image (Fin.natAdd 3))
    have hsc : (T.image (Fin.natAdd 3)).card = T.card := shift3_card T
    rw [h2, hsc] at hle; omega
  have hc12 : (({1, 2} : Finset (Fin 14)) ∪ T.image (Fin.natAdd 3)).card ≤ 5 := by
    have h2 : ({1, 2} : Finset (Fin 14)).card = 2 := by decide
    have hle := Finset.card_union_le ({1, 2} : Finset (Fin 14)) (T.image (Fin.natAdd 3))
    have hsc : (T.image (Fin.natAdd 3)).card = T.card := shift3_card T
    rw [h2, hsc] at hle; omega
  rw [hrawZ _ hc01, hrawZ _ hc02, hrawZ _ hc12]
  exact htrip T hT

end DegreeSensitivity
