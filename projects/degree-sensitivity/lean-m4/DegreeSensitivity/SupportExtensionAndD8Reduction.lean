module

public import DegreeSensitivity.AntipodalSpectralRigidity
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-!
# Support-Extension Fourier Granularity & End-to-End `D = 8, w = (2^8, 1^5)` Three-Profile Reduction

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of three Tier-9 Track B theorems:

1. **`support_extension_fourier_granularity_raw`**:
   General Support-Extension Fourier Granularity for arbitrary `n, D, m : ℕ`, arbitrary
   weight vector `w : Fin n → ℕ`, and any `F : BooleanFun n` represented by a real polynomial
   of weighted degree `≤ D`: if every subset `U ⊇ T` with `∑_{i ∈ U} w i ≤ D` satisfies
   `U.card ≤ m` (and `T ≠ ∅ ∨ 1 ≤ m`), then
     `(2 : ℤ) ^ (n + 1 - m) ∣ ∑ x : Fin n → Bool, (1 - 2 F(x)) * χ_T(x)`.

2. **`d8_2x8_1x5_forced_layer_bounds_raw`**:
   For any normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` represented
   by a real polynomial of weighted degree `≤ 8` under `w = (2^8, 1^5)`, two 17-weight cleared
   bi-graded Krawtchouk–Farkas duals establish:
     `26 ≤ S_{2,0}(F)` and `34 ≤ S_{1,1}(F)`.

3. **`d8_2x8_1x5_three_profile_reduction_raw`**:
   Combining `26 ≤ S_{2,0}(F)`, slice Möbius constancy `M_4(y) = M_4(0)`, light-variable
   Walsh vanishing (`deg_y(M_3) ≤ 2`, `deg_y(M_2) ≤ 4`), 8-variable integer Fourier–Parseval
   on every slice `F_y`, light-only evenization, and 33 compact pure-integer Farkas certificates
   (`max |coeff| = 507`), proves end-to-end:
   - **`S_2(F_0) = 28`** (empty defect graph on the 8 heavy variables!),
   - the base-slice layer profile `(S_0(F_0), ..., S_8(F_0))` is one of **`P1`**, **`P2`**, or **`P3`**,
   - and in case **`P3`**, Branch N is refuted so `∃ k : Fin 5, F(0, 1 ⊕ e_k) = true`.
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: General Support-Extension Fourier Granularity -/

private lemma alt_sum_zero_gen {n : ℕ} (U : Finset (Fin n)) (g : Finset (Fin n) → ℝ) (e : Fin n)
    (he : e ∈ U) (hinv : ∀ S ∈ U.powerset, g (S.erase e) = g S) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * g S = 0 := by
  let A := U.powerset.filter (fun S => e ∉ S)
  let B := U.powerset.filter (fun S => e ∈ S)
  have hpart :
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * g S =
      (∑ S ∈ A, (-1 : ℝ) ^ (U.card - S.card) * g S) +
      (∑ S ∈ B, (-1 : ℝ) ^ (U.card - S.card) * g S) := by
    rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun S => e ∉ S)]
    congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext S; simp [B]
  have hbij :
      ∑ S ∈ B, (-1 : ℝ) ^ (U.card - S.card) * g S =
      ∑ S ∈ A, -((-1 : ℝ) ^ (U.card - S.card) * g S) := by
    refine Finset.sum_bij (fun S _ => S.erase e) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.Subset.trans (Finset.erase_subset e S) hS.1, Finset.notMem_erase e S⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
    · intro T hT; rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨insert e T, ?_, Finset.erase_insert hT.2⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset he hT.1, Finset.mem_insert_self e T⟩
    · intro S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have heS : e ∈ S := (Finset.mem_filter.mp hS).2
      have hcardS : S.card ≤ U.card := Finset.card_le_card hSU
      have hposS : 1 ≤ S.card := Finset.card_pos.mpr ⟨e, heS⟩
      have hcard_er : (S.erase e).card = S.card - 1 := Finset.card_erase_of_mem heS
      have hsub_eq : U.card - (S.erase e).card = (U.card - S.card) + 1 := by omega
      rw [hsub_eq, pow_succ, hinv S (Finset.mem_filter.mp hS).1]; ring
  rw [hpart, hbij, Finset.sum_neg_distrib]; linarith

/-- If `P : MvPolynomial (Fin n) ℝ` represents `F : BooleanFun n` with weighted degree `≤ D`
under weights `w : Fin n → ℕ`, then `mobiusCoeff F U = 0` whenever `∑ i ∈ U, w i > D`. -/
lemma mobiusCoeff_eq_zero_of_wdeg_gt {n D : ℕ} (w : Fin n → ℕ)
    (F : BooleanFun n) (P : MvPolynomial (Fin n) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin n, w i * m i) ≤ D)
    (hrep : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    {U : Finset (Fin n)} (hU : D < ∑ i ∈ U, w i) :
    mobiusCoeff F U = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero]
  have hmob_eval :
      (mobiusCoeff F U : ℝ) =
      ∑ m ∈ P.support, ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
        MvPolynomial.eval (fun i => boolToReal (indicator S i))
          (MvPolynomial.monomial m (P.coeff m)) := by
    unfold mobiusCoeff; push_cast
    have hstep :
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (boolToInt (F (indicator S)) : ℝ) =
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (indicator S i)) P := by
      apply Finset.sum_congr rfl; intro S _; rw [← boolToReal_eq_cast, hrep]
    rw [hstep]
    have hexp : ∀ S ∈ U.powerset,
        (-1 : ℝ) ^ (U.card - S.card) * MvPolynomial.eval (fun i => boolToReal (indicator S i)) P =
        ∑ m ∈ P.support, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (indicator S i)) (MvPolynomial.monomial m (P.coeff m)) := by
      intro S _; conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  rw [hmob_eval]
  apply Finset.sum_eq_zero; intro m hm
  let suppM : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => m i ≠ 0)
  have hsuppW : (∑ i ∈ suppM, w i) ≤ D := by
    calc ∑ i ∈ suppM, w i
        ≤ ∑ i ∈ suppM, w i * m i := Finset.sum_le_sum (fun i hi =>
            Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2))
      _ ≤ ∑ i : Fin n, w i * m i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ D := hwdeg m hm
  have hne : (U \ suppM).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : ∑ i ∈ U, w i ≤ ∑ i ∈ suppM, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hemp (fun _ _ _ => Nat.zero_le _)
    omega
  obtain ⟨e, he⟩ := hne
  have heU : e ∈ U := (Finset.mem_sdiff.mp he).1
  have hem0 : m e = 0 := by
    have := (Finset.mem_sdiff.mp he).2
    simp only [suppM, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
  refine alt_sum_zero_gen U _ e heU (fun S _ => ?_)
  simp only [MvPolynomial.eval_monomial]; congr 1
  apply Finset.prod_congr rfl; intro i hi
  have hne_ie : i ≠ e := fun h => Finsupp.mem_support_iff.mp hi (h ▸ hem0)
  simp [indicator, Finset.mem_erase, hne_ie]

/-- Exact Walsh inner product of a monomial indicator `1[U ⊆ supp(x)]` with `χ_T(x)` on `{0,1}^n`. -/
lemma sum_walsh_indicator_eq {n : ℕ} (U T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, (if U ⊆ supportOf x then (1 : ℤ) else 0) * walshSign T x =
      if T ⊆ U then (-1 : ℤ) ^ T.card * (2 : ℤ) ^ (n - U.card) else 0 := by
  classical
  have hfilt :
      ∑ x : Fin n → Bool, (if U ⊆ supportOf x then (1 : ℤ) else 0) * walshSign T x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => U ⊆ supportOf x), walshSign T x := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
  rw [hfilt]
  have hbij :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => U ⊆ supportOf x), walshSign T x =
      ∑ A ∈ Uᶜ.powerset, (-1 : ℤ) ^ (U ∩ T).card * (-1 : ℤ) ^ (A ∩ (T \ U)).card := by
    refine Finset.sum_bij (fun x _ => supportOf x \ U) ?_ ?_ ?_ ?_
    · intro x _; rw [Finset.mem_powerset]; intro i hi; rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hi).2
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hs : supportOf x₁ = supportOf x₂ := by
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hx₁).2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hx₂).2, hEq]
      rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hs]
    · intro A hA
      have hAU : Disjoint A U := by
        rw [Finset.disjoint_left]; intro i hiA hiU; exact Finset.mem_compl.mp (Finset.mem_powerset.mp hA hiA) hiU
      refine ⟨indicator (U ∪ A), ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact Finset.subset_union_left⟩
      · rw [supportOf_indicator]; ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hn⟩ => h.elim (fun hu => absurd hu hn) id,
          fun hiA => ⟨Or.inr hiA, fun hiU => Finset.disjoint_left.mp hAU hiA hiU⟩⟩
    · intro x hx
      have hUx : U ⊆ supportOf x := (Finset.mem_filter.mp hx).2
      unfold walshSign
      have hprod : ∏ i ∈ T, (if x i = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (supportOf x ∩ T).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1; congr 1; ext i; simp [supportOf, and_comm]
      rw [hprod, ← pow_add]; congr 1
      have hdisj : Disjoint (U ∩ T) ((supportOf x \ U) ∩ (T \ U)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hun : (U ∩ T) ∪ ((supportOf x \ U) ∩ (T \ U)) = supportOf x ∩ T := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hiU, hiT⟩ | ⟨⟨hix, _⟩, ⟨hiT, _⟩⟩)
          · exact ⟨hUx hiU, hiT⟩
          · exact ⟨hix, hiT⟩
        · rintro ⟨hix, hiT⟩
          by_cases hiU : i ∈ U
          · exact Or.inl ⟨hiU, hiT⟩
          · exact Or.inr ⟨⟨hix, hiU⟩, ⟨hiT, hiU⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
  rw [hbij, ← Finset.mul_sum]
  by_cases hTU : T ⊆ U
  · rw [if_pos hTU]
    have hdiff : T \ U = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hTU
    have hinter : U ∩ T = T := Finset.inter_eq_right.mpr hTU
    rw [hdiff, hinter]
    simp only [Finset.inter_empty, Finset.card_empty, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_powerset, Finset.card_compl, Fintype.card_fin]
    push_cast; rfl
  · rw [if_neg hTU]
    obtain ⟨e, he⟩ := Finset.sdiff_nonempty.mpr hTU
    have heUc : e ∈ Uᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp he).2
    let A0 := Uᶜ.powerset.filter (fun A => e ∉ A)
    let A1 := Uᶜ.powerset.filter (fun A => e ∈ A)
    have hsum0 : ∑ A ∈ Uᶜ.powerset, (-1 : ℤ) ^ (A ∩ (T \ U)).card = 0 := by
      have hpart :
          ∑ A ∈ Uᶜ.powerset, (-1 : ℤ) ^ (A ∩ (T \ U)).card =
          (∑ A ∈ A0, (-1 : ℤ) ^ (A ∩ (T \ U)).card) +
          (∑ A ∈ A1, (-1 : ℤ) ^ (A ∩ (T \ U)).card) := by
        rw [← Finset.sum_filter_add_sum_filter_not Uᶜ.powerset (fun A => e ∉ A)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext A; simp [A1]
      have hbij2 :
          ∑ A ∈ A1, (-1 : ℤ) ^ (A ∩ (T \ U)).card =
          ∑ A ∈ A0, -((-1 : ℤ) ^ (A ∩ (T \ U)).card) := by
        refine Finset.sum_bij (fun A _ => A.erase e) ?_ ?_ ?_ ?_
        · intro A hA; rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
          exact ⟨Finset.Subset.trans (Finset.erase_subset e A) hA.1, Finset.notMem_erase e A⟩
        · intro A₁ h1 A₂ h2 hEq
          rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
              ← Finset.insert_erase (Finset.mem_filter.mp h2).2, hEq]
        · intro B hB; rw [Finset.mem_filter, Finset.mem_powerset] at hB
          refine ⟨insert e B, ?_, Finset.erase_insert hB.2⟩
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset heUc hB.1, Finset.mem_insert_self e B⟩
        · intro A hA
          have hmem : e ∈ A ∩ (T \ U) := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA).2, he⟩
          have her : (A.erase e) ∩ (T \ U) = (A ∩ (T \ U)).erase e := by
            ext i; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
          rw [her, Finset.card_erase_of_mem hmem]
          have hpos : 1 ≤ (A ∩ (T \ U)).card := Finset.card_pos.mpr ⟨e, hmem⟩
          have hpow : (-1 : ℤ) ^ (A ∩ (T \ U)).card = (-1 : ℤ) ^ ((A ∩ (T \ U)).card - 1 + 1) := by
            congr 1; omega
          rw [hpow, pow_succ]; ring
      rw [hpart, hbij2, Finset.sum_neg_distrib]; ring
    rw [hsum0, mul_zero]

/-- **General Support-Extension Fourier Granularity Theorem**:
For arbitrary `n, D, m : ℕ`, arbitrary weights `w : Fin n → ℕ`, and any `F : BooleanFun n`
represented by `P : MvPolynomial (Fin n) ℝ` of weighted degree `≤ D`:
if every subset `U ⊇ T` with `∑ i ∈ U, w i ≤ D` satisfies `U.card ≤ m`, and `T ≠ ∅ ∨ 1 ≤ m`,
then `(2 : ℤ) ^ (n + 1 - m)` divides `∑ x : Fin n → Bool, (1 - 2 F(x)) * χ_T(x)`. -/
theorem support_extension_fourier_granularity_raw :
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
  classical
  intro n D m w F P T hwdeg hrep hmax hne
  have hrep' : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x) := by
    intro x; simpa [boolToReal] using hrep x
  have hzero : ∀ U : Finset (Fin n), D < ∑ i ∈ U, w i → mobiusCoeff F U = 0 :=
    fun U hU => mobiusCoeff_eq_zero_of_wdeg_gt w F P hwdeg hrep' hU
  have hmob_x : ∀ x : Fin n → Bool,
      boolToInt (F x) = ∑ U : Finset (Fin n), (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U := by
    intro x; apply Int.cast_injective (α := ℝ)
    have h1 := representsPoly_mobius F x
    change MvPolynomial.eval (fun i => boolToReal (x i))
      (multilinearPoly (fun S => (mobiusCoeff F S : ℝ))) = boolToReal (F x) at h1
    rw [← boolToReal_eq_cast, ← h1]; unfold multilinearPoly; rw [map_sum]; push_cast
    apply Finset.sum_congr rfl; intro U _
    unfold monomialPoly; rw [map_mul, MvPolynomial.eval_C, map_prod]
    have hprod : ∏ i ∈ U, MvPolynomial.eval (fun j => boolToReal (x j)) (MvPolynomial.X i) =
        if U ⊆ supportOf x then (1 : ℝ) else 0 := by
      simp only [MvPolynomial.eval_X]
      by_cases hsub : U ⊆ supportOf x
      · rw [if_pos hsub]; apply Finset.prod_eq_one; intro i hi
        have : x i = true := (Finset.mem_filter.mp (hsub hi)).2; simp [boolToReal, this]
      · rw [if_neg hsub]
        obtain ⟨i, hiU, hix⟩ := Finset.not_subset.mp hsub
        have hfalse : x i = false := by
          cases hx : x i
          · rfl
          · exfalso; exact hix (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
        exact Finset.prod_eq_zero hiU (by simp [boolToReal, hfalse])
    rw [hprod]; split_ifs <;> ring
  have hsum_eq :
      (∑ x : Fin n → Bool,
        (if F x then (-1 : ℤ) else 1) * (∏ i ∈ T, if x i then (-1 : ℤ) else 1)) =
      (∑ x : Fin n → Bool, walshSign T x) -
      2 * ∑ U : Finset (Fin n),
        mobiusCoeff F U * (if T ⊆ U then (-1 : ℤ) ^ T.card * (2 : ℤ) ^ (n - U.card) else 0) := by
    have h1 : ∀ x : Fin n → Bool,
        (if F x then (-1 : ℤ) else 1) * (∏ i ∈ T, if x i then (-1 : ℤ) else 1) =
        walshSign T x - 2 * ∑ U : Finset (Fin n),
          mobiusCoeff F U * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * walshSign T x) := by
      intro x
      have hfx : (if F x then (-1 : ℤ) else 1) = 1 - 2 * boolToInt (F x) := by
        cases F x <;> simp [boolToInt]
      have hw : (∏ i ∈ T, if x i then (-1 : ℤ) else 1) = walshSign T x := by
        unfold walshSign; apply Finset.prod_congr rfl; intro i _; cases x i <;> rfl
      rw [hfx, hw, hmob_x x, sub_mul, one_mul, mul_assoc, Finset.sum_mul]
      congr 1; congr 1; apply Finset.sum_congr rfl; intro U _; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; congr 1; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro U _
    rw [← Finset.mul_sum, sum_walsh_indicator_eq U T]
  rw [hsum_eq]
  have hdvd_first : (2 : ℤ) ^ (n + 1 - m) ∣ ∑ x : Fin n → Bool, walshSign T x := by
    have h0 := sum_walsh_indicator_eq (∅ : Finset (Fin n)) T
    simp only [Finset.empty_subset, ↓reduceIte, one_mul, Finset.card_empty, Nat.sub_zero] at h0
    rw [h0]
    by_cases hTe : T = ∅
    · subst hTe
      rcases hne with hne1 | hm1
      · exact absurd rfl hne1
      · simp only [Finset.Subset.refl, ↓reduceIte, Finset.card_empty, pow_zero, one_mul]
        exact pow_dvd_pow (2 : ℤ) (by omega)
    · rw [if_neg (fun h => hTe (Finset.subset_empty.mp h))]; exact dvd_zero _
  have hdvd_second :
      (2 : ℤ) ^ (n + 1 - m) ∣
        2 * ∑ U : Finset (Fin n),
          mobiusCoeff F U * (if T ⊆ U then (-1 : ℤ) ^ T.card * (2 : ℤ) ^ (n - U.card) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.dvd_sum; intro U _
    by_cases hTU : T ⊆ U
    · rw [if_pos hTU]
      by_cases hUw : (∑ i ∈ U, w i) ≤ D
      · have hUle : U.card ≤ m := hmax U hTU hUw
        have hrew : 2 * (mobiusCoeff F U * ((-1 : ℤ) ^ T.card * (2 : ℤ) ^ (n - U.card))) =
            (mobiusCoeff F U * (-1 : ℤ) ^ T.card) * (2 : ℤ) ^ (n - U.card + 1) := by
          rw [pow_succ]; ring
        rw [hrew]
        apply dvd_mul_of_dvd_right
        have hUlen : U.card ≤ n := by
          have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
        exact pow_dvd_pow (2 : ℤ) (by omega)
      · rw [hzero U (by omega)]; simp
    · rw [if_neg hTU]; simp
  exact dvd_sub hdvd_first hdvd_second

/-! ### Part 2: Bi-Graded Krawtchouk–Farkas Bounds for `D = 8, w = (2^8, 1^5)` (`S_{2,0} ≥ 26`, `S_{1,1} ≥ 34`) -/

private def krawSumD8 (n a k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (a + 1),
    (-1 : ℤ) ^ r * (Nat.choose a r : ℤ) * (Nat.choose (n - a) (k - r) : ℤ) *
      (if r ≤ k then (1 : ℤ) else 0)

private lemma sum_layer_walshSign_d8 {n : ℕ} (T : Finset (Fin n)) (k : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k), walshSign T x =
      krawSumD8 n T.card k := by
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k), walshSign T x =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (-1 : ℤ) ^ (S ∩ T).card := by
    refine Finset.sum_bij (fun x _ => supportOf x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
    · intro S hS
      refine ⟨indicator S, ?_, supportOf_indicator S⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2⟩
    · intro x _
      unfold walshSign
      have hprod : ∏ i ∈ T, (if x i = true then (-1 : ℤ) else 1) =
          ∏ i ∈ T.filter (fun i => x i = true), (-1 : ℤ) := by rw [Finset.prod_filter]
      rw [hprod, Finset.prod_const]; congr 1; congr 1; ext i; simp [supportOf, and_comm]
  rw [hbij]
  have hpart :
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (-1 : ℤ) ^ (S ∩ T).card =
      ∑ r ∈ Finset.range (T.card + 1),
        ∑ S ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r),
          (-1 : ℤ) ^ r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S ∩ T).card) (t := Finset.range (T.card + 1))]
    · apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro S hS; rw [(Finset.mem_filter.mp hS).2]
    · intro S _; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)
  rw [hpart]; unfold krawSumD8
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hrk : r ≤ k
  · rw [if_pos hrk, mul_one]
    have hcard :
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r)).card =
        Nat.choose T.card r * Nat.choose (n - T.card) (k - r) := by
      have hbij2 :
          ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r)).card =
          (Finset.powersetCard r T ×ˢ Finset.powersetCard (k - r) Tᶜ).card := by
        refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSk, hSr⟩
          have hcardS : S.card = k := (Finset.mem_powersetCard.mp hSk).2
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          refine ⟨⟨Finset.inter_subset_right, hSr⟩, ⟨?_, ?_⟩⟩
          · intro x hx; rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hx).2
          · dsimp only; have hs := Finset.card_sdiff_add_card_inter S T; rw [hSr, hcardS] at hs; omega
        · intro S₁ _ S₂ _ hEq
          have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp only at h1 h2
          rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T, h1, h2]
        · rintro ⟨A, B⟩ hAB
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
          rcases hAB with ⟨⟨hAT, hAc⟩, ⟨hBTc, hBc⟩⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]; intro x hxA hxB; exact Finset.mem_compl.mp (hBTc hxB) (hAT hxA)
          refine ⟨A ∪ B, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
            · have hinter : (A ∪ B) ∩ T = A := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                exact ⟨fun ⟨hx, hxT⟩ => hx.elim id (fun hxB => absurd hxT (Finset.mem_compl.mp (hBTc hxB))),
                  fun hxA => ⟨Or.inl hxA, hAT hxA⟩⟩
              rw [hinter, hAc]
          · ext x
            · simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨hx, hxT⟩ => hx.elim id (fun hxB => absurd hxT (Finset.mem_compl.mp (hBTc hxB))),
                fun hxA => ⟨Or.inl hxA, hAT hxA⟩⟩
            · simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun ⟨hx, hxT⟩ => hx.elim (fun hxA => absurd (hAT hxA) hxT) id,
                fun hxB => ⟨Or.inr hxB, Finset.mem_compl.mp (hBTc hxB)⟩⟩
      rw [hbij2, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin]
    rw [hcard]; push_cast; ring
  · rw [if_neg hrk, mul_zero]
    have hempty : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro S hS hEq
      have hle : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      have hcardS : S.card = k := (Finset.mem_powersetCard.mp hS).2; omega
    rw [hempty, Finset.card_empty]; simp

private def layerH85 (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool) (k l : ℕ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
    ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l),
      hInt (F x) y

private lemma card_layer_d8 (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k)).card = Nat.choose n k := by
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
    · intro S hS
      refine ⟨indicator S, ?_, supportOf_indicator S⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma abs_layerH85_le (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool) (k l : ℕ) :
    -((Nat.choose 8 k * Nat.choose 5 l : ℕ) : ℤ) ≤ layerH85 F k l ∧
      layerH85 F k l ≤ ((Nat.choose 8 k * Nat.choose 5 l : ℕ) : ℤ) := by
  unfold layerH85
  have hle1 : ∀ x y, hInt (F x) y ≤ 1 := fun x y => by cases hf : F x y <;> simp [hf, hInt, boolToInt]
  have hge1 : ∀ x y, (-1 : ℤ) ≤ hInt (F x) y := fun x y => by cases hf : F x y <;> simp [hf, hInt, boolToInt]
  have hub : ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l), hInt (F x) y ≤
      ∑ _x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
        ∑ _y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l), (1 : ℤ) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hle1 x y))
  have hlb : ∑ _x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
      ∑ _y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l), (-1 : ℤ) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
        ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l), hInt (F x) y :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hge1 x y))
  simp only [Finset.sum_const, nsmul_eq_mul, card_layer_d8] at hub hlb
  push_cast; constructor <;> linarith

private lemma eval_bind1_d8 {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (x : τ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) = MvPolynomial.eval (fun s => MvPolynomial.eval x (f s)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.eval_C,
      map_mul, MvPolynomial.eval_C, Finsupp.prod, map_prod, map_prod, map_prod]
    congr 1; apply Finset.prod_congr rfl; intro s _
    rw [map_pow, map_pow, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

private lemma walsh_orthogonality_d8_85
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (W : Fin 9 → Fin 6 → ℤ)
    (horth : ∀ (a : Fin 5) (b : Fin 6), 2 * a.val + b.val ≤ 8 →
      ∑ k : Fin 9, ∑ l : Fin 6, W k l * (krawSumD8 8 a.val k.val * krawSumD8 5 b.val l.val) = 0) :
    ∑ k : Fin 9, ∑ l : Fin 6, W k l * layerH85 F k.val l.val = 0 := by
  let toZ : (Fin 8 ⊕ Fin 5) → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ := fun v => MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X v)
  let Q : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ := 1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.bind₁ toZ P
  have hQ_deg : ∀ m ∈ Q.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8 := by
    let wd : ((Fin 8 ⊕ Fin 5) →₀ ℕ) → ℕ := fun m => (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j))
    have hwd_add : ∀ {p q : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d : ℕ},
        (∀ m ∈ p.support, wd m ≤ d) → (∀ m ∈ q.support, wd m ≤ d) → ∀ m ∈ (p + q).support, wd m ≤ d := by
      intro p q d hp hq m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hp m h
      · exact hq m h
    have hwd_smul : ∀ {p : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d : ℕ} (c : ℝ),
        (∀ m ∈ p.support, wd m ≤ d) → ∀ m ∈ (c • p).support, wd m ≤ d := by
      intro p d c hp m hm
      have hne : (c • p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
      exact hp m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    have hwd_mul : ∀ {p q : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d₁ d₂ : ℕ},
        (∀ m ∈ p.support, wd m ≤ d₁) → (∀ m ∈ q.support, wd m ≤ d₂) →
        ∀ m ∈ (p * q).support, wd m ≤ d₁ + d₂ := by
      intro p q d₁ d₂ hp hq m hm
      rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have h1 := hp m₁ hm₁; have h2 := hq m₂ hm₂
      have hs1 : ∑ i : Fin 8, 2 * (m₁ + m₂) (Sum.inl i) =
          (∑ i : Fin 8, 2 * m₁ (Sum.inl i)) + (∑ i : Fin 8, 2 * m₂ (Sum.inl i)) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp [mul_add]
      have hs2 : ∑ j : Fin 5, (m₁ + m₂) (Sum.inr j) =
          (∑ j : Fin 5, m₁ (Sum.inr j)) + (∑ j : Fin 5, m₂ (Sum.inr j)) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; simp
      dsimp only [wd] at h1 h2 ⊢; omega
    have hwd_C : ∀ (d : ℕ) (c : ℝ), ∀ m ∈ (MvPolynomial.C c : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ).support, wd m ≤ d := by
      intro d c m hm
      have hm0 : m = 0 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hne))])
      subst hm0; simp [wd]
    have hwd_pow : ∀ {p : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d : ℕ},
        (∀ m ∈ p.support, wd m ≤ d) → ∀ (e : ℕ), ∀ m ∈ (p ^ e).support, wd m ≤ d * e := by
      intro p d hp e; induction e with
      | zero => simpa [MvPolynomial.C_1] using hwd_C 0 (1 : ℝ)
      | succ k ih => rw [pow_succ, Nat.mul_succ]; exact hwd_mul ih hp
    have hwd_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ) (d : ℕ),
        (∀ x ∈ s, ∀ m ∈ (f x).support, wd m ≤ d) → ∀ m ∈ (∑ x ∈ s, f x).support, wd m ≤ d := by
      classical
      intro ι s f d hf
      induction s using Finset.induction_on with
      | empty => intro m hm; simp at hm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hwd_add (hf a (Finset.mem_insert_self a s)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    have hwd_prod : ∀ {ι : Type} (s : Finset ι) (d : ι → ℕ) (f : ι → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ),
        (∀ x ∈ s, ∀ m ∈ (f x).support, wd m ≤ d x) → ∀ m ∈ (∏ x ∈ s, f x).support, wd m ≤ ∑ x ∈ s, d x := by
      classical
      intro ι s d f hf
      induction s using Finset.induction_on with
      | empty => simpa [MvPolynomial.C_1] using hwd_C 0 (1 : ℝ)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact hwd_mul (hf a (Finset.mem_insert_self a s)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    let wt : (Fin 8 ⊕ Fin 5) → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
    have htoZ_wd : ∀ v : Fin 8 ⊕ Fin 5, ∀ m ∈ (toZ v).support, wd m ≤ wt v := by
      intro v
      have h1 : ∀ m ∈ (1 : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ).support, wd m ≤ wt v := by
        simpa [MvPolynomial.C_1] using hwd_C (wt v) (1 : ℝ)
      have hX : ∀ m ∈ (MvPolynomial.X v : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ).support, wd m ≤ wt v := by
        intro m hm
        have hm_eq : m = Finsupp.single v 1 := Finset.mem_singleton.mp (by simpa [MvPolynomial.support_X] using hm)
        subst hm_eq
        cases v with
        | inl i =>
          have hs1 : ∑ a : Fin 8, 2 * (Finsupp.single (Sum.inl i) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inl a) = 2 := by
            rw [Finset.sum_eq_single i]; · simp
            · intro a _ hne; simp [Finsupp.single_apply, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          have hs2 : ∑ b : Fin 5, (Finsupp.single (Sum.inl i) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inr b) = 0 :=
            Finset.sum_eq_zero (fun _ _ => by simp)
          dsimp only [wd, wt]; simp [hs1, hs2]
        | inr j =>
          have hs1 : ∑ a : Fin 8, 2 * (Finsupp.single (Sum.inr j) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inl a) = 0 :=
            Finset.sum_eq_zero (fun _ _ => by simp)
          have hs2 : ∑ b : Fin 5, (Finsupp.single (Sum.inr j) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inr b) = 1 := by
            rw [Finset.sum_eq_single j]; · simp
            · intro b _ hne; simp [Finsupp.single_apply, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ j) h
          dsimp only [wd, wt]; simp [hs1, hs2]
      have hsub : (1 : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ) - MvPolynomial.X v = 1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X v := by
        rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
      have hnegX : ∀ m ∈ (MvPolynomial.C (-1 : ℝ) * MvPolynomial.X v).support, wd m ≤ wt v := by
        intro m hm; have := hwd_mul (hwd_C 0 (-1 : ℝ)) hX m hm; omega
      have hsum1 : ∀ m ∈ (1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X v).support, wd m ≤ wt v :=
        hwd_add h1 hnegX
      intro m hm
      have hm' : m ∈ (MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X v)).support := by
        dsimp only [toZ] at hm; rwa [hsub] at hm
      have := hwd_mul (hwd_C 0 (1 / 2 : ℝ)) hsum1 m hm'; omega
    have hbind : ∀ m ∈ (MvPolynomial.bind₁ toZ P).support, wd m ≤ 8 := by
      have hPsum : MvPolynomial.bind₁ toZ P =
          ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * ∏ v ∈ m.support, (toZ v) ^ (m v) := by
        conv_lhs => rw [MvPolynomial.as_sum (p := P)]
        rw [map_sum]; apply Finset.sum_congr rfl; intro m _
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
        apply congrArg _; apply Finset.prod_congr rfl; intro v _; rw [map_pow, MvPolynomial.bind₁_X_right]
      rw [hPsum]
      refine hwd_sum P.support _ 8 (fun m hm => ?_)
      have hprod_le : ∀ m' ∈ (∏ v ∈ m.support, (toZ v) ^ (m v)).support, wd m' ≤ ∑ v ∈ m.support, wt v * m v :=
        hwd_prod m.support (fun v => wt v * m v) (fun v => (toZ v) ^ (m v)) (fun v _ => hwd_pow (htoZ_wd v) (m v))
      have hsum_wt : ∑ v ∈ m.support, wt v * m v = wd m := by
        have h1 : ∑ v ∈ m.support, wt v * m v = ∑ v : Fin 8 ⊕ Fin 5, wt v * m v :=
          Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
            have : m v = 0 := Finsupp.notMem_support_iff.mp hv; simp [this])
        rw [h1, Fintype.sum_sum_type]; simp [wt, wd]
      have hle8 : wd m ≤ 8 := hwdeg m hm
      intro m' hm'
      have hmul := hwd_mul (hwd_C 0 (P.coeff m)) hprod_le m' hm'
      omega
    have hQeq : Q = 1 + MvPolynomial.C (-2 : ℝ) * MvPolynomial.bind₁ toZ P := by
      dsimp only [Q]; rw [map_neg, neg_mul, sub_eq_add_neg]
    have hneg2 : ∀ m ∈ (MvPolynomial.C (-2 : ℝ) * MvPolynomial.bind₁ toZ P).support, wd m ≤ 8 := by
      intro m hm; have := hwd_mul (hwd_C 0 (-2 : ℝ)) hbind m hm; omega
    rw [hQeq]
    exact hwd_add (by simpa [MvPolynomial.C_1] using hwd_C 8 (1 : ℝ)) hneg2
  have hQ_eval : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) Q =
        (hInt (F x) y : ℝ) := by
    intro x y; dsimp only [Q]; rw [map_sub, map_one, map_mul, MvPolynomial.eval_C, eval_bind1_d8]
    have harg : (fun v : Fin 8 ⊕ Fin 5 =>
        MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) (toZ v)) =
        Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) := by
      funext v; cases v with
      | inl i =>
        dsimp only [toZ]; rw [map_mul, MvPolynomial.eval_C, map_sub, map_one, MvPolynomial.eval_X, Sum.elim_inl]
        by_cases hxi : x i = true <;> simp [hxi, boolToReal] <;> norm_num
      | inr j =>
        dsimp only [toZ]; rw [map_mul, MvPolynomial.eval_C, map_sub, map_one, MvPolynomial.eval_X, Sum.elim_inr]
        by_cases hyj : y j = true <;> simp [hyj, boolToReal] <;> norm_num
    rw [harg, hrep x y]
    unfold hInt boolToInt boolToReal
    cases F x y <;> norm_num
  apply Int.cast_injective (α := ℝ); rw [Int.cast_zero]
  have hcast :
      ((∑ k : Fin 9, ∑ l : Fin 6, W k l * layerH85 F k.val l.val : ℤ) : ℝ) =
      ∑ m ∈ Q.support, Q.coeff m *
        (∑ k : Fin 9, ∑ l : Fin 6, (W k l : ℝ) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k.val),
            ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m 1)) := by
    push_cast
    have hstep : ∀ k : Fin 9, ∀ l : Fin 6,
        (layerH85 F k.val l.val : ℝ) =
        ∑ m ∈ Q.support, Q.coeff m *
          ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k.val),
            ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m 1) := by
      intro k l; unfold layerH85; push_cast
      have he : ∀ x y, (hInt (F x) y : ℝ) =
          ∑ m ∈ Q.support, Q.coeff m *
            MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m 1) := by
        intro x y; rw [← hQ_eval x y]
        conv_lhs => rw [MvPolynomial.as_sum (p := Q)]
        rw [map_sum]; apply Finset.sum_congr rfl; intro m _
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_C, one_mul]
      simp_rw [he]; rw [Finset.sum_comm]
      trans ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k.val),
          ∑ m ∈ Q.support, Q.coeff m *
            ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m 1)
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _; rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _; rw [← Finset.mul_sum]
    have hstep2 : ∀ k : Fin 9,
        ∑ l : Fin 6, (W k l : ℝ) * (layerH85 F k.val l.val : ℝ) =
        ∑ m ∈ Q.support, ∑ l : Fin 6, (W k l : ℝ) * (Q.coeff m *
          ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k.val),
            ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m 1)) := by
      intro k
      have h1 : ∀ l : Fin 6, (W k l : ℝ) * (layerH85 F k.val l.val : ℝ) =
          ∑ m ∈ Q.support, (W k l : ℝ) * (Q.coeff m *
            ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k.val),
              ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l.val),
                MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                  (MvPolynomial.monomial m 1)) := by
        intro l; rw [hstep k l, Finset.mul_sum]
      simp_rw [h1]; exact Finset.sum_comm
    simp_rw [hstep2]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
  rw [hcast]
  apply Finset.sum_eq_zero; intro m hm
  let Th : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => m (Sum.inl i) % 2 = 1)
  let Tl : Finset (Fin 5) := Finset.univ.filter (fun j : Fin 5 => m (Sum.inr j) % 2 = 1)
  have hmon : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
        (MvPolynomial.monomial m 1) = (walshSign Th x : ℝ) * (walshSign Tl y : ℝ) := by
    intro x y; rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    have hprod_all :
        ∏ v ∈ m.support, (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1) v) ^ m v =
        ∏ v : Fin 8 ⊕ Fin 5, (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1) v) ^ m v :=
      Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
    rw [hprod_all, Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]; congr 1
    · symm; unfold walshSign; push_cast; dsimp only [Th]; rw [Finset.prod_filter]
      apply Finset.prod_congr rfl; intro i _; cases x i
      · simp
      · simp only [↓reduceIte]
        rcases Nat.even_or_odd (m (Sum.inl i)) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [if_neg (by omega), hr, ← two_mul, pow_mul]; norm_num
        · rw [if_pos (by omega), hr, pow_succ, pow_mul]; norm_num
    · symm; unfold walshSign; push_cast; dsimp only [Tl]; rw [Finset.prod_filter]
      apply Finset.prod_congr rfl; intro j _; cases y j
      · simp
      · simp only [↓reduceIte]
        rcases Nat.even_or_odd (m (Sum.inr j)) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [if_neg (by omega), hr, ← two_mul, pow_mul]; norm_num
        · rw [if_pos (by omega), hr, pow_succ, pow_mul]; norm_num
  have hdeg_T : 2 * Th.card + Tl.card ≤ 8 := by
    have h1 : 2 * Th.card ≤ ∑ i : Fin 8, 2 * m (Sum.inl i) := by
      calc 2 * Th.card = ∑ _ ∈ Th, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ Th, 2 * m (Sum.inl i) := Finset.sum_le_sum (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega)
        _ ≤ ∑ i : Fin 8, 2 * m (Sum.inl i) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h2 : Tl.card ≤ ∑ j : Fin 5, m (Sum.inr j) := by
      calc Tl.card = ∑ _ ∈ Tl, 1 := by simp
        _ ≤ ∑ j ∈ Tl, m (Sum.inr j) := Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
        _ ≤ ∑ j : Fin 5, m (Sum.inr j) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hQ := hQ_deg m hm; omega
  have ha_lt : Th.card < 5 := by omega
  have hb_lt : Tl.card < 6 := by have := Finset.card_le_univ Tl; rw [Fintype.card_fin] at this; omega
  have hzero_m :
      (∑ k : Fin 9, ∑ l : Fin 6, (W k l : ℝ) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k.val),
          ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m 1)) = 0 := by
    simp_rw [hmon, ← Finset.mul_sum, ← Finset.sum_mul]
    have hrew : ∀ k : Fin 9, ∀ l : Fin 6,
        (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k.val), (walshSign Th x : ℝ)) *
        (∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = l.val), (walshSign Tl y : ℝ)) =
        ((krawSumD8 8 Th.card k.val * krawSumD8 5 Tl.card l.val : ℤ) : ℝ) := by
      intro k l
      have h1 := congrArg (Int.cast (R := ℝ)) (sum_layer_walshSign_d8 Th k.val)
      have h2 := congrArg (Int.cast (R := ℝ)) (sum_layer_walshSign_d8 Tl l.val)
      push_cast at h1 h2 ⊢; rw [h1, h2]
    simp_rw [hrew]
    have h0 := congrArg (Int.cast (R := ℝ)) (horth ⟨Th.card, ha_lt⟩ ⟨Tl.card, hb_lt⟩ hdeg_T)
    push_cast at h0 ⊢; exact h0
  rw [hzero_m, mul_zero]

private def dualD8H20 (k : Fin 9) (l : Fin 6) : ℤ :=
  match k.val, l.val with
  | 0, 0 => -10332
  | 0, 1 => 1080
  | 0, 2 => -60
  | 0, 5 => 252
  | 1, 0 => 3420
  | 1, 1 => -210
  | 1, 5 => -45
  | 2, 0 => -700
  | 3, 2 => 3
  | 4, 1 => 12
  | 5, 0 => 52
  | 5, 5 => 3
  | 7, 1 => -30
  | 7, 2 => -45
  | 8, 0 => -340
  | 8, 2 => 252
  | 8, 5 => -60
  | _, _ => 0

private def dualD8H11 (k : Fin 9) (l : Fin 6) : ℤ :=
  match k.val, l.val with
  | 0, 0 => -8946
  | 0, 1 => 1080
  | 0, 2 => -70
  | 0, 5 => 126
  | 1, 0 => 2925
  | 1, 1 => -210
  | 2, 0 => -590
  | 2, 5 => -10
  | 3, 2 => 4
  | 4, 1 => 12
  | 5, 0 => 41
  | 5, 5 => 4
  | 6, 2 => -10
  | 7, 1 => -30
  | 8, 0 => -230
  | 8, 2 => 126
  | 8, 5 => -70
  | _, _ => 0

private lemma dualD8H20_orth :
    ∀ (a : Fin 5) (b : Fin 6), 2 * a.val + b.val ≤ 8 →
      ∑ k : Fin 9, ∑ l : Fin 6, dualD8H20 k l * (krawSumD8 8 a.val k.val * krawSumD8 5 b.val l.val) = 0 := by
  decide

private lemma dualD8H11_orth :
    ∀ (a : Fin 5) (b : Fin 6), 2 * a.val + b.val ≤ 8 →
      ∑ k : Fin 9, ∑ l : Fin 6, dualD8H11 k l * (krawSumD8 8 a.val k.val * krawSumD8 5 b.val l.val) = 0 := by
  decide

private lemma sum_dualD8H20_eq (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool) :
    ∑ k : Fin 9, ∑ l : Fin 6, dualD8H20 k l * layerH85 F k.val l.val =
    (-10332 : ℤ) * layerH85 F 0 0 +
    (1080 : ℤ) * layerH85 F 0 1 +
    (-60 : ℤ) * layerH85 F 0 2 +
    (252 : ℤ) * layerH85 F 0 5 +
    (3420 : ℤ) * layerH85 F 1 0 +
    (-210 : ℤ) * layerH85 F 1 1 +
    (-45 : ℤ) * layerH85 F 1 5 +
    (-700 : ℤ) * layerH85 F 2 0 +
    (3 : ℤ) * layerH85 F 3 2 +
    (12 : ℤ) * layerH85 F 4 1 +
    (52 : ℤ) * layerH85 F 5 0 +
    (3 : ℤ) * layerH85 F 5 5 +
    (-30 : ℤ) * layerH85 F 7 1 +
    (-45 : ℤ) * layerH85 F 7 2 +
    (-340 : ℤ) * layerH85 F 8 0 +
    (252 : ℤ) * layerH85 F 8 2 +
    (-60 : ℤ) * layerH85 F 8 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, dualD8H20]
  ring

private lemma sum_dualD8H11_eq (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool) :
    ∑ k : Fin 9, ∑ l : Fin 6, dualD8H11 k l * layerH85 F k.val l.val =
    (-8946 : ℤ) * layerH85 F 0 0 +
    (1080 : ℤ) * layerH85 F 0 1 +
    (-70 : ℤ) * layerH85 F 0 2 +
    (126 : ℤ) * layerH85 F 0 5 +
    (2925 : ℤ) * layerH85 F 1 0 +
    (-210 : ℤ) * layerH85 F 1 1 +
    (-590 : ℤ) * layerH85 F 2 0 +
    (-10 : ℤ) * layerH85 F 2 5 +
    (4 : ℤ) * layerH85 F 3 2 +
    (12 : ℤ) * layerH85 F 4 1 +
    (41 : ℤ) * layerH85 F 5 0 +
    (4 : ℤ) * layerH85 F 5 5 +
    (-10 : ℤ) * layerH85 F 6 2 +
    (-30 : ℤ) * layerH85 F 7 1 +
    (-230 : ℤ) * layerH85 F 8 0 +
    (126 : ℤ) * layerH85 F 8 2 +
    (-70 : ℤ) * layerH85 F 8 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, dualD8H11]
  ring

private lemma layerH85_00 (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (h0 : F (fun _ => false) (fun _ => false) = false) :
    layerH85 F 0 0 = 1 := by
  unfold layerH85
  have hf8 : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 0) = {fun _ => false} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro hx; funext i; cases h : x i
      · rfl
      · exfalso; have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩; rw [hx] at this; simp at this
    · intro hx; subst hx; ext i; simp [supportOf]
  have hf5 : Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = 0) = {fun _ => false} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro hy; funext j; cases h : y j
      · rfl
      · exfalso; have : j ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩; rw [hy] at this; simp at this
    · intro hy; subst hy; ext j; simp [supportOf]
  rw [hf8, hf5]; simp [h0, hInt, boolToInt]

private lemma layerH85_10 (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (h1h : ∀ i : Fin 8, F (fun a => decide (a = i)) (fun _ => false) = true) :
    layerH85 F 1 0 = -8 := by
  unfold layerH85
  have hf5 : Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = 0) = {fun _ => false} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro hy; funext j; cases h : y j
      · rfl
      · exfalso; have : j ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩; rw [hy] at this; simp at this
    · intro hy; subst hy; ext j; simp [supportOf]
  rw [hf5]
  have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1),
      ∑ y ∈ ({fun _ => false} : Finset (Fin 5 → Bool)), hInt (F x) y = (-1 : ℤ) := by
    intro x hx; rw [Finset.sum_singleton]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2
    have hxeq : x = fun a => decide (a = i) := by
      funext a
      have : a ∈ ({i} : Finset (Fin 8)) ↔ x a = true := by rw [← hi]; simp [supportOf]
      simp only [Finset.mem_singleton] at this; cases hxa : x a <;> simp_all
    rw [hxeq]; unfold hInt boolToInt; rw [h1h i]; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_layer_d8]; norm_num

private lemma layerH85_01 (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (h1l : ∀ j : Fin 5, F (fun _ => false) (fun b => decide (b = j)) = true) :
    layerH85 F 0 1 = -5 := by
  unfold layerH85
  have hf8 : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 0) = {fun _ => false} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro hx; funext i; cases h : x i
      · rfl
      · exfalso; have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩; rw [hx] at this; simp at this
    · intro hx; subst hx; ext i; simp [supportOf]
  rw [hf8, Finset.sum_singleton]
  have h1 : ∀ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = 1),
      hInt (F (fun _ => false)) y = (-1 : ℤ) := by
    intro y hy
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy).2
    have hyeq : y = fun b => decide (b = j) := by
      funext b
      have : b ∈ ({j} : Finset (Fin 5)) ↔ y b = true := by rw [← hj]; simp [supportOf]
      simp only [Finset.mem_singleton] at this; cases hyb : y b <;> simp_all
    rw [hyeq]; unfold hInt boolToInt; rw [h1l j]; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_layer_d8]; norm_num

private lemma layerH85_20_eq (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool) :
    layerH85 F 2 0 = 28 - 2 * ((Finset.univ.filter (fun x : Fin 8 → Bool =>
      (supportOf x).card = 2 ∧ F x (fun _ => false) = true)).card : ℤ) := by
  unfold layerH85
  have hf5 : Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = 0) = {fun _ => false} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro hy; funext j; cases h : y j
      · rfl
      · exfalso; have : j ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩; rw [hy] at this; simp at this
    · intro hy; subst hy; ext j; simp [supportOf]
  rw [hf5]; simp only [Finset.sum_singleton]
  have h1 : ∀ x : Fin 8 → Bool, hInt (F x) (fun _ => false) = 1 - 2 * (if F x (fun _ => false) = true then (1 : ℤ) else 0) := by
    intro x; unfold hInt boolToInt; cases F x (fun _ => false) <;> norm_num
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, card_layer_d8, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_filter]
  norm_num [Nat.choose]

private lemma layerH85_11_eq (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool) :
    layerH85 F 1 1 = 40 - 2 * ((Finset.univ.filter (fun p : Fin 8 × Fin 5 =>
      F (fun a => decide (a = p.1)) (fun b => decide (b = p.2)) = true)).card : ℤ) := by
  unfold layerH85
  have h1 : ∀ x y, hInt (F x) y = 1 - 2 * (if F x y = true then (1 : ℤ) else 0) := by
    intro x y; unfold hInt boolToInt; cases F x y <;> norm_num
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hc : ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1),
      ∑ _y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = 1), (1 : ℤ) = 40 := by
    simp only [Finset.sum_const, card_layer_d8]; norm_num
  rw [hc]; congr 1; congr 1
  have hbij8 : ∀ g : (Fin 8 → Bool) → ℤ,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1), g x =
      ∑ i : Fin 8, g (fun a => decide (a = i)) := by
    intro g; symm
    refine Finset.sum_bij (fun i _ => fun a => decide (a = i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have : supportOf (fun a : Fin 8 => decide (a = i)) = {i} := by ext a; simp [supportOf]
      rw [this]; simp
    · intro i₁ _ i₂ _ hEq; have := congrFun hEq i₁; simp at this; exact this
    · intro x hx
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2
      refine ⟨i, Finset.mem_univ i, ?_⟩
      funext a; have : a ∈ ({i} : Finset (Fin 8)) ↔ x a = true := by rw [← hi]; simp [supportOf]
      simp only [Finset.mem_singleton] at this; cases hxa : x a <;> simp_all
  have hbij5 : ∀ g : (Fin 5 → Bool) → ℤ,
      ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = 1), g y =
      ∑ j : Fin 5, g (fun b => decide (b = j)) := by
    intro g; symm
    refine Finset.sum_bij (fun j _ => fun b => decide (b = j)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have : supportOf (fun b : Fin 5 => decide (b = j)) = {j} := by ext b; simp [supportOf]
      rw [this]; simp
    · intro j₁ _ j₂ _ hEq; have := congrFun hEq j₁; simp at this; exact this
    · intro y hy
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy).2
      refine ⟨j, Finset.mem_univ j, ?_⟩
      funext b; have : b ∈ ({j} : Finset (Fin 5)) ↔ y b = true := by rw [← hj]; simp [supportOf]
      simp only [Finset.mem_singleton] at this; cases hyb : y b <;> simp_all
  rw [hbij8]; simp_rw [hbij5]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma d8_85_forced_layer_bounds_split
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (h0 : F (fun _ => false) (fun _ => false) = false)
    (h1h : ∀ i : Fin 8, F (fun a => decide (a = i)) (fun _ => false) = true)
    (h1l : ∀ j : Fin 5, F (fun _ => false) (fun b => decide (b = j)) = true) :
    26 ≤ (Finset.univ.filter (fun x : Fin 8 → Bool =>
      (supportOf x).card = 2 ∧ F x (fun _ => false) = true)).card ∧
    34 ≤ (Finset.univ.filter (fun p : Fin 8 × Fin 5 =>
      F (fun a => decide (a = p.1)) (fun b => decide (b = p.2)) = true)).card := by
  have h00 := layerH85_00 F h0
  have h10 := layerH85_10 F h1h
  have h01 := layerH85_01 F h1l
  have hL20_le : layerH85 F 2 0 ≤ -24 := by
    have hO20 := walsh_orthogonality_d8_85 F P hwdeg hrep dualD8H20 dualD8H20_orth
    rw [sum_dualD8H20_eq] at hO20
    have hb02 := abs_layerH85_le F 0 2; have hb05 := abs_layerH85_le F 0 5
    have hb11 := abs_layerH85_le F 1 1; have hb15 := abs_layerH85_le F 1 5
    have hb32 := abs_layerH85_le F 3 2; have hb41 := abs_layerH85_le F 4 1
    have hb50 := abs_layerH85_le F 5 0; have hb55 := abs_layerH85_le F 5 5
    have hb71 := abs_layerH85_le F 7 1; have hb72 := abs_layerH85_le F 7 2
    have hb80 := abs_layerH85_le F 8 0; have hb82 := abs_layerH85_le F 8 2
    have hb85 := abs_layerH85_le F 8 5
    norm_num [Nat.choose] at hb02 hb05 hb11 hb15 hb32 hb41 hb50 hb55 hb71 hb72 hb80 hb82 hb85
    linarith only [hO20, h00, h10, h01, hb02.1, hb02.2, hb05.1, hb05.2, hb11.1, hb11.2, hb15.1, hb15.2,
      hb32.1, hb32.2, hb41.1, hb41.2, hb50.1, hb50.2, hb55.1, hb55.2,
      hb71.1, hb71.2, hb72.1, hb72.2, hb80.1, hb80.2, hb82.1, hb82.2, hb85.1, hb85.2]
  have hL11_le : 3 * layerH85 F 1 1 ≤ -80 := by
    have hO11 := walsh_orthogonality_d8_85 F P hwdeg hrep dualD8H11 dualD8H11_orth
    rw [sum_dualD8H11_eq] at hO11
    have hb02 := abs_layerH85_le F 0 2; have hb05 := abs_layerH85_le F 0 5
    have hb20 := abs_layerH85_le F 2 0; have hb25 := abs_layerH85_le F 2 5
    have hb32 := abs_layerH85_le F 3 2; have hb41 := abs_layerH85_le F 4 1
    have hb50 := abs_layerH85_le F 5 0; have hb55 := abs_layerH85_le F 5 5
    have hb62 := abs_layerH85_le F 6 2; have hb71 := abs_layerH85_le F 7 1
    have hb80 := abs_layerH85_le F 8 0; have hb82 := abs_layerH85_le F 8 2
    have hb85 := abs_layerH85_le F 8 5
    norm_num [Nat.choose] at hb02 hb05 hb20 hb25 hb32 hb41 hb50 hb55 hb62 hb71 hb80 hb82 hb85
    linarith only [hO11, h00, h10, h01, hb02.1, hb02.2, hb05.1, hb05.2, hb20.1, hb20.2, hb25.1, hb25.2,
      hb32.1, hb32.2, hb41.1, hb41.2, hb50.1, hb50.2, hb55.1, hb55.2,
      hb62.1, hb62.2, hb71.1, hb71.2, hb80.1, hb80.2, hb82.1, hb82.2, hb85.1, hb85.2]
  have h20eq := layerH85_20_eq F
  have h11eq := layerH85_11_eq F
  constructor <;> omega

private def fin13Equiv85 : Fin 13 ≃ Fin 8 ⊕ Fin 5 where
  toFun i := if h : i.val < 8 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 8, by omega⟩
  invFun s := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨j.val + 8, by omega⟩) s
  left_inv i := by
    by_cases h : i.val < 8
    · simp [h]
    · ext; simp [h]; omega
  right_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
      have hn : ¬ (j.val + 8 < 8) := by omega
      simp [hn]

private lemma split_d8_poly
    (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8)
    (hrep : ∀ x : Fin 13 → Bool,
      MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) :
    let F85 : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool :=
      fun x y => F (fun i => Sum.elim x y (fin13Equiv85 i))
    ∃ P85 : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ,
      (∀ m ∈ P85.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8) ∧
      (∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
        MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P85 =
          boolToReal (F85 x y)) := by
  dsimp only
  let P85 : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ := MvPolynomial.rename fin13Equiv85 P
  refine ⟨P85, ?_, ?_⟩
  · intro m hm
    have hcoeff : P85.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    let m0 : Fin 13 →₀ ℕ := m.comapDomain fin13Equiv85 fin13Equiv85.injective.injOn
    have hm0_eq : Finsupp.mapDomain fin13Equiv85 m0 = m := by
      exact Finsupp.mapDomain_comapDomain fin13Equiv85 fin13Equiv85.injective m
        (fun s _ => Set.mem_range.mpr ⟨fin13Equiv85.symm s, fin13Equiv85.apply_symm_apply s⟩)
    have hcm : P85.coeff m = P.coeff m0 := by
      dsimp only [P85]; rw [← hm0_eq, MvPolynomial.coeff_rename_mapDomain _ fin13Equiv85.injective]
    have hw := hwdeg m0 (MvPolynomial.mem_support_iff.mpr (hcm ▸ hcoeff))
    have hsum_eq : (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) =
        ∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m0 i := by
      trans ∑ s : Fin 8 ⊕ Fin 5, Sum.elim (fun i : Fin 8 => 2 * m (Sum.inl i)) (fun j : Fin 5 => m (Sum.inr j)) s
      · rw [Fintype.sum_sum_type]; rfl
      · rw [← Equiv.sum_comp fin13Equiv85]
        apply Finset.sum_congr rfl; intro i _
        have hmi : m (fin13Equiv85 i) = m0 i := rfl
        by_cases h : i.val < 8
        · have he : fin13Equiv85 i = Sum.inl ⟨i.val, h⟩ := by simp [fin13Equiv85, h]
          rw [he, Sum.elim_inl, if_pos h, ← he, hmi]
        · have he : fin13Equiv85 i = Sum.inr ⟨i.val - 8, by omega⟩ := by simp [fin13Equiv85, h]
          rw [he, Sum.elim_inr, if_neg h, one_mul, ← he, hmi]
    omega
  · intro x y; dsimp only [P85]; rw [MvPolynomial.eval_rename]
    have harg : (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) ∘ fin13Equiv85) =
        fun i : Fin 13 => if Sum.elim x y (fin13Equiv85 i) then (1 : ℝ) else 0 := by
      funext i; dsimp only [Function.comp]
      cases h : fin13Equiv85 i with
      | inl a => simp only [Sum.elim_inl, boolToReal]; rfl
      | inr b => simp only [Sum.elim_inr, boolToReal]; rfl
    rw [harg, hrep]
    cases F (fun i => Sum.elim x y (fin13Equiv85 i)) <;> simp [boolToReal]

/-- **Forced Layer Bounds for `D = 8, w = (2^8, 1^5)` (`S_{2,0} ≥ 26`, `S_{1,1} ≥ 34`)**:
End-to-end pure-integer theorem from a raw real polynomial of weighted degree `≤ 8`. -/
theorem d8_2x8_1x5_forced_layer_bounds_raw :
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
  intro F P hwdeg hrep h0 h1
  let F85 : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool :=
    fun x y => F (fun i => Sum.elim x y (fin13Equiv85 i))
  obtain ⟨P85, hwP85, hrepP85⟩ := split_d8_poly F P hwdeg hrep
  have h0' : F85 (fun _ => false) (fun _ => false) = false := by
    dsimp only [F85]
    have : (fun i : Fin 13 => Sum.elim (fun _ : Fin 8 => false) (fun _ : Fin 5 => false) (fin13Equiv85 i)) =
        fun _ => false := by funext i; cases fin13Equiv85 i <;> rfl
    rw [this]; exact h0
  have h1h' : ∀ i : Fin 8, F85 (fun a => decide (a = i)) (fun _ => false) = true := by
    intro i; dsimp only [F85]
    have : (fun k : Fin 13 => Sum.elim (fun a : Fin 8 => decide (a = i)) (fun _ : Fin 5 => false) (fin13Equiv85 k)) =
        fun k : Fin 13 => decide (k = ⟨i.val, by omega⟩) := by
      funext k; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hk <;> simp [Fin.ext_iff]; omega
    rw [this]; exact h1 ⟨i.val, by omega⟩
  have h1l' : ∀ j : Fin 5, F85 (fun _ => false) (fun b => decide (b = j)) = true := by
    intro j; dsimp only [F85]
    have : (fun k : Fin 13 => Sum.elim (fun _ : Fin 8 => false) (fun b : Fin 5 => decide (b = j)) (fin13Equiv85 k)) =
        fun k : Fin 13 => decide (k = ⟨j.val + 8, by omega⟩) := by
      funext k; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hk <;> simp [Fin.ext_iff] <;> omega
    rw [this]; exact h1 ⟨j.val + 8, by omega⟩
  have hmain := d8_85_forced_layer_bounds_split F85 P85 hwP85 hrepP85 h0' h1h' h1l'
  have heq1 :
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (supportOf x).card = 2 ∧ F85 x (fun _ => false) = true)) =
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 2 ∧
        F (fun k : Fin 13 => if h : k.val < 8 then x ⟨k.val, h⟩ else false) = true)) := by
    ext x; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, supportOf, F85]
    apply and_congr_right; intro _
    have hfe : F (fun i => Sum.elim x (fun _ => false) (fin13Equiv85 i)) =
        F (fun k : Fin 13 => if h : k.val < 8 then x ⟨k.val, h⟩ else false) := by
      apply congrArg F; funext k; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs <;> rfl
    rw [hfe]
  have heq2 :
      (Finset.univ.filter (fun p : Fin 8 × Fin 5 =>
        F85 (fun a => decide (a = p.1)) (fun b => decide (b = p.2)) = true)) =
      (Finset.univ.filter (fun p : Fin 8 × Fin 5 =>
        F (fun k : Fin 13 => decide (k.val = p.1.val ∨ k.val = p.2.val + 8)) = true)) := by
    ext p; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, F85]
    have hfe : F (fun i => Sum.elim (fun a => decide (a = p.1)) (fun b => decide (b = p.2)) (fin13Equiv85 i)) =
        F (fun k : Fin 13 => decide (k.val = p.1.val ∨ k.val = p.2.val + 8)) := by
      apply congrArg F; funext k; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hk
      · simp only [Sum.elim_inl, Fin.ext_iff]; by_cases h1' : k.val = p.1.val <;> simp [h1']; omega
      · simp only [Sum.elim_inr, Fin.ext_iff]; by_cases h2' : k.val - 8 = p.2.val <;> simp [h2'] <;> omega
    rw [hfe]
  rw [← heq1, ← heq2]
  exact hmain

/-! ### Part 3: Light-Only Evenization, Slice Möbius–Parseval Rigidity, and Three-Profile Reduction (`S_2(F_0) = 28`) -/

set_option maxHeartbeats 600000 in
private lemma light_evenization_d8
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (h0 : F (fun _ => false) (fun _ => false) = false)
    (h1h : ∀ i : Fin 8, F (fun a => decide (a = i)) (fun _ => false) = true)
    (h1l : ∀ j : Fin 5, F (fun _ => false) (fun b => decide (b = j)) = true)
    (k : Fin 5) (hk : F (fun _ => false) (fun b => decide (b ≠ k)) = true) :
    ∃ (Fev : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool) (Pev : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ),
      (∀ m ∈ Pev.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8) ∧
      (∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
        MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) Pev =
          boolToReal (Fev x y)) ∧
      Fev (fun _ => false) (fun _ => false) = false ∧
      (∀ i : Fin 8, Fev (fun a => decide (a = i)) (fun _ => false) = true) ∧
      (∀ j : Fin 5, Fev (fun _ => false) (fun b => decide (b = j)) = true) ∧
      (∀ x y, Fev x (fun b => !y b) = Fev x y) ∧
      (∀ x, Fev x (fun _ => false) = F x (fun _ => false)) := by
  let Fev : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool :=
    fun x y => if y k then F x (fun b => !y b) else F x y
  let wd : ((Fin 8 ⊕ Fin 5) →₀ ℕ) → ℕ := fun m => (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j))
  have hwd_add : ∀ {p q : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d : ℕ},
      (∀ m ∈ p.support, wd m ≤ d) → (∀ m ∈ q.support, wd m ≤ d) → ∀ m ∈ (p + q).support, wd m ≤ d := by
    intro p q d hp hq m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  have hwd_smul : ∀ {p : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d : ℕ} (c : ℝ),
      (∀ m ∈ p.support, wd m ≤ d) → ∀ m ∈ (c • p).support, wd m ≤ d := by
    intro p d c hp m hm
    have hne : (c • p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
    exact hp m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  have hwd_mul : ∀ {p q : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d₁ d₂ : ℕ},
      (∀ m ∈ p.support, wd m ≤ d₁) → (∀ m ∈ q.support, wd m ≤ d₂) →
      ∀ m ∈ (p * q).support, wd m ≤ d₁ + d₂ := by
    intro p q d₁ d₂ hp hq m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have h1 := hp m₁ hm₁; have h2 := hq m₂ hm₂
    have hs1 : ∑ i : Fin 8, 2 * (m₁ + m₂) (Sum.inl i) =
        (∑ i : Fin 8, 2 * m₁ (Sum.inl i)) + (∑ i : Fin 8, 2 * m₂ (Sum.inl i)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp [mul_add]
    have hs2 : ∑ j : Fin 5, (m₁ + m₂) (Sum.inr j) =
        (∑ j : Fin 5, m₁ (Sum.inr j)) + (∑ j : Fin 5, m₂ (Sum.inr j)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; simp
    dsimp only [wd] at h1 h2 ⊢; omega
  have hwd_C : ∀ (d : ℕ) (c : ℝ), ∀ m ∈ (MvPolynomial.C c : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ).support, wd m ≤ d := by
    intro d c m hm
    have hm0 : m = 0 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hne))])
    subst hm0; simp [wd]
  have hwd_X : ∀ v : Fin 8 ⊕ Fin 5, ∀ m ∈ (MvPolynomial.X v : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ).support,
      wd m ≤ Sum.elim (fun _ => 2) (fun _ => 1) v := by
    intro v m hm
    have hm_eq : m = Finsupp.single v 1 := Finset.mem_singleton.mp (by simpa [MvPolynomial.support_X] using hm)
    subst hm_eq
    cases v with
    | inl i =>
      have hs1 : ∑ a : Fin 8, 2 * (Finsupp.single (Sum.inl i) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inl a) = 2 := by
        rw [Finset.sum_eq_single i]; · simp
        · intro a _ hne; simp [Finsupp.single_apply, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hs2 : ∑ b : Fin 5, (Finsupp.single (Sum.inl i) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inr b) = 0 :=
        Finset.sum_eq_zero (fun _ _ => by simp)
      dsimp only [wd]; simp [hs1, hs2]
    | inr j =>
      have hs1 : ∑ a : Fin 8, 2 * (Finsupp.single (Sum.inr j) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inl a) = 0 :=
        Finset.sum_eq_zero (fun _ _ => by simp)
      have hs2 : ∑ b : Fin 5, (Finsupp.single (Sum.inr j) 1 : (Fin 8 ⊕ Fin 5) →₀ ℕ) (Sum.inr b) = 1 := by
        rw [Finset.sum_eq_single j]; · simp
        · intro b _ hne; simp [Finsupp.single_apply, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      dsimp only [wd]; simp [hs1, hs2]
  have hwd_pow : ∀ {p : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ} {d : ℕ},
      (∀ m ∈ p.support, wd m ≤ d) → ∀ (e : ℕ), ∀ m ∈ (p ^ e).support, wd m ≤ d * e := by
    intro p d hp e; induction e with
    | zero => simpa [MvPolynomial.C_1] using hwd_C 0 (1 : ℝ)
    | succ r ih => rw [pow_succ, Nat.mul_succ]; exact hwd_mul ih hp
  have hwd_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ) (d : ℕ),
      (∀ x ∈ s, ∀ m ∈ (f x).support, wd m ≤ d) → ∀ m ∈ (∑ x ∈ s, f x).support, wd m ≤ d := by
    classical
    intro ι s f d hf
    induction s using Finset.induction_on with
    | empty => intro m hm; simp at hm
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hwd_add (hf a (Finset.mem_insert_self a s)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  have hwd_prod : ∀ {ι : Type} (s : Finset ι) (d : ι → ℕ) (f : ι → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ),
      (∀ x ∈ s, ∀ m ∈ (f x).support, wd m ≤ d x) → ∀ m ∈ (∏ x ∈ s, f x).support, wd m ≤ ∑ x ∈ s, d x := by
    classical
    intro ι s d f hf
    induction s using Finset.induction_on with
    | empty => simpa [MvPolynomial.C_1] using hwd_C 0 (1 : ℝ)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact hwd_mul (hf a (Finset.mem_insert_self a s)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  let toZ : (Fin 8 ⊕ Fin 5) → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ :=
    Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) (fun j => MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X (Sum.inr j)))
  let toY : (Fin 8 ⊕ Fin 5) → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ :=
    Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) (fun j => 1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inr j))
  have hbind_pres : ∀ (sub : (Fin 8 ⊕ Fin 5) → MvPolynomial (Fin 8 ⊕ Fin 5) ℝ) (q : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ) (D : ℕ),
      (∀ v, ∀ m ∈ (sub v).support, wd m ≤ Sum.elim (fun _ => 2) (fun _ => 1) v) →
      (∀ m ∈ q.support, wd m ≤ D) → ∀ m ∈ (MvPolynomial.bind₁ sub q).support, wd m ≤ D := by
    intro sub q D hsub hq
    have hqsum : MvPolynomial.bind₁ sub q =
        ∑ m ∈ q.support, MvPolynomial.C (q.coeff m) * ∏ v ∈ m.support, (sub v) ^ (m v) := by
      conv_lhs => rw [MvPolynomial.as_sum (p := q)]
      rw [map_sum]; apply Finset.sum_congr rfl; intro m _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
      apply congrArg _; apply Finset.prod_congr rfl; intro v _; rw [map_pow, MvPolynomial.bind₁_X_right]
    rw [hqsum]
    refine hwd_sum q.support _ D (fun m hm => ?_)
    have hprod_le := hwd_prod m.support (fun v => Sum.elim (fun _ => 2) (fun _ => 1) v * m v)
      (fun v => (sub v) ^ (m v)) (fun v _ => hwd_pow (hsub v) (m v))
    have hsum_wt : ∑ v ∈ m.support, Sum.elim (fun _ => 2) (fun _ => 1) v * m v = wd m := by
      have h1 : ∑ v ∈ m.support, Sum.elim (fun _ => 2) (fun _ => 1) v * m v =
          ∑ v : Fin 8 ⊕ Fin 5, Sum.elim (fun _ => 2) (fun _ => 1) v * m v :=
        Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
          have : m v = 0 := Finsupp.notMem_support_iff.mp hv; simp [this])
      rw [h1, Fintype.sum_sum_type]; simp [wd]
    have hleD := hq m hm
    intro m' hm'
    have hmul := hwd_mul (hwd_C 0 (q.coeff m)) hprod_le m' hm'
    omega
  have htoZ_wd : ∀ v, ∀ m ∈ (toZ v).support, wd m ≤ Sum.elim (fun _ => 2) (fun _ => 1) v := by
    intro v; cases v with
    | inl i => exact hwd_X (Sum.inl i)
    | inr j =>
      have hsub : toZ (Sum.inr j) = MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X (Sum.inr j)) := by
        simp [toZ, sub_eq_add_neg, map_neg, map_one]
      have hnegX : ∀ m ∈ (MvPolynomial.C (-1 : ℝ) * MvPolynomial.X (Sum.inr j)).support, wd m ≤ 1 := by
        intro m hm; have := hwd_mul (hwd_C 0 (-1 : ℝ)) (hwd_X (Sum.inr j)) m hm; simp only [Sum.elim_inr] at this; omega
      have hsum1 : ∀ m ∈ (1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X (Sum.inr j)).support, wd m ≤ 1 :=
        hwd_add (by simpa [MvPolynomial.C_1] using hwd_C 1 (1 : ℝ)) hnegX
      intro m hm; rw [hsub] at hm
      have := hwd_mul (hwd_C 0 (1 / 2 : ℝ)) hsum1 m hm; simp only [Sum.elim_inr]; omega
  have htoY_wd : ∀ v, ∀ m ∈ (toY v).support, wd m ≤ Sum.elim (fun _ => 2) (fun _ => 1) v := by
    intro v; cases v with
    | inl i => exact hwd_X (Sum.inl i)
    | inr j =>
      have hsub : toY (Sum.inr j) = 1 + MvPolynomial.C (-2 : ℝ) * MvPolynomial.X (Sum.inr j) := by
        simp [toY, sub_eq_add_neg, map_neg]
      have hneg2X : ∀ m ∈ (MvPolynomial.C (-2 : ℝ) * MvPolynomial.X (Sum.inr j)).support, wd m ≤ 1 := by
        intro m hm; have := hwd_mul (hwd_C 0 (-2 : ℝ)) (hwd_X (Sum.inr j)) m hm; simp only [Sum.elim_inr] at this; omega
      rw [hsub]
      exact hwd_add (by simpa [MvPolynomial.C_1] using hwd_C 1 (1 : ℝ)) hneg2X
  let Q := MvPolynomial.bind₁ toZ P
  have hQ8 : ∀ m ∈ Q.support, wd m ≤ 8 := hbind_pres toZ P 8 htoZ_wd hwdeg
  let Qe : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ :=
    ∑ m ∈ Q.support.filter (fun m => (∑ j : Fin 5, m (Sum.inr j)) % 2 = 0), MvPolynomial.monomial m (Q.coeff m)
  let Qo : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ :=
    ∑ m ∈ Q.support.filter (fun m => (∑ j : Fin 5, m (Sum.inr j)) % 2 = 1), MvPolynomial.monomial m (Q.coeff m)
  have hQe_8 : ∀ m ∈ Qe.support, wd m ≤ 8 := by
    refine hwd_sum _ _ 8 (fun m hm m' hm' => ?_)
    have hmeq : m' = m := by
      by_contra hne; exact (MvPolynomial.mem_support_iff.mp hm') (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
    rw [hmeq]; exact hQ8 m (Finset.mem_filter.mp hm).1
  have hQo_7 : ∀ m ∈ Qo.support, wd m ≤ 7 := by
    refine hwd_sum _ _ 7 (fun m hm m' hm' => ?_)
    have hmeq : m' = m := by
      by_contra hne; exact (MvPolynomial.mem_support_iff.mp hm') (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
    rw [hmeq]
    have hle8 := hQ8 m (Finset.mem_filter.mp hm).1
    have hodd := (Finset.mem_filter.mp hm).2
    have hev : Even (∑ i : Fin 8, 2 * m (Sum.inl i)) := by rw [← Finset.mul_sum]; exact even_two_mul _
    obtain ⟨r, hr⟩ := hev; dsimp only [wd] at hle8 ⊢; omega
  let Qev : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ := Qe + MvPolynomial.X (Sum.inr k) * Qo
  have hQev_8 : ∀ m ∈ Qev.support, wd m ≤ 8 := hwd_add hQe_8 (hwd_mul (hwd_X (Sum.inr k)) hQo_7)
  let Pev : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ := MvPolynomial.bind₁ toY Qev
  have hPev_8 : ∀ m ∈ Pev.support, wd m ≤ 8 := hbind_pres toY Qev 8 htoY_wd hQev_8
  refine ⟨Fev, Pev, hPev_8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp only [Pev, Qev]; rw [eval_bind1_d8, map_add, map_mul, MvPolynomial.eval_X]
    set zVec : (Fin 8 ⊕ Fin 5) → ℝ :=
      fun v => MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) (toY v)
    have hzVec : zVec = Sum.elim (fun i => boolToReal (x i)) (fun j => if y j then (-1 : ℝ) else 1) := by
      funext v; cases v with
      | inl i => simp [zVec, toY]
      | inr j =>
        simp only [zVec, toY, Sum.elim_inr, map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        cases y j <;> simp [boolToReal] <;> norm_num
    have hQ_pos : MvPolynomial.eval zVec Q = boolToReal (F x y) := by
      dsimp only [Q]; rw [eval_bind1_d8]
      have harg : (fun v => MvPolynomial.eval zVec (toZ v)) =
          Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) := by
        funext v; cases v with
        | inl i => simp [toZ, hzVec]
        | inr j =>
          simp only [toZ, hzVec, Sum.elim_inr, map_mul, MvPolynomial.eval_C, map_sub, map_one, MvPolynomial.eval_X]
          cases y j <;> simp [boolToReal] <;> norm_num
      rw [harg, hrep x y]
    have hQ_neg :
        MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => if !y j then (-1 : ℝ) else 1)) Q =
        boolToReal (F x (fun b => !y b)) := by
      dsimp only [Q]; rw [eval_bind1_d8]
      have harg : (fun v => MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => if !y j then (-1 : ℝ) else 1)) (toZ v)) =
          Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (!y j)) := by
        funext v; cases v with
        | inl i => simp [toZ]
        | inr j =>
          simp only [toZ, Sum.elim_inr, map_mul, MvPolynomial.eval_C, map_sub, map_one, MvPolynomial.eval_X]
          cases y j <;> simp [boolToReal] <;> norm_num
      rw [harg, hrep x (fun b => !y b)]
    have hQ_split : MvPolynomial.eval zVec Qe + MvPolynomial.eval zVec Qo = MvPolynomial.eval zVec Q := by
      rw [← map_add]; congr 1; dsimp only [Qe, Qo]
      have hflt : Q.support.filter (fun m => (∑ j : Fin 5, m (Sum.inr j)) % 2 = 1) =
          Q.support.filter (fun m => ¬ ((∑ j : Fin 5, m (Sum.inr j)) % 2 = 0)) := by
        ext m; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hflt, Finset.sum_filter_add_sum_filter_not, ← MvPolynomial.as_sum]
    have hQ_flip : MvPolynomial.eval zVec Qe - MvPolynomial.eval zVec Qo =
        MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => if !y j then (-1 : ℝ) else 1)) Q := by
      have hflip_mon : ∀ m : (Fin 8 ⊕ Fin 5) →₀ ℕ,
          MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => if !y j then (-1 : ℝ) else 1))
            (MvPolynomial.monomial m (Q.coeff m)) =
          (-1 : ℝ) ^ (∑ j : Fin 5, m (Sum.inr j)) * MvPolynomial.eval zVec (MvPolynomial.monomial m (Q.coeff m)) := by
        intro m
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, hzVec, Finsupp.prod, Finsupp.prod]
        have hp1 : ∏ v ∈ m.support, (Sum.elim (fun i => boolToReal (x i)) (fun j => if !y j then (-1 : ℝ) else 1) v) ^ m v =
            ∏ v : Fin 8 ⊕ Fin 5, (Sum.elim (fun i => boolToReal (x i)) (fun j => if !y j then (-1 : ℝ) else 1) v) ^ m v :=
          Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
        have hp2 : ∏ v ∈ m.support, (Sum.elim (fun i => boolToReal (x i)) (fun j => if y j then (-1 : ℝ) else 1) v) ^ m v =
            ∏ v : Fin 8 ⊕ Fin 5, (Sum.elim (fun i => boolToReal (x i)) (fun j => if y j then (-1 : ℝ) else 1) v) ^ m v :=
          Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
        rw [hp1, hp2, Fintype.prod_sum_type, Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
        have hyprod : (∏ j : Fin 5, (if !y j then (-1 : ℝ) else 1) ^ m (Sum.inr j)) =
            (-1 : ℝ) ^ (∑ j : Fin 5, m (Sum.inr j)) * (∏ j : Fin 5, (if y j then (-1 : ℝ) else 1) ^ m (Sum.inr j)) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro j _; rw [← mul_pow]; cases y j <;> simp
        rw [hyprod]; ring
      conv_rhs => rw [MvPolynomial.as_sum (p := Q), map_sum]
      simp_rw [hflip_mon]
      rw [← Finset.sum_filter_add_sum_filter_not Q.support (fun m => (∑ j : Fin 5, m (Sum.inr j)) % 2 = 0)]
      dsimp only [Qe, Qo]; rw [map_sum, map_sum, sub_eq_add_neg]; congr 1
      · apply Finset.sum_congr rfl; intro m hm
        obtain ⟨r, hr⟩ : Even (∑ j : Fin 5, m (Sum.inr j)) := Nat.even_iff.mpr (Finset.mem_filter.mp hm).2
        rw [hr, ← two_mul, pow_mul]; norm_num
      · rw [← Finset.sum_neg_distrib]
        have hflt : Q.support.filter (fun m => ¬ (∑ j : Fin 5, m (Sum.inr j)) % 2 = 0) =
            Q.support.filter (fun m => (∑ j : Fin 5, m (Sum.inr j)) % 2 = 1) := by
          ext m; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [hflt]
        apply Finset.sum_congr rfl; intro m hm
        obtain ⟨r, hr⟩ : Odd (∑ j : Fin 5, m (Sum.inr j)) := Nat.odd_iff.mpr (Finset.mem_filter.mp hm).2
        rw [hr, pow_succ, pow_mul]; norm_num
    have hzk : zVec (Sum.inr k) = if y k then (-1 : ℝ) else 1 := by rw [hzVec]; simp
    change MvPolynomial.eval zVec Qe + zVec (Sum.inr k) * MvPolynomial.eval zVec Qo = boolToReal (Fev x y)
    rw [hzk]; dsimp only [Fev]
    by_cases hyk : y k = true <;> simp only [hyk, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · simp [Fev, h0]
  · intro i; simp [Fev, h1h i]
  · intro j; dsimp only [Fev]
    by_cases hjk : j = k
    · subst hjk; simp only [decide_true, ↓reduceIte]
      have harg : (fun b : Fin 5 => !decide (b = j)) = fun b => decide (b ≠ j) := by
        funext b; by_cases h : b = j <;> simp [h]
      rw [harg]; exact hk
    · have hne : decide (k = j) = false := decide_eq_false (Ne.symm hjk)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact h1l j
  · intro x y; dsimp only [Fev]
    have hinv : (fun b : Fin 5 => !(!y b)) = y := funext (fun b => Bool.not_not (y b))
    rw [hinv]
    by_cases hyk : y k = true
    · simp [hyk]
    · have hfk : y k = false := Bool.eq_false_iff.mpr hyk
      simp [hfk]
  · intro x; simp [Fev]

private def sliceM8 (g : BooleanFun 8) (a : ℕ) : ℤ :=
  ∑ U ∈ Finset.powersetCard a (Finset.univ : Finset (Fin 8)), mobiusCoeff g U

private def sliceS8 (g : BooleanFun 8) (k : ℕ) : ℤ :=
  ((Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k ∧ g x = true)).card : ℤ)

private def layer5 (ell : ℕ) : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun y : Fin 5 → Bool => (supportOf y).card = ell)

private lemma card_layer5_1 : (layer5 1).card = 5 := by unfold layer5; rw [card_layer_d8]; norm_num [Nat.choose]
private lemma card_layer5_2 : (layer5 2).card = 10 := by unfold layer5; rw [card_layer_d8]; norm_num [Nat.choose]
private lemma card_layer5_3 : (layer5 3).card = 10 := by unfold layer5; rw [card_layer_d8]; norm_num [Nat.choose]
private lemma card_layer5_4 : (layer5 4).card = 5 := by unfold layer5; rw [card_layer_d8]; norm_num [Nat.choose]
private lemma card_layer5_5 : (layer5 5).card = 1 := by unfold layer5; rw [card_layer_d8]; norm_num [Nat.choose]

private def ValidSlice8 (m0 m1 m2 m3 m4 : ℤ) : Prop :=
  (0 ≤ m0 ∧ m0 ≤ 1) ∧
  (0 ≤ 8 * m0 + m1 ∧ 8 * m0 + m1 ≤ 8) ∧
  (0 ≤ 28 * m0 + 7 * m1 + m2 ∧ 28 * m0 + 7 * m1 + m2 ≤ 28) ∧
  (0 ≤ 56 * m0 + 21 * m1 + 6 * m2 + m3 ∧ 56 * m0 + 21 * m1 + 6 * m2 + m3 ≤ 56) ∧
  (0 ≤ 70 * m0 + 35 * m1 + 15 * m2 + 5 * m3 + m4 ∧ 70 * m0 + 35 * m1 + 15 * m2 + 5 * m3 + m4 ≤ 70) ∧
  (0 ≤ 56 * m0 + 35 * m1 + 20 * m2 + 10 * m3 + 4 * m4 ∧ 56 * m0 + 35 * m1 + 20 * m2 + 10 * m3 + 4 * m4 ≤ 56) ∧
  (0 ≤ 28 * m0 + 21 * m1 + 15 * m2 + 10 * m3 + 6 * m4 ∧ 28 * m0 + 21 * m1 + 15 * m2 + 10 * m3 + 6 * m4 ≤ 28) ∧
  (0 ≤ 8 * m0 + 7 * m1 + 6 * m2 + 5 * m3 + 4 * m4 ∧ 8 * m0 + 7 * m1 + 6 * m2 + 5 * m3 + 4 * m4 ≤ 8) ∧
  (0 ≤ m0 + m1 + m2 + m3 + m4 ∧ m0 + m1 + m2 + m3 + m4 ≤ 1) ∧
  (7 * (8 - 16 * m0 - 8 * m1 - 4 * m2 - 2 * m3 - m4) - 12 +
    (8 * m1 + 8 * m2 + 6 * m3 + 4 * m4) - (-4 * m2 - 6 * m3 - 6 * m4) - (2 * m3 + 4 * m4) + (-m4) ≤ 64) ∧
  (7 * (8 - 16 * m0 - 8 * m1 - 4 * m2 - 2 * m3 - m4) - 12 -
    (8 * m1 + 8 * m2 + 6 * m3 + 4 * m4) - (-4 * m2 - 6 * m3 - 6 * m4) + (2 * m3 + 4 * m4) + (-m4) ≤ 64) ∧
  (7 * (8 - 16 * m0 - 8 * m1 - 4 * m2 - 2 * m3 - m4) - 12 +
    3 * (8 * m1 + 8 * m2 + 6 * m3 + 4 * m4) - 16 - (-4 * m2 - 6 * m3 - 6 * m4) - (2 * m3 + 4 * m4) + (-m4) ≤ 64) ∧
  (7 * (8 - 16 * m0 - 8 * m1 - 4 * m2 - 2 * m3 - m4) - 12 -
    3 * (8 * m1 + 8 * m2 + 6 * m3 + 4 * m4) - 16 - (-4 * m2 - 6 * m3 - 6 * m4) + (2 * m3 + 4 * m4) + (-m4) ≤ 64)

private lemma sliceS8_eq_sum_sliceM8 (g : BooleanFun 8)
    (hdeg4 : ∀ U : Finset (Fin 8), 4 < U.card → mobiusCoeff g U = 0) (k : ℕ) :
    sliceS8 g k = ∑ a ∈ Finset.range 5,
      (if a ≤ k then (Nat.choose (8 - a) (k - a) : ℤ) else 0) * sliceM8 g a := by
  classical
  have hS : sliceS8 g k = ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k), boolToInt (g x) := by
    unfold sliceS8
    have h1 : ∀ x : Fin 8 → Bool, boolToInt (g x) = if g x = true then (1 : ℤ) else 0 := by intro x; cases g x <;> rfl
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmob : ∀ x : Fin 8 → Bool,
      boolToInt (g x) = ∑ U ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun U => U.card ≤ 4),
        (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff g U := by
    intro x; apply Int.cast_injective (α := ℝ)
    have h1 := representsPoly_mobius g x
    change MvPolynomial.eval (fun i => boolToReal (x i))
      (multilinearPoly (fun S => (mobiusCoeff g S : ℝ))) = boolToReal (g x) at h1
    rw [← boolToReal_eq_cast, ← h1]; unfold multilinearPoly; rw [map_sum]; push_cast
    symm; rw [Finset.sum_subset (Finset.filter_subset _ _)]
    · apply Finset.sum_congr rfl; intro U _
      unfold monomialPoly; rw [map_mul, MvPolynomial.eval_C, map_prod]
      have hprod : ∏ i ∈ U, MvPolynomial.eval (fun j => boolToReal (x j)) (MvPolynomial.X i) =
          if U ⊆ supportOf x then (1 : ℝ) else 0 := by
        simp only [MvPolynomial.eval_X]
        by_cases hsub : U ⊆ supportOf x
        · rw [if_pos hsub]; apply Finset.prod_eq_one; intro i hi
          have : x i = true := (Finset.mem_filter.mp (hsub hi)).2; simp [boolToReal, this]
        · rw [if_neg hsub]
          obtain ⟨i, hiU, hix⟩ := Finset.not_subset.mp hsub
          have hfalse : x i = false := by
            cases hx : x i
            · rfl
            · exfalso; exact hix (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
          exact Finset.prod_eq_zero hiU (by simp [boolToReal, hfalse])
      rw [hprod]; split_ifs <;> ring
    · intro U _ hnot
      have hgt : 4 < U.card := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      rw [hdeg4 U hgt]; simp
  rw [hS]; simp_rw [hmob]; rw [Finset.sum_comm]
  have hcnt : ∀ U : Finset (Fin 8),
      ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
        (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff g U =
      (if U.card ≤ k then (Nat.choose (8 - U.card) (k - U.card) : ℤ) else 0) * mobiusCoeff g U := by
    intro U; rw [← Finset.sum_mul]; congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    by_cases hUk : U.card ≤ k
    · rw [if_pos hUk]
      have hbij :
          (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k ∧ U ⊆ supportOf x)).card =
          (Finset.powersetCard (k - U.card) Uᶜ).card := by
        refine Finset.card_bij (fun x _ => supportOf x \ U) ?_ ?_ ?_
        · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨hxk, hUx⟩
          rw [Finset.mem_powersetCard]
          refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
          rw [Finset.card_sdiff_of_subset hUx, hxk]
        · intro x₁ hx₁ x₂ hx₂ hEq
          have hs : supportOf x₁ = supportOf x₂ := by
            rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hx₁).2.2,
                ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hx₂).2.2, hEq]
          rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hs]
        · intro A hA; rcases Finset.mem_powersetCard.mp hA with ⟨hAUc, hAc⟩
          have hdisj : Disjoint U A := by
            rw [Finset.disjoint_left]; intro i hiU hiA; exact Finset.mem_compl.mp (hAUc hiA) hiU
          refine ⟨indicator (U ∪ A), ?_, ?_⟩
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [supportOf_indicator, Finset.card_union_of_disjoint hdisj, hAc]; omega
            · rw [supportOf_indicator]; exact Finset.subset_union_left
          · rw [supportOf_indicator]; ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hn⟩ => h.elim (fun hu => absurd hu hn) id,
              fun hiA => ⟨Or.inr hiA, fun hiU => Finset.disjoint_left.mp hdisj hiU hiA⟩⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    · rw [if_neg hUk]
      have hemp : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k ∧ U ⊆ supportOf x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x _ ⟨hxk, hUx⟩; have := Finset.card_le_card hUx; omega
      rw [hemp]; simp
  simp_rw [hcnt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)]
  · apply Finset.sum_congr rfl; intro a ha
    have ha4 : a ≤ 4 := by have := Finset.mem_range.mp ha; omega
    have hflt : ((Finset.univ : Finset (Finset (Fin 8))).filter (fun U => U.card ≤ 4)).filter (fun U => U.card = a) =
        Finset.powersetCard a Finset.univ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    rw [hflt]; unfold sliceM8; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro U hU; rw [(Finset.mem_powersetCard.mp hU).2]
  · intro U hU; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hU).2; omega

private lemma int_sq_ge_tangent (q s z : ℤ) (hs : s = 1 ∨ s = -1) :
    (2 * q + 1) * s * z - q * (q + 1) ≤ z ^ 2 := by
  rcases hs with rfl | rfl
  · nlinarith [sq_nonneg (2 * z - (2 * q + 1))]
  · nlinarith [sq_nonneg (2 * z + (2 * q + 1))]

set_option maxHeartbeats 800000 in
private lemma slice8_valid_from_poly (g : BooleanFun 8) (Pg : MvPolynomial (Fin 8) ℝ)
    (hdegP : ∀ m ∈ Pg.support, (∑ i : Fin 8, m i) ≤ 4)
    (hrepP : ∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) Pg = boolToReal (g x)) :
    ValidSlice8 (sliceM8 g 0) (sliceM8 g 1) (sliceM8 g 2) (sliceM8 g 3) (sliceM8 g 4) := by
  classical
  have hdeg4 : ∀ U : Finset (Fin 8), 4 < U.card → mobiusCoeff g U = 0 := by
    intro U hU
    refine mobiusCoeff_eq_zero_of_wdeg_gt (D := 4) (fun _ => 1) g Pg ?_ hrepP ?_
    · intro m hm; simpa using hdegP m hm
    · simpa using hU
  have hS_bounds : ∀ k : ℕ, 0 ≤ sliceS8 g k ∧ sliceS8 g k ≤ (Nat.choose 8 k : ℤ) := by
    intro k; unfold sliceS8; constructor
    · exact Nat.cast_nonneg _
    · exact_mod_cast (calc (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k ∧ g x = true)).card
          ≤ (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k)).card :=
            Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩)
        _ = Nat.choose 8 k := card_layer_d8 8 k)
  have hSk := sliceS8_eq_sum_sliceM8 g hdeg4
  have hs0 := hSk 0; have hs1 := hSk 1; have hs2 := hSk 2; have hs3 := hSk 3; have hs4 := hSk 4
  have hs5 := hSk 5; have hs6 := hSk 6; have hs7 := hSk 7; have hs8 := hSk 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  norm_num at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  have hb0 := hS_bounds 0; have hb1 := hS_bounds 1; have hb2 := hS_bounds 2; have hb3 := hS_bounds 3
  have hb4 := hS_bounds 4; have hb5 := hS_bounds 5; have hb6 := hS_bounds 6; have hb7 := hS_bounds 7
  have hb8 := hS_bounds 8
  norm_num [Nat.choose] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  let rawW : Finset (Fin 8) → ℤ := fun T => ∑ x : Fin 8 → Bool, hInt g x * walshSign T x
  let z8 : Finset (Fin 8) → ℤ := fun T => rawW T / 32
  have hrep_raw : ∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) Pg = if g x then 1 else 0 := by
    intro x; simpa [boolToReal] using hrepP x
  have hdiv32 : ∀ T : Finset (Fin 8), (32 : ℤ) ∣ rawW T := by
    intro T
    have h := support_extension_fourier_granularity_raw (n := 8) (D := 4) (m := 4) (fun _ => 1) g Pg T
      (fun m hm => by simpa using hdegP m hm) hrep_raw (fun U _ hUw => by simpa using hUw) (Or.inr (by omega))
    have heq : (∑ x : Fin 8 → Bool, (if g x then (-1 : ℤ) else 1) * (∏ i ∈ T, if x i then (-1 : ℤ) else 1)) = rawW T := by
      apply Finset.sum_congr rfl; intro x _
      have h1 : (if g x then (-1 : ℤ) else 1) = hInt g x := by unfold hInt boolToInt; cases g x <;> norm_num
      have h2 : (∏ i ∈ T, if x i then (-1 : ℤ) else 1) = walshSign T x := by
        unfold walshSign; apply Finset.prod_congr rfl; intro i _; cases x i <;> rfl
      rw [h1, h2]
    rw [heq] at h; simpa using h
  have hraw_eq : ∀ T : Finset (Fin 8), rawW T = 32 * z8 T := fun T => (Int.mul_ediv_cancel' (hdiv32 T)).symm
  have hz_zero_gt4 : ∀ T : Finset (Fin 8), 4 < T.card → z8 T = 0 := by
    intro T hT
    have hraw0 : rawW T = 0 := by
      have h1 : ∀ x : Fin 8 → Bool, hInt g x = 1 - 2 * ∑ U ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun U => U.card ≤ 4),
          (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff g U := by
        intro x
        have hm : boolToInt (g x) = ∑ U ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun U => U.card ≤ 4),
            (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff g U := by
          apply Int.cast_injective (α := ℝ)
          have hr := representsPoly_mobius g x
          change MvPolynomial.eval (fun i => boolToReal (x i))
            (multilinearPoly (fun S => (mobiusCoeff g S : ℝ))) = boolToReal (g x) at hr
          rw [← boolToReal_eq_cast, ← hr]; unfold multilinearPoly; rw [map_sum]; push_cast
          symm; rw [Finset.sum_subset (Finset.filter_subset _ _)]
          · apply Finset.sum_congr rfl; intro U _
            unfold monomialPoly; rw [map_mul, MvPolynomial.eval_C, map_prod]
            have hprod : ∏ i ∈ U, MvPolynomial.eval (fun j => boolToReal (x j)) (MvPolynomial.X i) =
                if U ⊆ supportOf x then (1 : ℝ) else 0 := by
              simp only [MvPolynomial.eval_X]
              by_cases hsub : U ⊆ supportOf x
              · rw [if_pos hsub]; apply Finset.prod_eq_one; intro i hi
                have : x i = true := (Finset.mem_filter.mp (hsub hi)).2; simp [boolToReal, this]
              · rw [if_neg hsub]
                obtain ⟨i, hiU, hix⟩ := Finset.not_subset.mp hsub
                have hfalse : x i = false := by
                  cases hx : x i
                  · rfl
                  · exfalso; exact hix (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
                exact Finset.prod_eq_zero hiU (by simp [boolToReal, hfalse])
            rw [hprod]; split_ifs <;> ring
          · intro U _ hnot
            have hgt : 4 < U.card := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
            rw [hdeg4 U hgt]; simp
        have hfx : hInt g x = 1 - 2 * boolToInt (g x) := by unfold hInt boolToInt; cases g x <;> norm_num
        rw [hfx, hm]
      dsimp only [rawW]; simp_rw [h1, sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs0' : ∑ x : Fin 8 → Bool, walshSign T x = 0 := by
        have h0 := sum_walsh_indicator_eq (∅ : Finset (Fin 8)) T
        simp only [Finset.empty_subset, ↓reduceIte, one_mul] at h0
        rw [h0, if_neg (fun h => by have := Finset.card_le_card h; rw [Finset.card_empty] at this; omega)]
      rw [hs0']
      have hs1' : ∑ x : Fin 8 → Bool, (∑ U ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun U => U.card ≤ 4),
          (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff g U) * walshSign T x = 0 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro U hU
        have hU4 : U.card ≤ 4 := (Finset.mem_filter.mp hU).2
        have hrew : ∀ x, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff g U * walshSign T x =
            mobiusCoeff g U * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * walshSign T x) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, sum_walsh_indicator_eq U T]
        rw [if_neg (fun h => by have := Finset.card_le_card h; omega)]; ring
      rw [hs1']; ring
    dsimp only [z8]; rw [hraw0]; rfl
  have hparseval :
      ∑ j ∈ Finset.range 5, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), (z8 T) ^ 2 = 64 := by
    have hsum_all : ∑ T : Finset (Fin 8), (rawW T) ^ 2 = 65536 := by
      have hexp : ∀ T : Finset (Fin 8), (rawW T) ^ 2 =
          ∑ x : Fin 8 → Bool, ∑ y : Fin 8 → Bool, (hInt g x * hInt g y) * (walshSign T x * walshSign T y) := by
        intro T; dsimp only [rawW]; rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _; ring
      simp_rw [hexp]; rw [Finset.sum_comm]
      trans ∑ x : Fin 8 → Bool, ∑ y : Fin 8 → Bool,
          (hInt g x * hInt g y) * ∑ T : Finset (Fin 8), walshSign T x * walshSign T y
      · apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _; rw [← Finset.mul_sum]
      · have horth_xy : ∀ x y : Fin 8 → Bool,
            ∑ T : Finset (Fin 8), walshSign T x * walshSign T y = if x = y then 256 else 0 := by
          intro x y
          have hmul : ∀ T : Finset (Fin 8), walshSign T x * walshSign T y =
              ∏ i ∈ T, (if x i = y i then (1 : ℤ) else -1) := by
            intro T; unfold walshSign; rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro i _; cases x i <;> cases y i <;> rfl
          simp_rw [hmul]
          have hfact : ∑ T : Finset (Fin 8), ∏ i ∈ T, (if x i = y i then (1 : ℤ) else -1) =
              ∏ i : Fin 8, (1 + if x i = y i then (1 : ℤ) else -1) := by
            rw [Fintype.prod_add]; simp only [Finset.prod_const_one, one_mul]
            refine Finset.sum_bij (fun T _ => Tᶜ) (fun _ _ => Finset.mem_univ _)
              (fun T₁ _ T₂ _ h => compl_injective h)
              (fun T _ => ⟨Tᶜ, Finset.mem_univ _, compl_compl T⟩)
              (fun T _ => by simp only [compl_compl])
          rw [hfact]
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [if_neg hxy]
            obtain ⟨i, hi⟩ : ∃ i : Fin 8, x i ≠ y i := by
              by_contra hall; push_neg at hall; exact hxy (funext hall)
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp_rw [horth_xy]
        have hdiag : ∀ x : Fin 8 → Bool,
            ∑ y : Fin 8 → Bool, (hInt g x * hInt g y) * (if x = y then (256 : ℤ) else 0) = 256 := by
          intro x; rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte]; unfold hInt boolToInt; cases g x <;> norm_num
          · intro y _ hne; rw [if_neg (Ne.symm hne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ x) h
        simp_rw [hdiag]; simp
    have h1024 : 1024 * (∑ j ∈ Finset.range 5, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), (z8 T) ^ 2) =
        ∑ T : Finset (Fin 8), (rawW T) ^ 2 := by
      have hpart : ∑ T : Finset (Fin 8), (rawW T) ^ 2 =
          ∑ j ∈ Finset.range 9, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), (rawW T) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 9)]
        · apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr _ (fun _ _ => rfl); ext T; simp [Finset.mem_powersetCard]
        · intro T _; rw [Finset.mem_range]; have := Finset.card_le_univ T; rw [Fintype.card_fin] at this; omega
      rw [hpart]
      have htail : ∑ j ∈ Finset.range 9, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), (rawW T) ^ 2 =
          ∑ j ∈ Finset.range 5, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), (rawW T) ^ 2 := by
        symm; apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hnot
        have hj4 : 4 < j := by simp only [Finset.mem_range, not_lt] at hnot; omega
        apply Finset.sum_eq_zero; intro T hT
        have hTc : T.card = j := (Finset.mem_powersetCard.mp hT).2
        rw [hraw_eq T, hz_zero_gt4 T (by omega)]; ring
      rw [htail, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T _; rw [hraw_eq T]; ring
    linarith
  let A8 : ℕ → ℤ := fun j => ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), z8 T
  have hA_formula : ∀ j : ℕ, 32 * A8 j =
      ∑ k ∈ Finset.range 9, ((Nat.choose 8 k : ℤ) - 2 * sliceS8 g k) * krawSumD8 8 k j := by
    intro j; dsimp only [A8]; rw [Finset.mul_sum]
    have h1 : ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), 32 * z8 T =
        ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), ∑ x : Fin 8 → Bool, hInt g x * walshSign T x :=
      Finset.sum_congr rfl (fun T _ => (hraw_eq T).symm)
    rw [h1, Finset.sum_comm]
    have hpart_x :
        ∑ x : Fin 8 → Bool, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), hInt g x * walshSign T x =
        ∑ k ∈ Finset.range 9, ∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
          ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), hInt g x * walshSign T x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin 8 → Bool => (supportOf x).card) (t := Finset.range 9)]
      intro x _; rw [Finset.mem_range]; have := Finset.card_le_univ (supportOf x); rw [Fintype.card_fin] at this; omega
    rw [hpart_x]
    apply Finset.sum_congr rfl; intro k _
    have hinner : ∀ x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = k),
        ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), hInt g x * walshSign T x =
        hInt g x * krawSumD8 8 k j := by
      intro x hx; rw [← Finset.mul_sum]; congr 1
      have hkx : (supportOf x).card = k := (Finset.mem_filter.mp hx).2
      rw [← hkx, ← sum_layer_walshSign_d8 (supportOf x) j]
      refine Finset.sum_bij (fun T _ => indicator T) ?_ ?_ ?_ ?_
      · intro T hT; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hT).2⟩
      · intro T₁ _ T₂ _ hEq; rw [← supportOf_indicator T₁, ← supportOf_indicator T₂, hEq]
      · intro y hy; refine ⟨supportOf y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩, indicator_supportOf y⟩
      · intro T _
        unfold walshSign
        have p1 : ∏ i ∈ T, (if x i = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (T ∩ supportOf x).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          apply congrArg (fun A : Finset (Fin 8) => (-1 : ℤ) ^ A.card); ext i; simp [supportOf]
        have p2 : ∏ i ∈ supportOf x, (if indicator T i = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (T ∩ supportOf x).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          apply congrArg (fun A : Finset (Fin 8) => (-1 : ℤ) ^ A.card); ext i; simp [indicator, and_comm]
        rw [p1, p2]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]; congr 1
    have hh : ∀ x : Fin 8 → Bool, hInt g x = 1 - 2 * (if g x = true then (1 : ℤ) else 0) := by
      intro x; unfold hInt boolToInt; cases g x <;> norm_num
    simp_rw [hh, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, card_layer_d8, ← Finset.sum_filter, Finset.filter_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold sliceS8; push_cast; ring
  have hA0_32 := hA_formula 0; have hA1_32 := hA_formula 1; have hA2_32 := hA_formula 2
  have hA3_32 := hA_formula 3; have hA4_32 := hA_formula 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, krawSumD8, Nat.choose, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8] at hA0_32 hA1_32 hA2_32 hA3_32 hA4_32
  norm_num at hA0_32 hA1_32 hA2_32 hA3_32 hA4_32
  have hA0 : A8 0 = 8 - 16 * sliceM8 g 0 - 8 * sliceM8 g 1 - 4 * sliceM8 g 2 - 2 * sliceM8 g 3 - sliceM8 g 4 := by linarith
  have hA1 : A8 1 = 8 * sliceM8 g 1 + 8 * sliceM8 g 2 + 6 * sliceM8 g 3 + 4 * sliceM8 g 4 := by linarith
  have hA2 : A8 2 = -4 * sliceM8 g 2 - 6 * sliceM8 g 3 - 6 * sliceM8 g 4 := by linarith
  have hA3 : A8 3 = 2 * sliceM8 g 3 + 4 * sliceM8 g 4 := by linarith
  have hA4 : A8 4 = -sliceM8 g 4 := by linarith
  have hlayer_lb : ∀ (j : ℕ) (q s : ℤ), (s = 1 ∨ s = -1) →
      (2 * q + 1) * s * A8 j - (Nat.choose 8 j : ℤ) * q * (q + 1) ≤
      ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), (z8 T) ^ 2 := by
    intro j q s hs
    calc (2 * q + 1) * s * A8 j - (Nat.choose 8 j : ℤ) * q * (q + 1)
        = ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), ((2 * q + 1) * s * z8 T - q * (q + 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]; dsimp only [A8]; push_cast; ring
      _ ≤ ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 8)), (z8 T) ^ 2 :=
          Finset.sum_le_sum (fun T _ => int_sq_ge_tangent q s (z8 T) hs)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hparseval
  norm_num at hparseval
  have hL0 := hlayer_lb 0 3 1 (Or.inl rfl)
  have hL1p0 := hlayer_lb 1 0 1 (Or.inl rfl)
  have hL1m0 := hlayer_lb 1 0 (-1) (Or.inr rfl)
  have hL1p1 := hlayer_lb 1 1 1 (Or.inl rfl)
  have hL1m1 := hlayer_lb 1 1 (-1) (Or.inr rfl)
  have hL2m0 := hlayer_lb 2 0 (-1) (Or.inr rfl)
  have hL3p0 := hlayer_lb 3 0 1 (Or.inl rfl)
  have hL3m0 := hlayer_lb 3 0 (-1) (Or.inr rfl)
  have hL4p0 := hlayer_lb 4 0 1 (Or.inl rfl)
  norm_num [Nat.choose] at hL0 hL1p0 hL1m0 hL1p1 hL1m1 hL2m0 hL3p0 hL3m0 hL4p0
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
  · linarith only [hparseval, hL0, hL1p0, hL2m0, hL3m0, hL4p0, hA0, hA1, hA2, hA3, hA4]
  · linarith only [hparseval, hL0, hL1m0, hL2m0, hL3p0, hL4p0, hA0, hA1, hA2, hA3, hA4]
  · linarith only [hparseval, hL0, hL1p1, hL2m0, hL3m0, hL4p0, hA0, hA1, hA2, hA3, hA4]
  · linarith only [hparseval, hL0, hL1m1, hL2m0, hL3p0, hL4p0, hA0, hA1, hA2, hA3, hA4]

/-- Restricting a weighted degree-`≤ 8` polynomial on `Fin 8 ⊕ Fin 5` at any `y : Fin 5 → Bool`
yields a degree-`≤ 4` polynomial on `Fin 8`, hence `ValidSlice8` holds for every slice `F(·, y)`. -/
private lemma slice8_valid_from_d8
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (y : Fin 5 → Bool) :
    ValidSlice8 (sliceM8 (fun x => F x y) 0) (sliceM8 (fun x => F x y) 1)
      (sliceM8 (fun x => F x y) 2) (sliceM8 (fun x => F x y) 3) (sliceM8 (fun x => F x y) 4) := by
  let subY : (Fin 8 ⊕ Fin 5) → MvPolynomial (Fin 8) ℝ :=
    Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (boolToReal (y j)))
  let Py : MvPolynomial (Fin 8) ℝ := MvPolynomial.bind₁ subY P
  refine slice8_valid_from_poly (fun x => F x y) Py ?_ ?_
  · intro m hm
    have hPsum : Py = ∑ m₀ ∈ P.support,
        MvPolynomial.C (P.coeff m₀ * ∏ j : Fin 5, (boolToReal (y j)) ^ m₀ (Sum.inr j)) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1 := by
      dsimp only [Py]; conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum]; apply Finset.sum_congr rfl; intro m₀ _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
      simp_rw [map_pow, MvPolynomial.bind₁_X_right]
      have hprod_all : ∏ v ∈ m₀.support, (subY v) ^ m₀ v = ∏ v : Fin 8 ⊕ Fin 5, (subY v) ^ m₀ v :=
        Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
      rw [hprod_all, Fintype.prod_sum_type]; simp only [subY, Sum.elim_inl, Sum.elim_inr]
      have hCprod : ∏ j : Fin 5, (MvPolynomial.C (boolToReal (y j)) : MvPolynomial (Fin 8) ℝ) ^ m₀ (Sum.inr j) =
          MvPolynomial.C (∏ j : Fin 5, (boolToReal (y j)) ^ m₀ (Sum.inr j)) := by
        simp only [← map_pow, ← map_prod]
      have hmon : ∏ i : Fin 8, (MvPolynomial.X i : MvPolynomial (Fin 8) ℝ) ^ m₀ (Sum.inl i) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        symm
        refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        have : (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) i = 0 :=
          Finsupp.notMem_support_iff.mp hi
        simpa using congrArg (fun e => (MvPolynomial.X i : MvPolynomial (Fin 8) ℝ) ^ e) this
      rw [hCprod, hmon, ← mul_assoc, mul_right_comm (MvPolynomial.C (P.coeff m₀)), ← map_mul]
    rw [hPsum] at hm
    have hex : ∃ m₀ ∈ P.support, m ∈ (MvPolynomial.C (P.coeff m₀ * ∏ j : Fin 5, (boolToReal (y j)) ^ m₀ (Sum.inr j)) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1).support := by
      classical
      by_contra hno; push_neg at hno
      have h0 : (∑ m₀ ∈ P.support, MvPolynomial.C (P.coeff m₀ * ∏ j : Fin 5, (boolToReal (y j)) ^ m₀ (Sum.inr j)) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1).coeff m = 0 := by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero (fun m₀ hm₀ => MvPolynomial.notMem_support_iff.mp (hno m₀ hm₀))
      exact (MvPolynomial.mem_support_iff.mp hm) h0
    obtain ⟨m₀, hm₀, hmm⟩ := hex
    have hmeq : m = Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i)) := by
      by_contra hne
      apply MvPolynomial.mem_support_iff.mp hmm
      rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
    subst hmeq
    have hw := hwdeg m₀ hm₀
    have hsum2 : 2 * (∑ i : Fin 8, (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) i) =
        ∑ i : Fin 8, 2 * m₀ (Sum.inl i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp
    omega
  · intro x; dsimp only [Py]; rw [eval_bind1_d8]
    have harg : (fun v => MvPolynomial.eval (fun i => boolToReal (x i)) (subY v)) =
        Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) := by
      funext v; cases v <;> simp [subY]
    rw [harg, hrep x y]

/-- Exact monomial-wise expansion of `mobiusCoeff (fun x => F x y) U`: every contributing monomial
`m ∈ P.support` satisfies `U ⊆ supp(m_x)`, hence `∑ j, m (Sum.inr j) ≤ 8 - 2 * U.card`. -/
private lemma mobiusCoeff_slice_eq_sum_y
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (U : Finset (Fin 8)) :
    ∃ coeffM : ((Fin 8 ⊕ Fin 5) →₀ ℕ) → ℝ,
      ∀ y : Fin 5 → Bool,
        (mobiusCoeff (fun x => F x y) U : ℝ) =
        ∑ m ∈ P.support.filter (fun m => (∑ j : Fin 5, m (Sum.inr j)) ≤ 8 - 2 * U.card),
          coeffM m * ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j) := by
  let coeffM : ((Fin 8 ⊕ Fin 5) →₀ ℕ) → ℝ := fun m =>
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
      (P.coeff m * ∏ i : Fin 8, (boolToReal (indicator S i)) ^ m (Sum.inl i))
  refine ⟨coeffM, fun y => ?_⟩
  have hexp :
      (mobiusCoeff (fun x => F x y) U : ℝ) =
      ∑ m ∈ P.support, coeffM m * ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j) := by
    unfold mobiusCoeff; push_cast
    have hstep :
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (boolToInt (F (indicator S) y) : ℝ) =
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (Sum.elim (fun i => boolToReal (indicator S i)) (fun j => boolToReal (y j))) P := by
      apply Finset.sum_congr rfl; intro S _; rw [← boolToReal_eq_cast, hrep]
    rw [hstep]
    have hsplit : ∀ S ∈ U.powerset,
        (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (Sum.elim (fun i => boolToReal (indicator S i)) (fun j => boolToReal (y j))) P =
        ∑ m ∈ P.support, ((-1 : ℝ) ^ (U.card - S.card) *
          (P.coeff m * ∏ i : Fin 8, (boolToReal (indicator S i)) ^ m (Sum.inl i))) *
            ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j) := by
      intro S _; conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      have hprod_all :
          ∏ v ∈ m.support, (Sum.elim (fun i => boolToReal (indicator S i)) (fun j => boolToReal (y j)) v) ^ m v =
          ∏ v : Fin 8 ⊕ Fin 5, (Sum.elim (fun i => boolToReal (indicator S i)) (fun j => boolToReal (y j)) v) ^ m v :=
        Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
      rw [hprod_all, Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _; rw [← Finset.sum_mul]
  rw [hexp]; symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m hm hnot
  have hgt : 8 - 2 * U.card < ∑ j : Fin 5, m (Sum.inr j) := by
    simp only [Finset.mem_filter, hm, true_and, not_le] at hnot; exact hnot
  -- Show `coeffM m = 0` because `U` cannot be contained in `supp(m_x)` (otherwise `2*|U| + deg_y ≤ 8`)!
  let suppMx : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => m (Sum.inl i) ≠ 0)
  have hne : (U \ suppMx).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have h2U : 2 * U.card ≤ ∑ i : Fin 8, 2 * m (Sum.inl i) := by
      calc 2 * U.card = ∑ _ ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ U, 2 * m (Sum.inl i) := Finset.sum_le_sum (fun i hi => by
            have := (Finset.mem_filter.mp (hemp hi)).2; omega)
        _ ≤ ∑ i : Fin 8, 2 * m (Sum.inl i) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hw := hwdeg m hm; omega
  obtain ⟨e, he⟩ := hne
  have heU : e ∈ U := (Finset.mem_sdiff.mp he).1
  have hem0 : m (Sum.inl e) = 0 := by
    have := (Finset.mem_sdiff.mp he).2
    simp only [suppMx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
  have hc0 : coeffM m = 0 := by
    dsimp only [coeffM]
    refine alt_sum_zero_gen U _ e heU (fun S _ => ?_)
    congr 1; apply Finset.prod_congr rfl; intro i _
    by_cases hie : i = e
    · subst hie; rw [hem0, pow_zero, pow_zero]
    · simp [indicator, Finset.mem_erase, hie]
  rw [hc0, zero_mul]

/-- `M_4(y)` is constant across all `y : Fin 5 → Bool`. -/
private lemma sliceM8_m4_const
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (y : Fin 5 → Bool) :
    sliceM8 (fun x => F x y) 4 = sliceM8 (fun x => F x (fun _ => false)) 4 := by
  unfold sliceM8
  apply Finset.sum_congr rfl; intro U hU
  have hUc : U.card = 4 := (Finset.mem_powersetCard.mp hU).2
  apply Int.cast_injective (α := ℝ)
  obtain ⟨coeffM, hM⟩ := mobiusCoeff_slice_eq_sum_y F P hwdeg hrep U
  rw [hM y, hM (fun _ => false)]
  apply Finset.sum_congr rfl; intro m hm
  have h0 : ∑ j : Fin 5, m (Sum.inr j) = 0 := by
    have := (Finset.mem_filter.mp hm).2; omega
  have hmj : ∀ j : Fin 5, m (Sum.inr j) = 0 := fun j =>
    Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (f := fun j : Fin 5 => m (Sum.inr j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  congr 1; apply Finset.prod_congr rfl; intro j _; rw [hmj j, pow_zero, pow_zero]

/-- Light-variable Walsh vanishing: for any `a ∈ {2, 3}` and `b > 8 - 2 * a`,
`∑ y : Fin 5 → Bool, krawSumD8 5 b (supportOf y).card * sliceM8 (fun x => F x y) a = 0`. -/
private lemma sliceM8_walsh_vanish
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (a b : ℕ) (hb : 8 - 2 * a < b) :
    ∑ y : Fin 5 → Bool, krawSumD8 5 (supportOf y).card b * sliceM8 (fun x => F x y) a = 0 := by
  -- Note: `krawSumD8 5 (supportOf y).card b = ∑_{|T| = b} walshSign T y`!
  have hkraw_eq : ∀ y : Fin 5 → Bool,
      krawSumD8 5 (supportOf y).card b = ∑ T ∈ Finset.powersetCard b (Finset.univ : Finset (Fin 5)), walshSign T y := by
    intro y
    rw [← sum_layer_walshSign_d8 (supportOf y) b]
    symm
    refine Finset.sum_bij (fun T _ => indicator T) ?_ ?_ ?_ ?_
    · intro T hT; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hT).2⟩
    · intro T₁ _ T₂ _ hEq; rw [← supportOf_indicator T₁, ← supportOf_indicator T₂, hEq]
    · intro z hz; refine ⟨supportOf z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩, indicator_supportOf z⟩
    · intro T _
      unfold walshSign
      have p1 : ∏ j ∈ T, (if y j = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (T ∩ supportOf y).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply congrArg (fun A : Finset (Fin 5) => (-1 : ℤ) ^ A.card); ext j; simp [supportOf]
      have p2 : ∏ j ∈ supportOf y, (if indicator T j = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (T ∩ supportOf y).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply congrArg (fun A : Finset (Fin 5) => (-1 : ℤ) ^ A.card); ext j; simp [indicator, and_comm]
      rw [p1, p2]
  simp_rw [hkraw_eq]
  unfold sliceM8
  apply Int.cast_injective (α := ℝ); rw [Int.cast_zero]; push_cast
  have hswap :
      ∑ y : Fin 5 → Bool, (∑ T ∈ Finset.powersetCard b (Finset.univ : Finset (Fin 5)), (walshSign T y : ℝ)) *
        (∑ U ∈ Finset.powersetCard a (Finset.univ : Finset (Fin 8)), (mobiusCoeff (fun x => F x y) U : ℝ)) =
      ∑ U ∈ Finset.powersetCard a (Finset.univ : Finset (Fin 8)),
        ∑ T ∈ Finset.powersetCard b (Finset.univ : Finset (Fin 5)),
          ∑ y : Fin 5 → Bool, (walshSign T y : ℝ) * (mobiusCoeff (fun x => F x y) U : ℝ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ T ∈ Finset.powersetCard b (Finset.univ : Finset (Fin 5)),
        ∑ U ∈ Finset.powersetCard a (Finset.univ : Finset (Fin 8)),
          ∑ y : Fin 5 → Bool, (walshSign T y : ℝ) * (mobiusCoeff (fun x => F x y) U : ℝ)
    · apply Finset.sum_congr rfl; intro T _; rw [Finset.sum_comm]
    · exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_eq_zero; intro U hU
  have hUc : U.card = a := (Finset.mem_powersetCard.mp hU).2
  obtain ⟨coeffM, hM⟩ := mobiusCoeff_slice_eq_sum_y F P hwdeg hrep U
  apply Finset.sum_eq_zero; intro T hT
  have hTc : T.card = b := (Finset.mem_powersetCard.mp hT).2
  simp_rw [hM, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro m hm
  have hm_le : ∑ j : Fin 5, m (Sum.inr j) ≤ 8 - 2 * a := by
    have := (Finset.mem_filter.mp hm).2; omega
  have hrew : ∀ y : Fin 5 → Bool,
      (walshSign T y : ℝ) * (coeffM m * ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j)) =
      coeffM m * ((walshSign T y : ℝ) * ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j)) := fun _ => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  -- Pick `e ∈ T` with `m (Sum.inr e) = 0` (exists since `|supp(m_y)| ≤ 8 - 2a < b = |T|`)!
  let suppMy : Finset (Fin 5) := Finset.univ.filter (fun j : Fin 5 => m (Sum.inr j) ≠ 0)
  have hne : (T \ suppMy).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have h1 : T.card ≤ ∑ j : Fin 5, m (Sum.inr j) := by
      calc T.card = ∑ _ ∈ T, 1 := by simp
        _ ≤ ∑ j ∈ T, m (Sum.inr j) := Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp (hemp hj)).2; omega)
        _ ≤ ∑ j : Fin 5, m (Sum.inr j) := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    omega
  obtain ⟨e, he⟩ := hne
  have heT : e ∈ T := (Finset.mem_sdiff.mp he).1
  have hem0 : m (Sum.inr e) = 0 := by
    have := (Finset.mem_sdiff.mp he).2
    simp only [suppMy, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
  -- Involution `y ↦ flip y e` negates `walshSign T y` and preserves `∏ j, (y j)^(m_y j)`!
  let flipE : (Fin 5 → Bool) → (Fin 5 → Bool) := fun y j => if j = e then !y j else y j
  have hflip_inv : ∀ y, flipE (flipE y) = y := fun y => by funext j; dsimp only [flipE]; split_ifs <;> simp
  have hflip_neg : ∀ y : Fin 5 → Bool,
      ((walshSign T (flipE y) : ℝ) * ∏ j : Fin 5, (boolToReal (flipE y j)) ^ m (Sum.inr j)) =
      -((walshSign T y : ℝ) * ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j)) := by
    intro y
    have hprod_eq : ∏ j : Fin 5, (boolToReal (flipE y j)) ^ m (Sum.inr j) =
        ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j) := by
      apply Finset.prod_congr rfl; intro j _
      by_cases hje : j = e
      · subst hje; rw [hem0, pow_zero, pow_zero]
      · simp [flipE, hje]
    have hwalsh_neg : walshSign T (flipE y) = -walshSign T y := by
      unfold walshSign
      rw [← Finset.mul_prod_erase T _ heT, ← Finset.mul_prod_erase T _ heT]
      have hrest : ∏ j ∈ T.erase e, (if flipE y j = true then (-1 : ℤ) else 1) =
          ∏ j ∈ T.erase e, (if y j = true then (-1 : ℤ) else 1) := by
        apply Finset.prod_congr rfl; intro j hj; simp [flipE, Finset.ne_of_mem_erase hj]
      rw [hrest]; simp only [flipE, ↓reduceIte]; cases y e <;> simp
    rw [hprod_eq, hwalsh_neg]; push_cast; ring
  have hsum0 : ∑ y : Fin 5 → Bool, (walshSign T y : ℝ) * ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j) = 0 := by
    have hbij : ∑ y : Fin 5 → Bool, (walshSign T y : ℝ) * ∏ j : Fin 5, (boolToReal (y j)) ^ m (Sum.inr j) =
        ∑ y : Fin 5 → Bool, (walshSign T (flipE y) : ℝ) * ∏ j : Fin 5, (boolToReal (flipE y j)) ^ m (Sum.inr j) := by
      refine Finset.sum_bij (fun y _ => flipE y) (fun _ _ => Finset.mem_univ _)
        (fun y₁ _ y₂ _ h => by rw [← hflip_inv y₁, ← hflip_inv y₂, h])
        (fun y _ => ⟨flipE y, Finset.mem_univ _, hflip_inv y⟩) (fun y _ => by rw [hflip_inv y])
    simp_rw [hflip_neg, Finset.sum_neg_distrib] at hbij
    linarith
  rw [hsum0, mul_zero]

/-- Expand a sum over all `y : Fin 5 → Bool` weighted by `krawSumD8 5 (supportOf y).card b` into layers `0..5`. -/
private lemma sum_kraw5_layers (g : (Fin 5 → Bool) → ℤ) (b : ℕ) :
    ∑ y : Fin 5 → Bool, krawSumD8 5 (supportOf y).card b * g y =
    krawSumD8 5 0 b * g (fun _ => false) +
    krawSumD8 5 1 b * (∑ y ∈ layer5 1, g y) +
    krawSumD8 5 2 b * (∑ y ∈ layer5 2, g y) +
    krawSumD8 5 3 b * (∑ y ∈ layer5 3, g y) +
    krawSumD8 5 4 b * (∑ y ∈ layer5 4, g y) +
    krawSumD8 5 5 b * (∑ y ∈ layer5 5, g y) := by
  have hpart :
      ∑ y : Fin 5 → Bool, krawSumD8 5 (supportOf y).card b * g y =
      ∑ ell ∈ Finset.range 6, ∑ y ∈ layer5 ell, krawSumD8 5 ell b * g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin 5 → Bool => (supportOf y).card) (t := Finset.range 6)]
    · apply Finset.sum_congr rfl; intro ell _
      unfold layer5; apply Finset.sum_congr rfl; intro y hy
      rw [(Finset.mem_filter.mp hy).2]
    · intro y _; rw [Finset.mem_range]; have := Finset.card_le_univ (supportOf y); rw [Fintype.card_fin] at this; omega
  rw [hpart]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← Finset.mul_sum]
  have hL0 : layer5 0 = {fun _ => false} := by
    ext y; unfold layer5
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro hy; funext j; cases h : y j
      · rfl
      · exfalso; have : j ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩; rw [hy] at this; simp at this
    · intro hy; subst hy; ext j; simp [supportOf]
  rw [hL0, Finset.sum_singleton]; ring

/-- In Branch E (light-complement even `F̃`), `K_4^5` on `M_3` simplifies to
`5 * M_3(0) - 3 * ∑_{|y|=1} M_3(y) + ∑_{|y|=2} M_3(y) = 0`. -/
private lemma light_even_K4_M3
    (Fev : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (Pev : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ Pev.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) Pev =
        boolToReal (Fev x y))
    (heven : ∀ x y, Fev x (fun b => !y b) = Fev x y) :
    5 * sliceM8 (fun x => Fev x (fun _ => false)) 3 -
      3 * (∑ y ∈ layer5 1, sliceM8 (fun x => Fev x y) 3) +
      (∑ y ∈ layer5 2, sliceM8 (fun x => Fev x y) 3) = 0 := by
  have hv := sliceM8_walsh_vanish Fev Pev hwdeg hrep 3 4 (by omega)
  rw [sum_kraw5_layers] at hv
  have hcomp_sum : ∀ ell : ℕ, ell ≤ 5 →
      ∑ y ∈ layer5 (5 - ell), sliceM8 (fun x => Fev x y) 3 =
      ∑ y ∈ layer5 ell, sliceM8 (fun x => Fev x y) 3 := by
    intro ell hell
    refine Finset.sum_bij (fun y _ => fun b => !y b) ?_ ?_ ?_ ?_
    · intro y hy; unfold layer5 at hy ⊢; rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsc : supportOf (fun b : Fin 5 => !y b) = (supportOf y)ᶜ := by
        ext b; simp [supportOf]
      rw [hsc, Finset.card_compl, Fintype.card_fin, hy.2]; omega
    · intro y₁ _ y₂ _ hEq; funext b; have := congrFun hEq b; simpa using this
    · intro z hz; refine ⟨fun b => !z b, ?_, by funext b; simp⟩
      unfold layer5 at hz ⊢; rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsc : supportOf (fun b : Fin 5 => !z b) = (supportOf z)ᶜ := by ext b; simp [supportOf]
      rw [hsc, Finset.card_compl, Fintype.card_fin, hz.2]
    · intro y _
      have hfeq : (fun x => Fev x (fun b => !y b)) = (fun x => Fev x y) := funext (fun x => heven x y)
      rw [hfeq]
  have h50 : ∑ y ∈ layer5 5, sliceM8 (fun x => Fev x y) 3 = sliceM8 (fun x => Fev x (fun _ => false)) 3 := by
    have h := hcomp_sum 0 (by omega)
    have hL0 : layer5 0 = {fun _ => false} := by
      ext y; unfold layer5
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · intro hy; funext j; cases h' : y j
        · rfl
        · exfalso; have : j ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h'⟩; rw [hy] at this; simp at this
      · intro hy; subst hy; ext j; simp [supportOf]
    simpa [hL0] using h
  have h41 := hcomp_sum 1 (by omega)
  have h32 := hcomp_sum 2 (by omega)
  norm_num at h41 h32
  rw [h50, h41, h32] at hv
  have hk0 : krawSumD8 5 0 4 = 5 := by decide
  have hk1 : krawSumD8 5 1 4 = -3 := by decide
  have hk2 : krawSumD8 5 2 4 = 1 := by decide
  have hk3 : krawSumD8 5 3 4 = 1 := by decide
  have hk4 : krawSumD8 5 4 4 = -3 := by decide
  have hk5 : krawSumD8 5 5 4 = 5 := by decide
  rw [hk0, hk1, hk2, hk3, hk4, hk5] at hv
  linarith

private lemma sliceM8_m0_eq (g : BooleanFun 8) :
    sliceM8 g 0 = if g (fun _ => false) = true then 1 else 0 := by
  unfold sliceM8
  have h0 : Finset.powersetCard 0 (Finset.univ : Finset (Fin 8)) = {∅} := by
    ext U; simp [Finset.mem_powersetCard]
  rw [h0, Finset.sum_singleton]; unfold mobiusCoeff
  have hind : indicator (∅ : Finset (Fin 8)) = fun _ => false := by funext i; simp [indicator]
  simp [hind]; cases g (fun _ => false) <;> rfl

private lemma sliceM8_m0_layer1 (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (h1l : ∀ j : Fin 5, F (fun _ => false) (fun b => decide (b = j)) = true)
    (y : Fin 5 → Bool) (hy : y ∈ layer5 1) :
    sliceM8 (fun x => F x y) 0 = 1 := by
  rw [sliceM8_m0_eq]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy).2
  have hyeq : y = fun b => decide (b = j) := by
    funext b; have : b ∈ ({j} : Finset (Fin 5)) ↔ y b = true := by rw [← hj]; simp [supportOf]
    simp only [Finset.mem_singleton] at this; cases hyb : y b <;> simp_all
  rw [hyeq, h1l j]; rfl

private lemma sliceM8_m0_layer4_N (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (hN : ∀ k : Fin 5, F (fun _ => false) (fun b => decide (b ≠ k)) = false)
    (y : Fin 5 → Bool) (hy : y ∈ layer5 4) :
    sliceM8 (fun x => F x y) 0 = 0 := by
  rw [sliceM8_m0_eq]
  have hc1 : (supportOf y)ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hy).2]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
  have hyeq : y = fun b => decide (b ≠ k) := by
    funext b
    have : b ∈ ({k} : Finset (Fin 5)) ↔ y b = false := by rw [← hk]; simp [supportOf]
    simp only [Finset.mem_singleton] at this
    cases hyb : y b <;> simp_all
  rw [hyeq, hN k]; rfl

/-- Shared-`M_4` exclusion: no valid 8-variable slice with `M_0 = 1` exists when `M_4 ≤ -19`. -/
private lemma slice8_no_m0_1_le_neg19 (m0 m1 m2 m3 m4 : ℤ)
    (hv : ValidSlice8 m0 m1 m2 m3 m4) (hm0 : m0 = 1) (hm4 : m4 ≤ -19) : False := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

/-- Complete base-slice enumeration: any normalized origin-sensitive base slice with `26 ≤ S_2 ≤ 28`
satisfying `ValidSlice8` belongs to the exact 28 Parseval-valid base triples `(S_2, S_3, S_4)`. -/
private lemma base_slice_in_28 (s2 s3 s4 : ℤ)
    (hs2_lo : 26 ≤ s2) (hs2_hi : s2 ≤ 28)
    (hv : ValidSlice8 0 8 (s2 - 56) (s3 - 6 * s2 + 168) (s4 - 5 * s3 + 15 * s2 - 280)) :
    (s2 = 26 ∧ s3 = 27 ∧ s4 = 8) ∨
      (s2 = 26 ∧ s3 = 27 ∧ s4 = 9) ∨
      (s2 = 26 ∧ s3 = 28 ∧ s4 = 12) ∨
      (s2 = 26 ∧ s3 = 28 ∧ s4 = 13) ∨
      (s2 = 26 ∧ s3 = 29 ∧ s4 = 16) ∨
      (s2 = 26 ∧ s3 = 30 ∧ s4 = 20) ∨
      (s2 = 26 ∧ s3 = 31 ∧ s4 = 24) ∨
      (s2 = 26 ∧ s3 = 32 ∧ s4 = 28) ∨
      (s2 = 27 ∧ s3 = 30 ∧ s4 = 11) ∨
      (s2 = 27 ∧ s3 = 31 ∧ s4 = 14) ∨
      (s2 = 27 ∧ s3 = 31 ∧ s4 = 15) ∨
      (s2 = 27 ∧ s3 = 32 ∧ s4 = 18) ∨
      (s2 = 27 ∧ s3 = 32 ∧ s4 = 19) ∨
      (s2 = 27 ∧ s3 = 33 ∧ s4 = 22) ∨
      (s2 = 27 ∧ s3 = 34 ∧ s4 = 26) ∨
      (s2 = 27 ∧ s3 = 35 ∧ s4 = 30) ∨
      (s2 = 27 ∧ s3 = 36 ∧ s4 = 34) ∨
      (s2 = 28 ∧ s3 = 33 ∧ s4 = 13) ∨
      (s2 = 28 ∧ s3 = 34 ∧ s4 = 16) ∨
      (s2 = 28 ∧ s3 = 34 ∧ s4 = 17) ∨
      (s2 = 28 ∧ s3 = 35 ∧ s4 = 20) ∨
      (s2 = 28 ∧ s3 = 35 ∧ s4 = 21) ∨
      (s2 = 28 ∧ s3 = 36 ∧ s4 = 24) ∨
      (s2 = 28 ∧ s3 = 36 ∧ s4 = 25) ∨
      (s2 = 28 ∧ s3 = 37 ∧ s4 = 28) ∨
      (s2 = 28 ∧ s3 = 38 ∧ s4 = 32) ∨
      (s2 = 28 ∧ s3 = 39 ∧ s4 = 36) ∨
      (s2 = 28 ∧ s3 = 40 ∧ s4 = 40) := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs2 : s2 = 26 ∨ s2 = 27 ∨ s2 = 28 := by omega
  rcases hs2 with rfl | rfl | rfl
  · have hs3 : s3 = 27 ∨ s3 = 28 ∨ s3 = 29 ∨ s3 = 30 ∨ s3 = 31 ∨ s3 = 32 := by omega
    rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs4 : s4 = 8 ∨ s4 = 9 := by omega
      rcases hs4 with rfl | rfl
      · exact Or.inl (⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))
    · have hs4 : s4 = 12 ∨ s4 = 13 := by omega
      rcases hs4 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))
    · have hs4 : s4 = 16 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩)))))
    · have hs4 : s4 = 20 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩))))))
    · have hs4 : s4 = 24 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩)))))))
    · have hs4 : s4 = 28 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩))))))))
  · have hs3 : s3 = 30 ∨ s3 = 31 ∨ s3 = 32 ∨ s3 = 33 ∨ s3 = 34 ∨ s3 = 35 ∨ s3 = 36 := by omega
    rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs4 : s4 = 11 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩)))))))))
    · have hs4 : s4 = 14 ∨ s4 = 15 := by omega
      rcases hs4 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))
    · have hs4 : s4 = 18 ∨ s4 = 19 := by omega
      rcases hs4 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))
    · have hs4 : s4 = 22 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩))))))))))))))
    · have hs4 : s4 = 26 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩)))))))))))))))
    · have hs4 : s4 = 30 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩))))))))))))))))
    · have hs4 : s4 = 34 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩)))))))))))))))))
  · have hs3 : s3 = 33 ∨ s3 = 34 ∨ s3 = 35 ∨ s3 = 36 ∨ s3 = 37 ∨ s3 = 38 ∨ s3 = 39 ∨ s3 = 40 := by omega
    rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs4 : s4 = 13 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩))))))))))))))))))
    · have hs4 : s4 = 16 ∨ s4 = 17 := by omega
      rcases hs4 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))))))))
    · have hs4 : s4 = 20 ∨ s4 = 21 := by omega
      rcases hs4 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))))))))))
    · have hs4 : s4 = 24 ∨ s4 = 25 := by omega
      rcases hs4 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))))))))))))
    · have hs4 : s4 = 28 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩)))))))))))))))))))))))))
    · have hs4 : s4 = 32 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩))))))))))))))))))))))))))
    · have hs4 : s4 = 36 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, hs4⟩)))))))))))))))))))))))))))
    · have hs4 : s4 = 40 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((⟨rfl, rfl, hs4⟩))))))))))))))))))))))))))))

-- Compact 4-variable integer slice lower-bound lemmas (85 unique bounds across all 33 Farkas certs)
private lemma slice8_lb_0 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 1) :
    (-94 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_1 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (28 : ℤ) ≤ (0 : ℤ) * m2 + (1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_2 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 1) :
    (-158 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_3 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (-16 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_4 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (64 : ℤ) ≤ (1 : ℤ) * m2 + (3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_5 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 0) :
    (-14 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  subst hm0
  have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_6 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (-230 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_7 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 1) :
    (-88 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_8 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (25 : ℤ) ≤ (0 : ℤ) * m2 + (1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_9 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 1) :
    (-162 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_10 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_11 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (50 : ℤ) ≤ (0 : ℤ) * m2 + (2 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_12 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 0) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_13 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (-234 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_14 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 1) :
    (-99 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_15 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (30 : ℤ) ≤ (0 : ℤ) * m2 + (1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_16 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 1) :
    (-164 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_17 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (-26 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_18 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (77 : ℤ) ≤ (1 : ℤ) * m2 + (3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_19 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 0) :
    (-14 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  subst hm0
  have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_20 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (-241 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_21 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 1) :
    (-95 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_22 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 1) :
    (-174 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_23 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (-4 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_24 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (56 : ℤ) ≤ (0 : ℤ) * m2 + (2 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_25 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 0) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_26 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (-240 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_27 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) (hm0 : m0 = 1) :
    (-75 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_28 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (20 : ℤ) ≤ (0 : ℤ) * m2 + (1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_29 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) (hm0 : m0 = 1) :
    (-150 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_30 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_31 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (40 : ℤ) ≤ (0 : ℤ) * m2 + (2 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_32 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) (hm0 : m0 = 0) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_33 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (-216 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_34 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 1) :
    (-86 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_35 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (-4 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_36 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) (hm0 : m0 = 1) :
    (-82 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_37 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) :
    (23 : ℤ) ≤ (0 : ℤ) * m2 + (1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_38 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) (hm0 : m0 = 1) :
    (-156 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_39 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_40 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) :
    (46 : ℤ) ≤ (0 : ℤ) * m2 + (2 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_41 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) (hm0 : m0 = 0) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_42 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) :
    (-222 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_43 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 1) :
    (-93 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_44 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (72 : ℤ) ≤ (1 : ℤ) * m2 + (3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-17) = 0 ∨ m0 + m1 + m2 + m3 + (-17) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_45 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 1) :
    (-87 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_46 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 1) :
    (-147 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_47 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (-20 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_48 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (66 : ℤ) ≤ (1 : ℤ) * m2 + (3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_49 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 0) :
    (-13 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  subst hm0
  have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_50 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (-225 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_51 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 1) :
    (-98 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_52 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 1) :
    (-120 : ℤ) ≤ (0 : ℤ) * m2 + (-4 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_53 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_54 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 0) :
    (128 : ℤ) ≤ (0 : ℤ) * m2 + (4 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  subst hm0
  have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_55 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (-507 : ℤ) ≤ (0 : ℤ) * m2 + (-12 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_56 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-13)) (hm0 : m0 = 1) :
    (-69 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-13) = 0 ∨ m0 + m1 + m2 + m3 + (-13) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_57 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-13)) :
    (18 : ℤ) ≤ (0 : ℤ) * m2 + (1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-13) = 0 ∨ m0 + m1 + m2 + m3 + (-13) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_58 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-13)) (hm0 : m0 = 1) :
    (-126 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-13) = 0 ∨ m0 + m1 + m2 + m3 + (-13) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_59 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-13)) :
    (-15 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_60 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-13)) :
    (50 : ℤ) ≤ (1 : ℤ) * m2 + (3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-13) = 0 ∨ m0 + m1 + m2 + m3 + (-13) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_61 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-13)) (hm0 : m0 = 0) :
    (-11 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-13) = 0 ∨ m0 + m1 + m2 + m3 + (-13) = 1 := by omega
  subst hm0
  have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_62 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-13)) :
    (-198 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-13) = 0 ∨ m0 + m1 + m2 + m3 + (-13) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_63 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) (hm0 : m0 = 1) :
    (-80 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_64 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) (hm0 : m0 = 1) :
    (-236 : ℤ) ≤ (3 : ℤ) * m2 + (-8 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_65 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (-65 : ℤ) ≤ (-3 : ℤ) * m2 + (-4 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_66 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (145 : ℤ) ≤ (3 : ℤ) * m2 + (8 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_67 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) (hm0 : m0 = 0) :
    (-61 : ℤ) ≤ (-3 : ℤ) * m2 + (-4 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  subst hm0
  have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_68 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (-375 : ℤ) ≤ (3 : ℤ) * m2 + (-8 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-14) = 0 ∨ m0 + m1 + m2 + m3 + (-14) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_69 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) (hm0 : m0 = 1) :
    (-85 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-16) = 0 ∨ m0 + m1 + m2 + m3 + (-16) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_70 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-16)) :
    (47 : ℤ) ≤ (0 : ℤ) * m2 + (2 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_71 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) (hm0 : m0 = 1) :
    (-81 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_72 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) (hm0 : m0 = 1) :
    (-142 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  subst hm0
  have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_73 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) :
    (-19 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_74 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) :
    (61 : ℤ) ≤ (1 : ℤ) * m2 + (3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_75 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) (hm0 : m0 = 0) :
    (-12 : ℤ) ≤ (-1 : ℤ) * m2 + (-1 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  subst hm0
  have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
  rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_76 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-15)) :
    (-214 : ℤ) ≤ (1 : ℤ) * m2 + (-5 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  have hs8' : m0 + m1 + m2 + m3 + (-15) = 0 ∨ m0 + m1 + m2 + m3 + (-15) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_77 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) (hm0 : m0 = 1) :
    (-92 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_78 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_79 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-17)) :
    (52 : ℤ) ≤ (0 : ℤ) * m2 + (2 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, ht1, ht2, ht3, ht4⟩
  omega

private lemma slice8_lb_80 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 1) :
    (-97 : ℤ) ≤ (0 : ℤ) * m2 + (-3 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_81 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 1) :
    (-191 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_82 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (60 : ℤ) ≤ (0 : ℤ) * m2 + (2 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma slice8_lb_83 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) (hm0 : m0 = 0) :
    (0 : ℤ) ≤ (0 : ℤ) * m2 + (0 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  omega

private lemma slice8_lb_84 (m0 m1 m2 m3 : ℤ) (hv : ValidSlice8 m0 m1 m2 m3 (-18)) :
    (-252 : ℤ) ≤ (0 : ℤ) * m2 + (-6 : ℤ) * m3 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩
  have hs8' : m0 + m1 + m2 + m3 + (-18) = 0 ∨ m0 + m1 + m2 + m3 + (-18) = 1 := by omega
  have hm0' : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0' with rfl | rfl
  · have hm1' : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm1' : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hs8' with hs8' | hs8' <;> rcases hm1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 4000000 in
/-- Core split-variable proof of the `D = 8, w = (2^8, 1^5)` Three-Profile Reduction (`S_2(F_0) = 28`). -/
private lemma d8_85_three_profile_reduction_split
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (h0 : F (fun _ => false) (fun _ => false) = false)
    (h1h : ∀ i : Fin 8, F (fun a => decide (a = i)) (fun _ => false) = true)
    (h1l : ∀ j : Fin 5, F (fun _ => false) (fun b => decide (b = j)) = true) :
    let F0 : BooleanFun 8 := fun x => F x (fun _ => false)
    sliceS8 F0 2 = 28 ∧
    ((sliceS8 F0 3 = 33 ∧ sliceS8 F0 4 = 13) ∨
     (sliceS8 F0 3 = 34 ∧ sliceS8 F0 4 = 16) ∨
     (sliceS8 F0 3 = 35 ∧ sliceS8 F0 4 = 21 ∧
      ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true)) := by
  dsimp only
  let F0 : BooleanFun 8 := fun x => F x (fun _ => false)
  have h26 : 26 ≤ sliceS8 F0 2 := by
    unfold sliceS8
    have h := (d8_85_forced_layer_bounds_split F P hwdeg hrep h0 h1h h1l).1
    exact_mod_cast h
  have hslice_valid : ∀ y : Fin 5 → Bool,
      ValidSlice8 (sliceM8 (fun x => F x y) 0) (sliceM8 (fun x => F x y) 1)
        (sliceM8 (fun x => F x y) 2) (sliceM8 (fun x => F x y) 3) (sliceM8 (fun x => F x y) 4) :=
    slice8_valid_from_d8 F P hwdeg hrep
  have hM4_const : ∀ y : Fin 5 → Bool, sliceM8 (fun x => F x y) 4 = sliceM8 F0 4 :=
    sliceM8_m4_const F P hwdeg hrep
  -- Light-variable Walsh vanishing identities (`K_3, K_4, K_5` on `M_3` and `K_5` on `M_2`)!
  have hK3_M3 : 10 * sliceM8 F0 3 - 2 * (∑ y ∈ layer5 1, sliceM8 (fun x => F x y) 3) -
      2 * (∑ y ∈ layer5 2, sliceM8 (fun x => F x y) 3) + 2 * (∑ y ∈ layer5 3, sliceM8 (fun x => F x y) 3) +
      2 * (∑ y ∈ layer5 4, sliceM8 (fun x => F x y) 3) - 10 * (∑ y ∈ layer5 5, sliceM8 (fun x => F x y) 3) = 0 := by
    have h := sliceM8_walsh_vanish F P hwdeg hrep 3 3 (by omega)
    rw [sum_kraw5_layers] at h
    have k0 : krawSumD8 5 0 3 = 10 := by decide
    have k1 : krawSumD8 5 1 3 = -2 := by decide
    have k2 : krawSumD8 5 2 3 = -2 := by decide
    have k3 : krawSumD8 5 3 3 = 2 := by decide
    have k4 : krawSumD8 5 4 3 = 2 := by decide
    have k5 : krawSumD8 5 5 3 = -10 := by decide
    rw [k0, k1, k2, k3, k4, k5] at h; linarith
  have hK4_M3 : 5 * sliceM8 F0 3 - 3 * (∑ y ∈ layer5 1, sliceM8 (fun x => F x y) 3) +
      (∑ y ∈ layer5 2, sliceM8 (fun x => F x y) 3) + (∑ y ∈ layer5 3, sliceM8 (fun x => F x y) 3) -
      3 * (∑ y ∈ layer5 4, sliceM8 (fun x => F x y) 3) + 5 * (∑ y ∈ layer5 5, sliceM8 (fun x => F x y) 3) = 0 := by
    have h := sliceM8_walsh_vanish F P hwdeg hrep 3 4 (by omega)
    rw [sum_kraw5_layers] at h
    have k0 : krawSumD8 5 0 4 = 5 := by decide
    have k1 : krawSumD8 5 1 4 = -3 := by decide
    have k2 : krawSumD8 5 2 4 = 1 := by decide
    have k3 : krawSumD8 5 3 4 = 1 := by decide
    have k4 : krawSumD8 5 4 4 = -3 := by decide
    have k5 : krawSumD8 5 5 4 = 5 := by decide
    rw [k0, k1, k2, k3, k4, k5] at h; linarith
  have hK5_M3 : sliceM8 F0 3 - (∑ y ∈ layer5 1, sliceM8 (fun x => F x y) 3) +
      (∑ y ∈ layer5 2, sliceM8 (fun x => F x y) 3) - (∑ y ∈ layer5 3, sliceM8 (fun x => F x y) 3) +
      (∑ y ∈ layer5 4, sliceM8 (fun x => F x y) 3) - (∑ y ∈ layer5 5, sliceM8 (fun x => F x y) 3) = 0 := by
    have h := sliceM8_walsh_vanish F P hwdeg hrep 3 5 (by omega)
    rw [sum_kraw5_layers] at h
    have k0 : krawSumD8 5 0 5 = 1 := by decide
    have k1 : krawSumD8 5 1 5 = -1 := by decide
    have k2 : krawSumD8 5 2 5 = 1 := by decide
    have k3 : krawSumD8 5 3 5 = -1 := by decide
    have k4 : krawSumD8 5 4 5 = 1 := by decide
    have k5 : krawSumD8 5 5 5 = -1 := by decide
    rw [k0, k1, k2, k3, k4, k5] at h; linarith
  have hK5_M2 : sliceM8 F0 2 - (∑ y ∈ layer5 1, sliceM8 (fun x => F x y) 2) +
      (∑ y ∈ layer5 2, sliceM8 (fun x => F x y) 2) - (∑ y ∈ layer5 3, sliceM8 (fun x => F x y) 2) +
      (∑ y ∈ layer5 4, sliceM8 (fun x => F x y) 2) - (∑ y ∈ layer5 5, sliceM8 (fun x => F x y) 2) = 0 := by
    have h := sliceM8_walsh_vanish F P hwdeg hrep 2 5 (by omega)
    rw [sum_kraw5_layers] at h
    have k0 : krawSumD8 5 0 5 = 1 := by decide
    have k1 : krawSumD8 5 1 5 = -1 := by decide
    have k2 : krawSumD8 5 2 5 = 1 := by decide
    have k3 : krawSumD8 5 3 5 = -1 := by decide
    have k4 : krawSumD8 5 4 5 = 1 := by decide
    have k5 : krawSumD8 5 5 5 = -1 := by decide
    rw [k0, k1, k2, k3, k4, k5] at h; linarith
  -- Express `sliceM8 F0 0..4` in terms of `s2 = sliceS8 F0 2`, `s3 = sliceS8 F0 3`, `s4 = sliceS8 F0 4`!
  have hdegF0 : ∀ U : Finset (Fin 8), 4 < U.card → mobiusCoeff F0 U = 0 := by
    intro U hU
    let sub0 : (Fin 8 ⊕ Fin 5) → MvPolynomial (Fin 8) ℝ := Sum.elim MvPolynomial.X (fun _ => 0)
    let P0 : MvPolynomial (Fin 8) ℝ := MvPolynomial.bind₁ sub0 P
    refine mobiusCoeff_eq_zero_of_wdeg_gt (D := 4) (fun _ => 1) F0 P0 ?_ ?_ (by simpa using hU)
    · intro m hm
      have hPsum : P0 = ∑ m₀ ∈ P.support,
          MvPolynomial.C (P.coeff m₀ * ∏ j : Fin 5, (0 : ℝ) ^ m₀ (Sum.inr j)) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1 := by
        dsimp only [P0]; conv_lhs => rw [MvPolynomial.as_sum (p := P)]
        rw [map_sum]; apply Finset.sum_congr rfl; intro m₀ _
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
        simp_rw [map_pow, MvPolynomial.bind₁_X_right]
        have hprod_all : ∏ v ∈ m₀.support, (sub0 v) ^ m₀ v = ∏ v : Fin 8 ⊕ Fin 5, (sub0 v) ^ m₀ v :=
          Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
        rw [hprod_all, Fintype.prod_sum_type]; simp only [sub0, Sum.elim_inl, Sum.elim_inr]
        have hCprod : ∏ j : Fin 5, (0 : MvPolynomial (Fin 8) ℝ) ^ m₀ (Sum.inr j) =
            MvPolynomial.C (∏ j : Fin 5, (0 : ℝ) ^ m₀ (Sum.inr j)) := by
          have : (0 : MvPolynomial (Fin 8) ℝ) = MvPolynomial.C (0 : ℝ) := by simp
          simp only [this, ← map_pow, ← map_prod]
        have hmon : ∏ i : Fin 8, (MvPolynomial.X i : MvPolynomial (Fin 8) ℝ) ^ m₀ (Sum.inl i) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]; symm
          refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          have : (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) i = 0 :=
            Finsupp.notMem_support_iff.mp hi
          simpa using congrArg (fun e => (MvPolynomial.X i : MvPolynomial (Fin 8) ℝ) ^ e) this
        rw [hCprod, hmon, ← mul_assoc, mul_right_comm (MvPolynomial.C (P.coeff m₀)), ← map_mul]
      rw [hPsum] at hm
      have hex : ∃ m₀ ∈ P.support, m ∈ (MvPolynomial.C (P.coeff m₀ * ∏ j : Fin 5, (0 : ℝ) ^ m₀ (Sum.inr j)) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1).support := by
        classical
        by_contra hno
        push_neg at hno
        have h0' : (∑ m₀ ∈ P.support, MvPolynomial.C (P.coeff m₀ * ∏ j : Fin 5, (0 : ℝ) ^ m₀ (Sum.inr j)) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) 1).coeff m = 0 := by
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero (fun m₀ hm₀ => MvPolynomial.notMem_support_iff.mp (hno m₀ hm₀))
        exact (MvPolynomial.mem_support_iff.mp hm) h0'
      obtain ⟨m₀, hm₀, hmm⟩ := hex
      have hmeq : m = Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i)) := by
        by_contra hne; apply MvPolynomial.mem_support_iff.mp hmm
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
      subst hmeq
      have hw := hwdeg m₀ hm₀
      have hsum2 : 2 * (∑ i : Fin 8, 1 * (Finsupp.equivFunOnFinite.symm (fun i : Fin 8 => m₀ (Sum.inl i))) i) =
          ∑ i : Fin 8, 2 * m₀ (Sum.inl i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp
      omega
    · intro x; dsimp only [P0]; rw [eval_bind1_d8]
      have harg : (fun v => MvPolynomial.eval (fun i => boolToReal (x i)) (sub0 v)) =
          Sum.elim (fun i => boolToReal (x i)) (fun _ => boolToReal false) := by
        funext v; cases v <;> simp [sub0, boolToReal]
      rw [harg, hrep x (fun _ => false)]
  have hSk0 := sliceS8_eq_sum_sliceM8 F0 hdegF0
  have hs0_eq := hSk0 0; have hs1_eq := hSk0 1; have hs2_eq := hSk0 2; have hs3_eq := hSk0 3; have hs4_eq := hSk0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at hs0_eq hs1_eq hs2_eq hs3_eq hs4_eq
  norm_num at hs0_eq hs1_eq hs2_eq hs3_eq hs4_eq
  have hM0_0 : sliceM8 F0 0 = 0 := by rw [sliceM8_m0_eq]; simp [F0, h0]
  have hS1_0 : sliceS8 F0 1 = 8 := by
    unfold sliceS8
    have hflt : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ F0 x = true) =
        Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hx1; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx1
      have hxeq : x = fun a => decide (a = i) := by
        funext a; have : a ∈ ({i} : Finset (Fin 8)) ↔ x a = true := by rw [← hi]; simp [supportOf]
        simp only [Finset.mem_singleton] at this; cases hxa : x a <;> simp_all
      rw [hxeq]; exact h1h i
    rw [hflt, card_layer_d8]; norm_num
  have hM1_0 : sliceM8 F0 1 = 8 := by omega
  set s2 := sliceS8 F0 2
  set s3 := sliceS8 F0 3
  set s4 := sliceS8 F0 4
  have hM2_eq : sliceM8 F0 2 = s2 - 56 := by omega
  have hM3_eq : sliceM8 F0 3 = s3 - 6 * s2 + 168 := by omega
  have hM4_eq : sliceM8 F0 4 = s4 - 5 * s3 + 15 * s2 - 280 := by omega
  have hv0 : ValidSlice8 0 8 (s2 - 56) (s3 - 6 * s2 + 168) (s4 - 5 * s3 + 15 * s2 - 280) := by
    have hv := hslice_valid (fun _ => false)
    change ValidSlice8 (sliceM8 F0 0) (sliceM8 F0 1) (sliceM8 F0 2) (sliceM8 F0 3) (sliceM8 F0 4) at hv
    rwa [hM0_0, hM1_0, hM2_eq, hM3_eq, hM4_eq] at hv
  have hs2_hi : s2 ≤ 28 := by rcases hv0 with ⟨_, _, h2, _⟩; omega
  have h28 := base_slice_in_28 s2 s3 s4 h26 hs2_hi hv0
  -- Split into the 28 Parseval-valid base cases!
  rcases h28 with hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase |
    hcase
  · -- Case 0: S=[0, 8, 26, 27, 8, 2, 6, 3, 0], M4=-17 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [94, -28, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -17 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 39 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-470 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-470 : ℤ) = ∑ _y ∈ layer5 1, (-94 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_0 _ _ _ _ hv hm0
              linarith
      have hL2 : (280 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (280 : ℤ) = ∑ _y ∈ layer5 2, (28 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_1 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [158, 16, -64, 14, 230, 0, 1, 1, 0, -1], vb = -5 < 0
      have hN1 : (-790 : ℤ) ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-790 : ℤ) = ∑ _y ∈ layer5 1, (-158 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_2 _ _ _ _ hv hm0
              linarith
      have hN2 : (-160 : ℤ) ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-160 : ℤ) = ∑ _y ∈ layer5 2, (-16 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_3 _ _ _ _ hv
              linarith
      have hN3 : (640 : ℤ) ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (640 : ℤ) = ∑ _y ∈ layer5 3, (64 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_4 _ _ _ _ hv
              linarith
      have hN4 : (-70 : ℤ) ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-70 : ℤ) = ∑ _y ∈ layer5 4, (-14 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_5 _ _ _ _ hv hm0
              linarith
      have hN5 : (-230 : ℤ) ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-230 : ℤ) = ∑ _y ∈ layer5 5, (-230 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_6 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -30 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 39 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 1: S=[0, 8, 26, 27, 9, 6, 12, 7, 1], M4=-16 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [88, -25, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -16 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 39 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-440 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-440 : ℤ) = ∑ _y ∈ layer5 1, (-88 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_7 _ _ _ _ hv hm0
              linarith
      have hL2 : (250 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (250 : ℤ) = ∑ _y ∈ layer5 2, (25 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_8 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [162, 0, -50, 0, 234, 0, 1, 1, 1, 0], vb = -80 < 0
      have hN1 : (-810 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-810 : ℤ) = ∑ _y ∈ layer5 1, (-162 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_9 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_10 _ _ _ _ hv
              linarith
      have hN3 : (500 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (500 : ℤ) = ∑ _y ∈ layer5 3, (50 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_11 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_12 _ _ _ _ hv hm0
              linarith
      have hN5 : (-234 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-234 : ℤ) = ∑ _y ∈ layer5 5, (-234 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_13 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -30 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 39 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 2: S=[0, 8, 26, 28, 12, 8, 10, 4, 0], M4=-18 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [99, -30, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -18 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 40 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-495 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-495 : ℤ) = ∑ _y ∈ layer5 1, (-99 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_14 _ _ _ _ hv hm0
              linarith
      have hL2 : (300 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (300 : ℤ) = ∑ _y ∈ layer5 2, (30 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_15 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [164, 26, -77, 14, 241, 0, 1, 1, 0, -1], vb = -9 < 0
      have hN1 : (-820 : ℤ) ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-820 : ℤ) = ∑ _y ∈ layer5 1, (-164 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_16 _ _ _ _ hv hm0
              linarith
      have hN2 : (-260 : ℤ) ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-260 : ℤ) = ∑ _y ∈ layer5 2, (-26 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_17 _ _ _ _ hv
              linarith
      have hN3 : (770 : ℤ) ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (770 : ℤ) = ∑ _y ∈ layer5 3, (77 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_18 _ _ _ _ hv
              linarith
      have hN4 : (-70 : ℤ) ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-70 : ℤ) = ∑ _y ∈ layer5 4, (-14 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_19 _ _ _ _ hv hm0
              linarith
      have hN5 : (-241 : ℤ) ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-241 : ℤ) = ∑ _y ∈ layer5 5, (-241 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_20 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -30 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 40 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 3: S=[0, 8, 26, 28, 13, 12, 16, 8, 1], M4=-17 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [95, -28, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -17 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 40 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-475 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-475 : ℤ) = ∑ _y ∈ layer5 1, (-95 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_21 _ _ _ _ hv hm0
              linarith
      have hL2 : (280 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (280 : ℤ) = ∑ _y ∈ layer5 2, (28 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_1 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [174, 4, -56, 0, 240, 0, 1, 1, 1, 0], vb = -50 < 0
      have hN1 : (-870 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-870 : ℤ) = ∑ _y ∈ layer5 1, (-174 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_22 _ _ _ _ hv hm0
              linarith
      have hN2 : (-40 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-40 : ℤ) = ∑ _y ∈ layer5 2, (-4 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_23 _ _ _ _ hv
              linarith
      have hN3 : (560 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (560 : ℤ) = ∑ _y ∈ layer5 3, (56 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_24 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_25 _ _ _ _ hv hm0
              linarith
      have hN5 : (-240 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-240 : ℤ) = ∑ _y ∈ layer5 5, (-240 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_26 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -30 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 40 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 4: S=[0, 8, 26, 29, 16, 14, 14, 5, 0], M4=-19 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -19 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 5: S=[0, 8, 26, 30, 20, 20, 18, 6, 0], M4=-20 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -20 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 6: S=[0, 8, 26, 31, 24, 26, 22, 7, 0], M4=-21 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -21 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 7: S=[0, 8, 26, 32, 28, 32, 26, 8, 0], M4=-22 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -22 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 8: S=[0, 8, 27, 30, 11, 4, 9, 6, 1], M4=-14 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [75, -20, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -14 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 36 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-375 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-375 : ℤ) = ∑ _y ∈ layer5 1, (-75 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_27 _ _ _ _ hv hm0
              linarith
      have hL2 : (200 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (200 : ℤ) = ∑ _y ∈ layer5 2, (20 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_28 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [150, 0, -40, 0, 216, 0, 1, 1, 1, 0], vb = -10 < 0
      have hN1 : (-750 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-750 : ℤ) = ∑ _y ∈ layer5 1, (-150 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_29 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_30 _ _ _ _ hv
              linarith
      have hN3 : (400 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (400 : ℤ) = ∑ _y ∈ layer5 3, (40 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_31 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_32 _ _ _ _ hv hm0
              linarith
      have hN5 : (-216 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-216 : ℤ) = ∑ _y ∈ layer5 5, (-216 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_33 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -29 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 36 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 9: S=[0, 8, 27, 31, 14, 6, 7, 3, 0], M4=-16 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [86, -25, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -16 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 37 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-430 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-430 : ℤ) = ∑ _y ∈ layer5 1, (-86 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_34 _ _ _ _ hv hm0
              linarith
      have hL2 : (250 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (250 : ℤ) = ∑ _y ∈ layer5 2, (25 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_8 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [162, 4, -50, 0, 234, 0, 1, 1, 1, 0], vb = -8 < 0
      have hN1 : (-810 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-810 : ℤ) = ∑ _y ∈ layer5 1, (-162 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_9 _ _ _ _ hv hm0
              linarith
      have hN2 : (-40 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-40 : ℤ) = ∑ _y ∈ layer5 2, (-4 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_35 _ _ _ _ hv
              linarith
      have hN3 : (500 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (500 : ℤ) = ∑ _y ∈ layer5 3, (50 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_11 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_12 _ _ _ _ hv hm0
              linarith
      have hN5 : (-234 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-234 : ℤ) = ∑ _y ∈ layer5 5, (-234 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_13 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -29 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 37 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 10: S=[0, 8, 27, 31, 15, 10, 13, 7, 1], M4=-15 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [82, -23, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -15 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 37 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-410 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-410 : ℤ) = ∑ _y ∈ layer5 1, (-82 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_36 _ _ _ _ hv hm0
              linarith
      have hL2 : (230 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (230 : ℤ) = ∑ _y ∈ layer5 2, (23 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_37 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [156, 0, -46, 0, 222, 0, 1, 1, 1, 0], vb = -50 < 0
      have hN1 : (-780 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-780 : ℤ) = ∑ _y ∈ layer5 1, (-156 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_38 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_39 _ _ _ _ hv
              linarith
      have hN3 : (460 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (460 : ℤ) = ∑ _y ∈ layer5 3, (46 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_40 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_41 _ _ _ _ hv hm0
              linarith
      have hN5 : (-222 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-222 : ℤ) = ∑ _y ∈ layer5 5, (-222 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_42 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -29 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 37 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 11: S=[0, 8, 27, 32, 18, 12, 11, 4, 0], M4=-17 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [93, -28, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -17 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 38 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-465 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-465 : ℤ) = ∑ _y ∈ layer5 1, (-93 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_43 _ _ _ _ hv hm0
              linarith
      have hL2 : (280 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (280 : ℤ) = ∑ _y ∈ layer5 2, (28 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_1 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [158, 16, -72, 14, 230, 0, 1, 1, 0, -1], vb = -69 < 0
      have hN1 : (-790 : ℤ) ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-790 : ℤ) = ∑ _y ∈ layer5 1, (-158 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_2 _ _ _ _ hv hm0
              linarith
      have hN2 : (-160 : ℤ) ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-160 : ℤ) = ∑ _y ∈ layer5 2, (-16 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_3 _ _ _ _ hv
              linarith
      have hN3 : (720 : ℤ) ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (720 : ℤ) = ∑ _y ∈ layer5 3, (72 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_44 _ _ _ _ hv
              linarith
      have hN4 : (-70 : ℤ) ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-70 : ℤ) = ∑ _y ∈ layer5 4, (-14 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_5 _ _ _ _ hv hm0
              linarith
      have hN5 : (-230 : ℤ) ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-230 : ℤ) = ∑ _y ∈ layer5 5, (-230 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_6 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -29 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 38 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 12: S=[0, 8, 27, 32, 19, 16, 17, 8, 1], M4=-16 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [87, -25, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -16 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 38 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-435 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-435 : ℤ) = ∑ _y ∈ layer5 1, (-87 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_45 _ _ _ _ hv hm0
              linarith
      have hL2 : (250 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (250 : ℤ) = ∑ _y ∈ layer5 2, (25 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_8 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [147, 20, -66, 13, 225, 0, 1, 1, 0, -1], vb = -34 < 0
      have hN1 : (-735 : ℤ) ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-735 : ℤ) = ∑ _y ∈ layer5 1, (-147 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_46 _ _ _ _ hv hm0
              linarith
      have hN2 : (-200 : ℤ) ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-200 : ℤ) = ∑ _y ∈ layer5 2, (-20 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_47 _ _ _ _ hv
              linarith
      have hN3 : (660 : ℤ) ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (660 : ℤ) = ∑ _y ∈ layer5 3, (66 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_48 _ _ _ _ hv
              linarith
      have hN4 : (-65 : ℤ) ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-65 : ℤ) = ∑ _y ∈ layer5 4, (-13 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_49 _ _ _ _ hv hm0
              linarith
      have hN5 : (-225 : ℤ) ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-225 : ℤ) = ∑ _y ∈ layer5 5, (-225 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_50 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -29 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 38 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 13: S=[0, 8, 27, 33, 22, 18, 15, 5, 0], M4=-18 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [98, -30, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -18 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 39 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-490 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-490 : ℤ) = ∑ _y ∈ layer5 1, (-98 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_51 _ _ _ _ hv hm0
              linarith
      have hL2 : (300 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (300 : ℤ) = ∑ _y ∈ layer5 2, (30 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_15 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [120, 0, 0, -128, 507, 0, 1, 0, 2, 0], vb = -1 < 0
      have hN1 : (-600 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-600 : ℤ) = ∑ _y ∈ layer5 1, (-120 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_52 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_53 _ _ _ _ hv
              linarith
      have hN3 : (0 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 3, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_53 _ _ _ _ hv
              linarith
      have hN4 : (640 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (640 : ℤ) = ∑ _y ∈ layer5 4, (128 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_54 _ _ _ _ hv hm0
              linarith
      have hN5 : (-507 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-12 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-507 : ℤ) = ∑ _y ∈ layer5 5, (-507 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-12 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_55 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -29 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 39 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 14: S=[0, 8, 27, 34, 26, 24, 19, 6, 0], M4=-19 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -19 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 15: S=[0, 8, 27, 35, 30, 30, 23, 7, 0], M4=-20 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -20 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 16: S=[0, 8, 27, 36, 34, 36, 27, 8, 0], M4=-21 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -21 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 17: P1 (survives)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    refine ⟨by omega, Or.inl ?_⟩
    omega
  · -- Case 18: P2 (survives)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    refine ⟨by omega, Or.inr (Or.inl ?_)⟩
    omega
  · -- Case 19: S=[0, 8, 28, 34, 17, 8, 10, 6, 1], M4=-13 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [69, -18, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -13 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 34 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-345 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-345 : ℤ) = ∑ _y ∈ layer5 1, (-69 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_56 _ _ _ _ hv hm0
              linarith
      have hL2 : (180 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (180 : ℤ) = ∑ _y ∈ layer5 2, (18 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_57 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [126, 15, -50, 11, 198, 0, 1, 1, 0, -1], vb = -5 < 0
      have hN1 : (-630 : ℤ) ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-630 : ℤ) = ∑ _y ∈ layer5 1, (-126 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -13 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_58 _ _ _ _ hv hm0
              linarith
      have hN2 : (-150 : ℤ) ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-150 : ℤ) = ∑ _y ∈ layer5 2, (-15 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -13 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_59 _ _ _ _ hv
              linarith
      have hN3 : (500 : ℤ) ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (500 : ℤ) = ∑ _y ∈ layer5 3, (50 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -13 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_60 _ _ _ _ hv
              linarith
      have hN4 : (-55 : ℤ) ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-55 : ℤ) = ∑ _y ∈ layer5 4, (-11 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -13 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_61 _ _ _ _ hv hm0
              linarith
      have hN5 : (-198 : ℤ) ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-198 : ℤ) = ∑ _y ∈ layer5 5, (-198 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -13 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_62 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -28 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 34 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 20: S=[0, 8, 28, 35, 20, 10, 8, 3, 0], M4=-15 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [80, -23, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -15 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 35 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-400 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-400 : ℤ) = ∑ _y ∈ layer5 1, (-80 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_63 _ _ _ _ hv hm0
              linarith
      have hL2 : (230 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (230 : ℤ) = ∑ _y ∈ layer5 2, (23 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_37 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [156, 0, -46, 0, 222, 0, 1, 1, 1, 0], vb = -18 < 0
      have hN1 : (-780 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-780 : ℤ) = ∑ _y ∈ layer5 1, (-156 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_38 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_39 _ _ _ _ hv
              linarith
      have hN3 : (460 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (460 : ℤ) = ∑ _y ∈ layer5 3, (46 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_40 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_41 _ _ _ _ hv hm0
              linarith
      have hN5 : (-222 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-222 : ℤ) = ∑ _y ∈ layer5 5, (-222 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_42 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -28 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 35 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 21: P3 (survives Branch E only; Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)⟩
    by_contra hN_raw
    push_neg at hN_raw
    have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
      intro k; have hk := hN_raw k
      cases h : F (fun _ => false) (fun j => decide (j ≠ k))
      · rfl
      · exact absurd h hk
    -- Branch N Farkas: v = [236, 65, -145, 61, 375, 0, 2, 2, -2, -3], vb = -4 < 0
    have hN1 : (-1180 : ℤ) ≤ ∑ y ∈ layer5 1, ((3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-8 : ℤ) * sliceM8 (fun x => F x y) 3) := by
      calc (-1180 : ℤ) = ∑ _y ∈ layer5 1, (-236 : ℤ) := by
            rw [Finset.sum_const, card_layer5_1]; norm_num
        _ ≤ ∑ y ∈ layer5 1, ((3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-8 : ℤ) * sliceM8 (fun x => F x y) 3) := by
            apply Finset.sum_le_sum; intro y hy
            have hv := hslice_valid y
            have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
            rw [hm4] at hv
            have hm0 := sliceM8_m0_layer1 F h1l y hy
            have hb := slice8_lb_64 _ _ _ _ hv hm0
            linarith
    have hN2 : (-650 : ℤ) ≤ ∑ y ∈ layer5 2, ((-3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
      calc (-650 : ℤ) = ∑ _y ∈ layer5 2, (-65 : ℤ) := by
            rw [Finset.sum_const, card_layer5_2]; norm_num
        _ ≤ ∑ y ∈ layer5 2, ((-3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
            apply Finset.sum_le_sum; intro y hy
            have hv := hslice_valid y
            have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
            rw [hm4] at hv
            have hb := slice8_lb_65 _ _ _ _ hv
            linarith
    have hN3 : (1450 : ℤ) ≤ ∑ y ∈ layer5 3, ((3 : ℤ) * sliceM8 (fun x => F x y) 2 + (8 : ℤ) * sliceM8 (fun x => F x y) 3) := by
      calc (1450 : ℤ) = ∑ _y ∈ layer5 3, (145 : ℤ) := by
            rw [Finset.sum_const, card_layer5_3]; norm_num
        _ ≤ ∑ y ∈ layer5 3, ((3 : ℤ) * sliceM8 (fun x => F x y) 2 + (8 : ℤ) * sliceM8 (fun x => F x y) 3) := by
            apply Finset.sum_le_sum; intro y hy
            have hv := hslice_valid y
            have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
            rw [hm4] at hv
            have hb := slice8_lb_66 _ _ _ _ hv
            linarith
    have hN4 : (-305 : ℤ) ≤ ∑ y ∈ layer5 4, ((-3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
      calc (-305 : ℤ) = ∑ _y ∈ layer5 4, (-61 : ℤ) := by
            rw [Finset.sum_const, card_layer5_4]; norm_num
        _ ≤ ∑ y ∈ layer5 4, ((-3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-4 : ℤ) * sliceM8 (fun x => F x y) 3) := by
            apply Finset.sum_le_sum; intro y hy
            have hv := hslice_valid y
            have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
            rw [hm4] at hv
            have hm0 := sliceM8_m0_layer4_N F hN y hy
            have hb := slice8_lb_67 _ _ _ _ hv hm0
            linarith
    have hN5 : (-375 : ℤ) ≤ ∑ y ∈ layer5 5, ((3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-8 : ℤ) * sliceM8 (fun x => F x y) 3) := by
      calc (-375 : ℤ) = ∑ _y ∈ layer5 5, (-375 : ℤ) := by
            rw [Finset.sum_const, card_layer5_5]; norm_num
        _ ≤ ∑ y ∈ layer5 5, ((3 : ℤ) * sliceM8 (fun x => F x y) 2 + (-8 : ℤ) * sliceM8 (fun x => F x y) 3) := by
            apply Finset.sum_le_sum; intro y hy
            have hv := hslice_valid y
            have hm4 : sliceM8 (fun x => F x y) 4 = -14 := by rw [hM4_const]; omega
            rw [hm4] at hv
            have hb := slice8_lb_68 _ _ _ _ hv
            linarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
    have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -28 := by omega
    have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 35 := by omega
    linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 22: S=[0, 8, 28, 36, 24, 16, 12, 4, 0], M4=-16 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [85, -25, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -16 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 36 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-425 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-425 : ℤ) = ∑ _y ∈ layer5 1, (-85 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_69 _ _ _ _ hv hm0
              linarith
      have hL2 : (250 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (250 : ℤ) = ∑ _y ∈ layer5 2, (25 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_8 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [162, 0, -47, 0, 234, 0, 1, 1, 1, 0], vb = -2 < 0
      have hN1 : (-810 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-810 : ℤ) = ∑ _y ∈ layer5 1, (-162 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_9 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_10 _ _ _ _ hv
              linarith
      have hN3 : (470 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (470 : ℤ) = ∑ _y ∈ layer5 3, (47 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_70 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_12 _ _ _ _ hv hm0
              linarith
      have hN5 : (-234 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-234 : ℤ) = ∑ _y ∈ layer5 5, (-234 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -16 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_13 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -28 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 36 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 23: S=[0, 8, 28, 36, 25, 20, 18, 8, 1], M4=-15 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [81, -23, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -15 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 36 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-405 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-405 : ℤ) = ∑ _y ∈ layer5 1, (-81 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_71 _ _ _ _ hv hm0
              linarith
      have hL2 : (230 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (230 : ℤ) = ∑ _y ∈ layer5 2, (23 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_37 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [142, 19, -61, 12, 214, 0, 1, 1, 0, -1], vb = -4 < 0
      have hN1 : (-710 : ℤ) ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-710 : ℤ) = ∑ _y ∈ layer5 1, (-142 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_72 _ _ _ _ hv hm0
              linarith
      have hN2 : (-190 : ℤ) ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-190 : ℤ) = ∑ _y ∈ layer5 2, (-19 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_73 _ _ _ _ hv
              linarith
      have hN3 : (610 : ℤ) ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (610 : ℤ) = ∑ _y ∈ layer5 3, (61 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (3 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_74 _ _ _ _ hv
              linarith
      have hN4 : (-60 : ℤ) ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-60 : ℤ) = ∑ _y ∈ layer5 4, (-12 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((-1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-1 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_75 _ _ _ _ hv hm0
              linarith
      have hN5 : (-214 : ℤ) ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-214 : ℤ) = ∑ _y ∈ layer5 5, (-214 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((1 : ℤ) * sliceM8 (fun x => F x y) 2 + (-5 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -15 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_76 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -28 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 36 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 24: S=[0, 8, 28, 37, 28, 22, 16, 5, 0], M4=-17 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [92, -28, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -17 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 37 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-460 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-460 : ℤ) = ∑ _y ∈ layer5 1, (-92 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_77 _ _ _ _ hv hm0
              linarith
      have hL2 : (280 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (280 : ℤ) = ∑ _y ∈ layer5 2, (28 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_1 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [174, 0, -52, 0, 240, 0, 1, 1, 1, 0], vb = -2 < 0
      have hN1 : (-870 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-870 : ℤ) = ∑ _y ∈ layer5 1, (-174 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_22 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_78 _ _ _ _ hv
              linarith
      have hN3 : (520 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (520 : ℤ) = ∑ _y ∈ layer5 3, (52 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_79 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_25 _ _ _ _ hv hm0
              linarith
      have hN5 : (-240 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-240 : ℤ) = ∑ _y ∈ layer5 5, (-240 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -17 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_26 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -28 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 37 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 25: S=[0, 8, 28, 38, 32, 28, 20, 6, 0], M4=-18 (both Branch E and Branch N refuted!)
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    by_cases hE : ∃ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = true
    ·
      -- Branch E Farkas: v = [97, -30, 0, 1], vb = -5 < 0
      obtain ⟨k_fold, hk_fold⟩ := hE
      obtain ⟨Fev, Pev, hwPev, hrepPev, _, _, h1lev, hevenev, hbaseev⟩ :=
        light_evenization_d8 F P hwdeg hrep h0 h1h h1l k_fold hk_fold
      have hK4_E := light_even_K4_M3 Fev Pev hwPev hrepPev hevenev
      have hM4ev : ∀ y : Fin 5 → Bool, sliceM8 (fun x => Fev x y) 4 = -18 := by
        intro y
        rw [sliceM8_m4_const Fev Pev hwPev hrepPev y]
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hM3ev_0 : sliceM8 (fun x => Fev x (fun _ => false)) 3 = 38 := by
        have hfeq : (fun x => Fev x (fun _ => false)) = F0 := funext hbaseev
        rw [hfeq]; omega
      have hL1 : (-485 : ℤ) ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (-485 : ℤ) = ∑ _y ∈ layer5 1, (-97 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, (-3 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y hy
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              have hm0 := sliceM8_m0_layer1 Fev h1lev y hy
              rw [hM4ev y] at hv
              have hb := slice8_lb_80 _ _ _ _ hv hm0
              linarith
      have hL2 : (300 : ℤ) ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
        calc (300 : ℤ) = ∑ _y ∈ layer5 2, (30 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, (1 : ℤ) * sliceM8 (fun x => Fev x y) 3 := by
              apply Finset.sum_le_sum; intro y _
              have hv := slice8_valid_from_d8 Fev Pev hwPev hrepPev y
              rw [hM4ev y] at hv
              have hb := slice8_lb_15 _ _ _ _ hv
              linarith
      rw [← Finset.mul_sum] at hL1 hL2
      linarith only [hK4_E, hL1, hL2, hM3ev_0]
    · push_neg at hE
      have hN : ∀ k : Fin 5, F (fun _ => false) (fun j => decide (j ≠ k)) = false := by
        intro k; have hk := hE k
        cases h : F (fun _ => false) (fun j => decide (j ≠ k))
        · rfl
        · exact absurd h hk
      -- Branch N Farkas: v = [191, 0, -60, 0, 252, 0, 1, 1, 1, 0], vb = -1 < 0
      have hN1 : (-955 : ℤ) ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-955 : ℤ) = ∑ _y ∈ layer5 1, (-191 : ℤ) := by
              rw [Finset.sum_const, card_layer5_1]; norm_num
          _ ≤ ∑ y ∈ layer5 1, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer1 F h1l y hy
              have hb := slice8_lb_81 _ _ _ _ hv hm0
              linarith
      have hN2 : (0 : ℤ) ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 2, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_2]; norm_num
          _ ≤ ∑ y ∈ layer5 2, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_53 _ _ _ _ hv
              linarith
      have hN3 : (600 : ℤ) ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (600 : ℤ) = ∑ _y ∈ layer5 3, (60 : ℤ) := by
              rw [Finset.sum_const, card_layer5_3]; norm_num
          _ ≤ ∑ y ∈ layer5 3, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (2 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_82 _ _ _ _ hv
              linarith
      have hN4 : (0 : ℤ) ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (0 : ℤ) = ∑ _y ∈ layer5 4, (0 : ℤ) := by
              rw [Finset.sum_const, card_layer5_4]; norm_num
          _ ≤ ∑ y ∈ layer5 4, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (0 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hm0 := sliceM8_m0_layer4_N F hN y hy
              have hb := slice8_lb_83 _ _ _ _ hv hm0
              linarith
      have hN5 : (-252 : ℤ) ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
        calc (-252 : ℤ) = ∑ _y ∈ layer5 5, (-252 : ℤ) := by
              rw [Finset.sum_const, card_layer5_5]; norm_num
          _ ≤ ∑ y ∈ layer5 5, ((0 : ℤ) * sliceM8 (fun x => F x y) 2 + (-6 : ℤ) * sliceM8 (fun x => F x y) 3) := by
              apply Finset.sum_le_sum; intro y hy
              have hv := hslice_valid y
              have hm4 : sliceM8 (fun x => F x y) 4 = -18 := by rw [hM4_const]; omega
              rw [hm4] at hv
              have hb := slice8_lb_84 _ _ _ _ hv
              linarith
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hN1 hN2 hN3 hN4 hN5
      have hM2_0 : sliceM8 (fun x => F x (fun _ => false)) 2 = -28 := by omega
      have hM3_0 : sliceM8 (fun x => F x (fun _ => false)) 3 = 38 := by omega
      linarith only [hK3_M3, hK4_M3, hK5_M3, hK5_M2, hN1, hN2, hN3, hN4, hN5, hM2_0, hM3_0]
  · -- Case 26: S=[0, 8, 28, 39, 36, 34, 24, 7, 0], M4=-19 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -19 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)
  · -- Case 27: S=[0, 8, 28, 40, 40, 40, 28, 8, 0], M4=-20 (excluded by shared M_4 with F_{e_0})
    rcases hcase with ⟨hs2, hs3, hs4⟩
    exfalso
    have hm4_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 4 = -20 := by
      rw [hM4_const]; omega
    have hm0_eq : sliceM8 (fun x => F x (fun j => decide (j = (0 : Fin 5)))) 0 = 1 :=
      sliceM8_m0_layer1 F h1l (fun j => decide (j = (0 : Fin 5))) (by
        unfold layer5; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have : supportOf (fun j : Fin 5 => decide (j = (0 : Fin 5))) = {(0 : Fin 5)} := by ext j; simp [supportOf]
        rw [this]; simp)
    have hv := hslice_valid (fun j => decide (j = (0 : Fin 5)))
    exact slice8_no_m0_1_le_neg19 _ _ _ _ _ hv hm0_eq (by omega)

/-- **End-to-End `D = 8, w = (2^8, 1^5)` Three-Profile Reduction Theorem (`S_2(F_0) = 28`)**:
For any normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` represented by
a real multivariate polynomial of weighted degree `≤ 8` under `w = (2^8, 1^5)`, the heavy base
slice `F_0(x) = F(x, 0)` satisfies:
1. **`S_2(F_0) = 28`** (empty defect graph on all 8 heavy variables!), and
2. `(S_3(F_0), S_4(F_0))` is one of `(33, 13)` (`P1`), `(34, 16)` (`P2`), or `(35, 21)` (`P3`),
   with `P3` additionally forcing `∃ k : Fin 5, F(0, 1 ⊕ e_k) = true` (light-evenization). -/
theorem d8_2x8_1x5_three_profile_reduction_raw :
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
  intro F P hwdeg hrep h0 h1
  dsimp only
  let F85 : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool :=
    fun x y => F (fun i => Sum.elim x y (fin13Equiv85 i))
  obtain ⟨P85, hwP85, hrepP85⟩ := split_d8_poly F P hwdeg hrep
  have h0' : F85 (fun _ => false) (fun _ => false) = false := by
    dsimp only [F85]
    have : (fun i : Fin 13 => Sum.elim (fun _ : Fin 8 => false) (fun _ : Fin 5 => false) (fin13Equiv85 i)) =
        fun _ => false := by funext i; cases fin13Equiv85 i <;> rfl
    rw [this]; exact h0
  have h1h' : ∀ i : Fin 8, F85 (fun a => decide (a = i)) (fun _ => false) = true := by
    intro i; dsimp only [F85]
    have : (fun k : Fin 13 => Sum.elim (fun a : Fin 8 => decide (a = i)) (fun _ : Fin 5 => false) (fin13Equiv85 k)) =
        fun k : Fin 13 => decide (k = ⟨i.val, by omega⟩) := by
      funext k; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hk <;> simp [Fin.ext_iff]; omega
    rw [this]; exact h1 ⟨i.val, by omega⟩
  have h1l' : ∀ j : Fin 5, F85 (fun _ => false) (fun b => decide (b = j)) = true := by
    intro j; dsimp only [F85]
    have : (fun k : Fin 13 => Sum.elim (fun _ : Fin 8 => false) (fun b : Fin 5 => decide (b = j)) (fin13Equiv85 k)) =
        fun k : Fin 13 => decide (k = ⟨j.val + 8, by omega⟩) := by
      funext k; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hk <;> simp [Fin.ext_iff] <;> omega
    rw [this]; exact h1 ⟨j.val + 8, by omega⟩
  have hmain := d8_85_three_profile_reduction_split F85 P85 hwP85 hrepP85 h0' h1h' h1l'
  dsimp only at hmain
  have hs_eq : ∀ k : ℕ,
      sliceS8 (fun x => F85 x (fun _ => false)) k =
      ((Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = k ∧
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) = true)).card : ℤ) := by
    intro k; unfold sliceS8; congr 1; congr 1
    ext x; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, supportOf, F85]
    apply and_congr_right; intro _
    have hfe : F (fun i => Sum.elim x (fun _ => false) (fin13Equiv85 i)) =
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) := by
      apply congrArg F; funext r; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs <;> rfl
    rw [hfe]
  have hE_eq : ∀ k : Fin 5,
      F85 (fun _ => false) (fun j => decide (j ≠ k)) =
      F (fun r : Fin 13 => if r.val < 8 then false else decide (r.val - 8 ≠ k.val)) := by
    intro k; dsimp only [F85, fin13Equiv85, Equiv.coe_fn_mk]; congr 1; funext r
    split_ifs with hr
    · rfl
    · simp [Fin.ext_iff]
  rw [hs_eq 2, hs_eq 3, hs_eq 4] at hmain
  rcases hmain with ⟨h2, hdisj⟩
  refine ⟨by exact_mod_cast h2, ?_⟩
  rcases hdisj with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4, k, hk⟩
  · exact Or.inl ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  · exact Or.inr (Or.inl ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩)
  · exact Or.inr (Or.inr ⟨by exact_mod_cast h3, by exact_mod_cast h4, k, by rwa [← hE_eq k]⟩)

end DegreeSensitivity
