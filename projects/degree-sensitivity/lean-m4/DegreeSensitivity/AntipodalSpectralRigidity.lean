module

public import DegreeSensitivity.ForcedAntipodeTheorem
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Antipodal Spectral Rigidity & Self-Dualization for Degree-5 Boolean Functions on 14 Variables

Pure-integer Walsh–Fourier formalization (zero `sorry`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) establishing:

1. **Exact Integer Walsh–Fourier Expansion & Parseval** (`walsh_expansion_deg5_dim14`,
   `parseval_zCoeff_deg5_dim14`):
   For any `f : BooleanFun 14` with `polyDegree f ≤ 5`, the scaled Walsh–Fourier coefficients
   `zCoeff f T = 16 * hat(1 - 2f)(T)` are integers directly determined by `mobiusCoeff f`,
   vanish for `|T| > 5`, and satisfy `∑_{|T| ≤ 5} (zCoeff f T)^2 = 256`.

2. **Antipodal Spectral Rigidity Identity** (`antipodal_spectral_rigidity_identity_deg5_dim14`):
   For every normalized `(14, 5)` Boolean function `f`, letting
   `e = 91 - S_2(f)`, `t = S_13(f)`, `a = zCoeff f ∅`, and `R = spectralSlack f ≥ 0`,
   combining `forced_antipode_deg5_dim14_proof` with five exact Fourier moment identities yields:
     `12 * (e + t) + (a - 1) * (a - 2) + R = 30`.

3. **Unconditional Antipodal Defect Bound & `S_2 ≥ 89`** (`antipodal_defect_sum_le_two_deg5_dim14`,
   `layer2_ge_89_deg5_dim14`, `spectral_slack_le_six_of_defect_eq_two`):
   - `89 + S_13(f) ≤ S_2(f)` (equivalently `(91 - S_2(f)) + S_13(f) ≤ 2`),
   - `89 ≤ S_2(f)` and `S_13(f) ≤ 2`,
   - When `(91 - S_2(f)) + S_13(f) = 2`, `spectralSlack f ≤ 6`, so at most `3` non-constant
     Fourier coefficients depart from the standard ranges `{1,2}` (deg 1), `{-1,0}` (deg 2,3),
     `{0,1}` (deg 4,5).

4. **Existence-Preserving Odd-Degree Self-Dualization**
   (`self_dual_reduction_of_layer13_le_one_deg5_dim14_proof`, attributed to Towell `selfdualization.md`):
   If a normalized `(14, 5)` Boolean function satisfies `S_13(f) ≤ 1`, then there exists a
   **self-dual** normalized `(14, 5)` Boolean function `F` (`∀ x, F (!x) = !F x`).
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Pure-Integer Walsh Characters and Orthogonality -/

/-- The Walsh character `χ_T(x) = ∏_{i ∈ T} (-1)^{x_i} ∈ {-1, 1}` over `ℤ`. -/
def walshSign {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) : ℤ :=
  ∏ i ∈ T, if x i then (-1 : ℤ) else 1

/-- The signed `{±1}` representation `h(x) = 1 - 2 f(x)` over `ℤ`. -/
def hInt {n : ℕ} (f : BooleanFun n) (x : Fin n → Bool) : ℤ :=
  1 - 2 * boolToInt (f x)

lemma hInt_sq {n : ℕ} (f : BooleanFun n) (x : Fin n → Bool) :
    (hInt f x) ^ 2 = 1 := by
  cases h : f x <;> simp [hInt, boolToInt, h]

lemma walshSign_empty {n : ℕ} (x : Fin n → Bool) :
    walshSign (∅ : Finset (Fin n)) x = 1 := by
  simp [walshSign]

lemma walshSign_insert {n : ℕ} {a : Fin n} {T : Finset (Fin n)} (ha : a ∉ T) (x : Fin n → Bool) :
    walshSign (insert a T) x = (if x a then (-1 : ℤ) else 1) * walshSign T x := by
  simp [walshSign, Finset.prod_insert ha]

lemma walshSign_eq_prod_univ {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    walshSign T x = ∏ i : Fin n, if i ∈ T then (if x i then (-1 : ℤ) else 1) else 1 := by
  symm
  rw [walshSign, ← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext i; simp

lemma walshSign_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walshSign S x * walshSign T x = walshSign (symmDiff S T) x := by
  rw [walshSign_eq_prod_univ, walshSign_eq_prod_univ, walshSign_eq_prod_univ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> cases x i <;>
    simp [Finset.mem_symmDiff, hiS, hiT]

lemma walshSign_flip {n : ℕ} (S : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ S) (x : Fin n → Bool) :
    walshSign S (Function.update x i₀ (!x i₀)) = -walshSign S x := by
  rw [walshSign_eq_prod_univ, walshSign_eq_prod_univ]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest :
      ∏ i ∈ Finset.univ.erase i₀,
          (if i ∈ S then (if Function.update x i₀ (!x i₀) i then (-1 : ℤ) else 1) else 1) =
        ∏ i ∈ Finset.univ.erase i₀,
          (if i ∈ S then (if x i then (-1 : ℤ) else 1) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hne]
  rw [hrest]
  simp only [hi₀, ↓reduceIte, Function.update_self]
  cases x i₀ <;> simp

lemma sum_walshSign {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshSign S x = if S = ∅ then (2 : ℤ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, walshSign_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_cast
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i₀ (!x i₀)
    have hinv : ∀ x, flip (flip x) = x := by
      intro x; funext j
      by_cases hj : j = i₀
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hbij : ∑ x : Fin n → Bool, walshSign S (flip x) = ∑ x : Fin n → Bool, walshSign S x := by
      apply Finset.sum_nbij flip
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq
        have := congrArg flip hEq
        rwa [hinv, hinv] at this
      · intro y _; exact ⟨flip y, Finset.mem_coe.mpr (Finset.mem_univ _), hinv y⟩
      · intro _ _; rfl
    have hneg : ∑ x : Fin n → Bool, walshSign S (flip x) = -∑ x : Fin n → Bool, walshSign S x := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      exact walshSign_flip S i₀ hi₀ x
    linarith

lemma sum_walshSign_mul {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshSign S x * walshSign T x = if S = T then (2 : ℤ) ^ n else 0 := by
  simp_rw [walshSign_mul]
  rw [sum_walshSign]
  have hbot : (symmDiff S T = ∅) ↔ S = T := by
    simp
  simp [hbot]

/-! ### Part 2: Exact Integer Walsh–Fourier Coefficients from Möbius Coefficients -/

lemma prod_one_sub_walsh_eq_indicator {n : ℕ} (U : Finset (Fin n)) (x : Fin n → Bool) :
    ∏ i ∈ U, (1 - if x i then (-1 : ℤ) else 1) =
      (2 : ℤ) ^ U.card * (if U ⊆ supportOf x then 1 else 0) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, pow_succ]
    cases hx : x a
    · have hnot : ¬ insert a s ⊆ supportOf x := by
        intro hsub
        have : a ∈ supportOf x := hsub (Finset.mem_insert_self a s)
        simp [hx] at this
      simp [hnot]
    · have hiff : insert a s ⊆ supportOf x ↔ s ⊆ supportOf x := by
        constructor
        · intro hsub i hi; exact hsub (Finset.mem_insert_of_mem hi)
        · intro hsub i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · simp [hx]
          · exact hsub his
      by_cases hs : s ⊆ supportOf x
      · have hins : insert a s ⊆ supportOf x := hiff.mpr hs
        simp [hs, hins]; ring
      · have hins : ¬ insert a s ⊆ supportOf x := fun h => hs (hiff.mp h)
        simp [hs, hins]

lemma prod_one_sub_walsh_eq_sum {n : ℕ} (U : Finset (Fin n)) (x : Fin n → Bool) :
    ∏ i ∈ U, (1 - if x i then (-1 : ℤ) else 1) =
      ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * walshSign T x := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [walshSign_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_image] at hT2
      obtain ⟨R, _, rfl⟩ := hT2
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a R))
    rw [Finset.sum_union hdisj]
    have himg :
        ∑ T ∈ s.powerset.image (insert a), (-1 : ℤ) ^ T.card * walshSign T x =
          ∑ R ∈ s.powerset,
            (-(if x a then (-1 : ℤ) else 1)) * ((-1 : ℤ) ^ R.card * walshSign R x) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro R hR
        have haR : a ∉ R := fun h => ha (Finset.mem_powerset.mp hR h)
        rw [Finset.card_insert_of_notMem haR, pow_succ, walshSign_insert haR]
        ring
      · intro R₁ hR₁ R₂ hR₂ hEq
        have ha1 : a ∉ R₁ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hR₁) h)
        have ha2 : a ∉ R₂ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hR₂) h)
        have := congrArg (fun S => S.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    rw [himg, ← Finset.mul_sum]
    ring

/-- The collection of all subsets of `Fin 14` of cardinality at most `5`. -/
def subsetsLe5 : Finset (Finset (Fin 14)) :=
  (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)

/-- Exact scaled integer Walsh–Fourier coefficient `z_T = 16 · hat(1 - 2f)(T)` for degree `≤ 5`. -/
def zCoeff (f : BooleanFun 14) (T : Finset (Fin 14)) : ℤ :=
  (if T = ∅ then (16 : ℤ) else 0) -
    (-1 : ℤ) ^ T.card *
      ∑ U ∈ subsetsLe5.filter (fun U => T ⊆ U),
        (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U

/-- Sum of `zCoeff f T` over all subsets `T` of exact cardinality `j`. -/
def layerA (f : BooleanFun 14) (j : ℕ) : ℤ :=
  ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)), zCoeff f T

lemma sum_mobiusCoeff_int (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) (x : Fin 14 → Bool) :
    ∑ U ∈ subsetsLe5, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U =
      boolToInt (f x) := by
  have hrep := representsPoly_mobius f x
  change MvPolynomial.eval (fun i => boolToReal (x i))
    (multilinearPoly (fun S => (mobiusCoeff f S : ℝ))) = boolToReal (f x) at hrep
  rw [eval_multilinearPoly, boolToReal_eq_cast] at hrep
  have hR : ((∑ U ∈ subsetsLe5, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U : ℤ) : ℝ) =
      (boolToInt (f x) : ℝ) := by
    rw [← hrep]
    push_cast
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter (s := subsetsLe5) (p := fun U => U ⊆ supportOf x)]
    have hsplit :
        ∑ U ∈ (supportOf x).powerset, (mobiusCoeff f U : ℝ) =
          ∑ U ∈ (supportOf x).powerset.filter (fun U => U.card ≤ 5), (mobiusCoeff f U : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro U hU hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      have hgt : polyDegree f < U.card := lt_of_le_of_lt hdeg (hnot hU)
      simp [mobiusCoeff_eq_zero_of_polyDegree_lt hgt]
    rw [hsplit]
    apply Finset.sum_congr _ (fun U _ => by simp)
    ext U
    simp [subsetsLe5, Finset.mem_powerset, and_comm]
  exact Int.cast_injective hR

/-- **Exact Integer Walsh–Fourier Expansion**:
`16 * (1 - 2 f(x)) = ∑_{|T| ≤ 5} zCoeff f T * χ_T(x)`. -/
theorem walsh_expansion_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (x : Fin 14 → Bool) :
    16 * hInt f x = ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T x := by
  have h32 : 32 * boolToInt (f x) =
      ∑ T ∈ subsetsLe5,
        ((-1 : ℤ) ^ T.card *
          ∑ U ∈ subsetsLe5.filter (fun U => T ⊆ U),
            (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U) * walshSign T x := by
    calc 32 * boolToInt (f x)
        = ∑ U ∈ subsetsLe5,
            32 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U) := by
          rw [← Finset.mul_sum, sum_mobiusCoeff_int f hdeg x]
      _ = ∑ U ∈ subsetsLe5,
            (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U *
              ((2 : ℤ) ^ U.card * (if U ⊆ supportOf x then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro U hU
          have hle : U.card ≤ 5 := (Finset.mem_filter.mp hU).2
          have hpow : (2 : ℤ) ^ (5 - U.card) * (2 : ℤ) ^ U.card = 32 := by
            rw [← pow_add, Nat.sub_add_cancel hle]; norm_num
          calc 32 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U)
              = ((2 : ℤ) ^ (5 - U.card) * (2 : ℤ) ^ U.card) *
                  ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U) := by rw [hpow]
            _ = (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U *
                  ((2 : ℤ) ^ U.card * (if U ⊆ supportOf x then 1 else 0)) := by ring
      _ = ∑ U ∈ subsetsLe5,
            ∑ T ∈ U.powerset,
              (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U * ((-1 : ℤ) ^ T.card * walshSign T x) := by
          apply Finset.sum_congr rfl
          intro U _
          rw [← prod_one_sub_walsh_eq_indicator, prod_one_sub_walsh_eq_sum, Finset.mul_sum]
      _ = ∑ U ∈ subsetsLe5, ∑ T ∈ subsetsLe5,
            if T ⊆ U then
              (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := by
          apply Finset.sum_congr rfl
          intro U hU
          have hUle : U.card ≤ 5 := (Finset.mem_filter.mp hU).2
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext T
          simp only [Finset.mem_powerset, Finset.mem_filter, subsetsLe5, Finset.mem_univ, true_and]
          exact ⟨fun hTU => ⟨(Finset.card_le_card hTU).trans hUle, hTU⟩, fun h => h.2⟩
      _ = ∑ T ∈ subsetsLe5, ∑ U ∈ subsetsLe5,
            if T ⊆ U then
              (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := Finset.sum_comm
      _ = ∑ T ∈ subsetsLe5,
            ((-1 : ℤ) ^ T.card *
              ∑ U ∈ subsetsLe5.filter (fun U => T ⊆ U),
                (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U) * walshSign T x := by
          apply Finset.sum_congr rfl
          intro T _
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro U _; ring
  have h16 : (16 : ℤ) = ∑ T ∈ subsetsLe5, (if T = ∅ then (16 : ℤ) else 0) * walshSign T x := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin 14))]
    · simp [walshSign_empty]
    · intro T _ hT; simp [hT]
    · intro h; exfalso; apply h; simp [subsetsLe5]
  calc 16 * hInt f x = 16 - 32 * boolToInt (f x) := by unfold hInt; ring
    _ = (∑ T ∈ subsetsLe5, (if T = ∅ then (16 : ℤ) else 0) * walshSign T x) -
          ∑ T ∈ subsetsLe5,
            ((-1 : ℤ) ^ T.card *
              ∑ U ∈ subsetsLe5.filter (fun U => T ⊆ U),
                (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U) * walshSign T x := by rw [← h16, ← h32]
    _ = ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T x := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro T _
        unfold zCoeff; ring

/-- **Exact Integer Parseval Identity**: `∑_{|T| ≤ 5} (zCoeff f T)^2 = 256`. -/
theorem parseval_zCoeff_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) :
    ∑ T ∈ subsetsLe5, (zCoeff f T) ^ 2 = 256 := by
  have hlhs : ∑ x : Fin 14 → Bool, (16 * hInt f x) ^ 2 = 256 * (2 : ℤ) ^ 14 := by
    calc ∑ x : Fin 14 → Bool, (16 * hInt f x) ^ 2
        = ∑ _x : Fin 14 → Bool, (256 : ℤ) := by
          apply Finset.sum_congr rfl
          intro x _
          calc (16 * hInt f x) ^ 2 = 256 * (hInt f x) ^ 2 := by ring
            _ = 256 := by rw [hInt_sq, mul_one]
      _ = 256 * (2 : ℤ) ^ 14 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hrhs :
      ∑ x : Fin 14 → Bool, (16 * hInt f x) ^ 2 =
        (2 : ℤ) ^ 14 * ∑ T ∈ subsetsLe5, (zCoeff f T) ^ 2 := by
    calc ∑ x : Fin 14 → Bool, (16 * hInt f x) ^ 2
        = ∑ x : Fin 14 → Bool,
            ∑ S ∈ subsetsLe5, ∑ T ∈ subsetsLe5,
              zCoeff f S * zCoeff f T * (walshSign S x * walshSign T x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [walsh_expansion_deg5_dim14 f hdeg x, sq, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _; ring
      _ = ∑ S ∈ subsetsLe5, ∑ x : Fin 14 → Bool, ∑ T ∈ subsetsLe5,
            zCoeff f S * zCoeff f T * (walshSign S x * walshSign T x) := Finset.sum_comm
      _ = ∑ S ∈ subsetsLe5, ∑ T ∈ subsetsLe5,
            zCoeff f S * zCoeff f T * (∑ x : Fin 14 → Bool, walshSign S x * walshSign T x) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro T _
          rw [← Finset.mul_sum]
      _ = ∑ S ∈ subsetsLe5, zCoeff f S * zCoeff f S * (2 : ℤ) ^ 14 := by
          apply Finset.sum_congr rfl
          intro S hS
          simp_rw [sum_walshSign_mul]
          rw [Finset.sum_eq_single S]
          · simp
          · intro T _ hTS; simp [Ne.symm hTS]
          · intro h; exact absurd hS h
      _ = (2 : ℤ) ^ 14 * ∑ T ∈ subsetsLe5, (zCoeff f T) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _; ring
  have hpow : ((2 : ℤ) ^ 14) ≠ 0 := by norm_num
  have hmul : (2 : ℤ) ^ 14 * ∑ T ∈ subsetsLe5, (zCoeff f T) ^ 2 = (2 : ℤ) ^ 14 * 256 := by
    linarith
  exact mul_left_cancel₀ hpow hmul

/-! ### Part 3: Stratifying `subsetsLe5` by Cardinality & Five Exact Fourier Moment Identities -/

lemma sum_subsetsLe5_eq_layers (g : Finset (Fin 14) → ℤ) :
    ∑ T ∈ subsetsLe5, g T =
      ∑ j ∈ Finset.range 6, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)), g T := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [subsetsLe5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle; exact ⟨T.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    have h1 := (Finset.mem_powersetCard.mp hTi).2
    have h2 := (Finset.mem_powersetCard.mp hTj).2
    exact hij (h1.symm.trans h2)

lemma sum_range_six (F : ℕ → ℤ) :
    ∑ j ∈ Finset.range 6, F j = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  simp [Finset.sum_range_succ]

lemma layerA_zero (f : BooleanFun 14) : layerA f 0 = zCoeff f ∅ := by
  unfold layerA
  have h0 : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by
    ext T; simp
  rw [h0, Finset.sum_singleton]

lemma walshSign_zero (T : Finset (Fin 14)) :
    walshSign T (fun _ => false) = 1 := by
  simp [walshSign]

lemma walshSign_allOnes (T : Finset (Fin 14)) :
    walshSign T (fun _ => true) = (-1 : ℤ) ^ T.card := by
  simp [walshSign]

lemma walshSign_unit (T : Finset (Fin 14)) (i : Fin 14) :
    walshSign T (fun j => decide (j = i)) = if i ∈ T then (-1 : ℤ) else 1 := by
  rw [walshSign_eq_prod_univ]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma walshSign_antipode_unit (T : Finset (Fin 14)) (i : Fin 14) :
    walshSign T (fun j => decide (j ≠ i)) =
      (-1 : ℤ) ^ T.card * (if i ∈ T then (-1 : ℤ) else 1) := by
  rw [walshSign_eq_prod_univ]
  have hmul :
      ∏ j : Fin 14, (if j ∈ T then (if decide (j ≠ i) then (-1 : ℤ) else 1) else 1) =
        (∏ j : Fin 14, if j ∈ T then (-1 : ℤ) else 1) *
          (∏ j : Fin 14, if j ∈ T then (if decide (j = i) then (-1 : ℤ) else 1) else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hji : j = i
    · subst hji; by_cases hiT : j ∈ T <;> simp [hiT]
    · by_cases hjT : j ∈ T <;> simp [hjT, hji]
  rw [hmul]
  have h1 : (∏ j : Fin 14, if j ∈ T then (-1 : ℤ) else 1) = (-1 : ℤ) ^ T.card := by
    rw [← Finset.prod_filter]
    have hf : Finset.univ.filter (fun j : Fin 14 => j ∈ T) = T := by ext j; simp
    rw [hf, Finset.prod_const]
  have h2 : (∏ j : Fin 14, if j ∈ T then (if decide (j = i) then (-1 : ℤ) else 1) else 1) =
      if i ∈ T then (-1 : ℤ) else 1 := by
    rw [← walshSign_eq_prod_univ, walshSign_unit]
  rw [h1, h2]

lemma walshSign_pair (T : Finset (Fin 14)) {i k : Fin 14} (hik : i ≠ k) :
    walshSign T (fun j => decide (j = i ∨ j = k)) =
      (if i ∈ T then (-1 : ℤ) else 1) * (if k ∈ T then (-1 : ℤ) else 1) := by
  rw [walshSign_eq_prod_univ]
  have hmul :
      ∏ j : Fin 14, (if j ∈ T then (if decide (j = i ∨ j = k) then (-1 : ℤ) else 1) else 1) =
        (∏ j : Fin 14, if j ∈ T then (if decide (j = i) then (-1 : ℤ) else 1) else 1) *
          (∏ j : Fin 14, if j ∈ T then (if decide (j = k) then (-1 : ℤ) else 1) else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hji : j = i
    · subst hji; by_cases hiT : j ∈ T <;> simp [hiT, hik]
    · by_cases hjk : j = k
      · subst hjk; by_cases hkT : j ∈ T <;> simp [hkT, Ne.symm hik]
      · by_cases hjT : j ∈ T <;> simp [hjT, hji, hjk]
  rw [hmul, ← walshSign_eq_prod_univ, ← walshSign_eq_prod_univ, walshSign_unit, walshSign_unit]

lemma sum_unit_sign (T : Finset (Fin 14)) :
    ∑ i : Fin 14, (if i ∈ T then (-1 : ℤ) else 1) = 14 - 2 * (T.card : ℤ) := by
  have hsplit :
      ∑ i : Fin 14, (if i ∈ T then (-1 : ℤ) else 1) =
        ∑ i : Fin 14, ((1 : ℤ) - if i ∈ T then 2 else 0) := by
    apply Finset.sum_congr rfl
    intro i _; by_cases hi : i ∈ T <;> simp [hi]
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun i : Fin 14 => i ∈ T) = T := by ext i; simp
  rw [hf, Finset.sum_const]
  simp [mul_comm]

lemma sum_ordered_pairs_walsh (T : Finset (Fin 14)) :
    ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i, walshSign T (fun j => decide (j = i ∨ j = k)) =
      182 - 56 * (T.card : ℤ) + 4 * (T.card : ℤ) ^ 2 := by
  let s : Fin 14 → ℤ := fun i => if i ∈ T then (-1 : ℤ) else 1
  have hinner : ∀ i : Fin 14,
      ∑ k ∈ Finset.univ.erase i, walshSign T (fun j => decide (j = i ∨ j = k)) =
        s i * (∑ k : Fin 14, s k) - 1 := by
    intro i
    have hcongr :
        ∑ k ∈ Finset.univ.erase i, walshSign T (fun j => decide (j = i ∨ j = k)) =
          ∑ k ∈ Finset.univ.erase i, s i * s k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact walshSign_pair T (Ne.symm (Finset.mem_erase.mp hk).1)
    rw [hcongr, ← Finset.mul_sum]
    have herase : ∑ k ∈ Finset.univ.erase i, s k = (∑ k : Fin 14, s k) - s i := by
      have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)
      linarith
    have hsq : s i * s i = 1 := by
      dsimp only [s]; by_cases hi : i ∈ T <;> simp [hi]
    rw [herase, mul_sub, hsq]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hs : ∑ i : Fin 14, s i = 14 - 2 * (T.card : ℤ) := sum_unit_sign T
  rw [hs]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- Helper: cardinality of the layer-`k` true inputs of `f`. -/
def layerTrueCard (f : BooleanFun 14) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin 14 → Bool =>
    (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = k ∧ f x = true)).card

private lemma layerTrueCard_two_eq_pairs (f : BooleanFun 14) :
    2 * (layerTrueCard f 2 : ℤ) =
      ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i, boolToInt (f (fun j => decide (j = i ∨ j = k))) := by
  have hcard :
      layerTrueCard f 2 =
        ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))).filter
          (fun P => f (indicator P) = true)).card := by
    unfold layerTrueCard
    apply Finset.card_bij (fun x _ => supportOf x)
    · intro x hx
      obtain ⟨hcard2, hfx⟩ := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hcard2⟩, by rwa [indicator_supportOf]⟩
    · intro x₁ _ x₂ _ hEq
      rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
    · intro P hP
      obtain ⟨hP2, hfP⟩ := Finset.mem_filter.mp hP
      refine ⟨indicator P, ?_, supportOf_indicator P⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hfP⟩
      change (supportOf (indicator P)).card = 2
      rw [supportOf_indicator]
      exact (Finset.mem_powersetCard.mp hP2).2
  have hsumP :
      (layerTrueCard f 2 : ℤ) =
        ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), boolToInt (f (indicator P)) := by
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro P _
    cases f (indicator P) <;> simp [boolToInt]
  rw [hsumP, Finset.mul_sum]
  let pairs : Finset (Fin 14 × Fin 14) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hRHS_pairs :
      ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i, boolToInt (f (fun j => decide (j = i ∨ j = k))) =
        ∑ p ∈ pairs, boolToInt (f (indicator ({p.1, p.2} : Finset (Fin 14)))) := by
    have hsig :
        ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i, boolToInt (f (fun j => decide (j = i ∨ j = k))) =
          ∑ s ∈ (Finset.univ : Finset (Fin 14)).sigma (fun i => Finset.univ.erase i),
            boolToInt (f (fun j => decide (j = s.1 ∨ j = s.2))) :=
      (Finset.sum_sigma Finset.univ (fun i : Fin 14 => Finset.univ.erase i)
        (fun s : Σ _ : Fin 14, Fin 14 => boolToInt (f (fun j => decide (j = s.1 ∨ j = s.2))))).symm
    rw [hsig]
    apply Finset.sum_nbij (fun s => (s.1, s.2))
    · intro s hs
      have hne : s.2 ≠ s.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hs).2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
    · intro s₁ _ s₂ _ hEq
      cases s₁; cases s₂
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩; rfl
    · intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩⟩
    · intro s _
      apply congrArg boolToInt
      apply congrArg f
      funext j
      simp [indicator]
  rw [hRHS_pairs]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Fin 14 × Fin 14 => ({p.1, p.2} : Finset (Fin 14)))
    (t := Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)))]
  · apply Finset.sum_congr rfl
    intro P hP
    obtain ⟨_, hPcard⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
    have hfib : pairs.filter (fun p => ({p.1, p.2} : Finset (Fin 14)) = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨huv, hset⟩
        have hu : u ∈ ({a, b} : Finset (Fin 14)) := hset ▸ Finset.mem_insert_self u {v}
        have hv : v ∈ ({a, b} : Finset (Fin 14)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact absurd rfl huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, rfl⟩
        · exact ⟨Ne.symm hab, Finset.pair_comm _ _⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1)]
    have hcomm : ({b, a} : Finset (Fin 14)) = {a, b} := Finset.pair_comm b a
    rw [hcomm]; ring
  · intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩

private lemma layerTrueCard_thirteen_eq_sum (f : BooleanFun 14) :
    (layerTrueCard f 13 : ℤ) =
      ∑ i : Fin 14, boolToInt (f (fun j => decide (j ≠ i))) := by
  have hcard :
      ((Finset.univ : Finset (Fin 14)).filter
        (fun i => f (fun j => decide (j ≠ i)) = true)).card = layerTrueCard f 13 := by
    unfold layerTrueCard
    apply Finset.card_bij (fun i _ => (fun j : Fin 14 => decide (j ≠ i)))
    · intro i hi
      have hfi : f (fun j => decide (j ≠ i)) = true := (Finset.mem_filter.mp hi).2
      have hsupp : supportOf (fun j : Fin 14 => decide (j ≠ i)) = Finset.univ.erase i := by
        ext j; simp [supportOf, Finset.mem_erase]
      have hcard13 : (Finset.univ.filter (fun j : Fin 14 => decide (j ≠ i) = true)).card = 13 := by
        change (supportOf (fun j : Fin 14 => decide (j ≠ i))).card = 13
        rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard13, hfi⟩
    · intro i₁ _ i₂ _ hEq
      have h1 := congrFun hEq i₁
      simp at h1
      exact h1
    · intro x hx
      obtain ⟨h13, hfx⟩ := (Finset.mem_filter.mp hx).2
      have hScard : ((Finset.univ : Finset (Fin 14)) \ supportOf x).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        change 14 - (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 1
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hScard
      have hxEq : (fun j : Fin 14 => decide (j ≠ i₀)) = x := by
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hmem : j ∈ (Finset.univ : Finset (Fin 14)) \ supportOf x :=
            hi₀.symm ▸ Finset.mem_singleton_self j
          have hnot : j ∉ supportOf x := (Finset.mem_sdiff.mp hmem).2
          cases hxj : x j
          · simp
          · exact absurd (mem_supportOf.mpr hxj) hnot
        · have hnot : j ∉ (Finset.univ : Finset (Fin 14)) \ supportOf x := by
            rw [hi₀, Finset.mem_singleton]; exact hj
          have hmem : j ∈ supportOf x := by
            by_contra hns
            exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hns⟩)
          simp [mem_supportOf.mp hmem, hj]
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hxEq]⟩, hxEq⟩
  rw [← hcard, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases f (fun j => decide (j ≠ i)) <;> simp [boolToInt]

lemma moment_identities_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    let e : ℤ := 91 - (layerTrueCard f 2 : ℤ)
    let t : ℤ := (layerTrueCard f 13 : ℤ)
    let a : ℤ := layerA f 0
    layerA f 1 = 16 - a + 2 * e + 2 * t ∧
    layerA f 2 = -2 * a - 4 * t ∧
    layerA f 3 = -104 + 2 * a - 4 * e ∧
    layerA f 4 = a + 4 * t ∧
    layerA f 5 = 104 - a + 2 * e - 2 * t := by
  have hantipode : f (fun _ => true) = true := forced_antipode_deg5_dim14_proof f hdeg h0 h1
  -- Moment 1: x = 0
  have hm1 : layerA f 0 + layerA f 1 + layerA f 2 + layerA f 3 + layerA f 4 + layerA f 5 = 16 := by
    have h := walsh_expansion_deg5_dim14 f hdeg (fun _ => false)
    simp only [hInt, h0, boolToInt_false, mul_zero, sub_zero, mul_one, walshSign_zero] at h
    rw [sum_subsetsLe5_eq_layers, sum_range_six] at h
    simpa [layerA] using h.symm
  -- Moment 2: sum over x = e_i
  have hm2 :
      14 * layerA f 0 + 12 * layerA f 1 + 10 * layerA f 2 +
        8 * layerA f 3 + 6 * layerA f 4 + 4 * layerA f 5 = -224 := by
    have hsum :
        ∑ i : Fin 14, 16 * hInt f (fun j => decide (j = i)) =
          ∑ i : Fin 14, ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => decide (j = i)) :=
      Finset.sum_congr rfl (fun i _ => walsh_expansion_deg5_dim14 f hdeg _)
    have hlhs : ∑ i : Fin 14, 16 * hInt f (fun j => decide (j = i)) = -224 := by
      have hterm : ∀ i : Fin 14, 16 * hInt f (fun j => decide (j = i)) = -16 := by
        intro i; simp [hInt, h1 i]
      simp [hterm]
    rw [hlhs, Finset.sum_comm] at hsum
    have hrhs :
        ∑ T ∈ subsetsLe5, ∑ i : Fin 14, zCoeff f T * walshSign T (fun j => decide (j = i)) =
          ∑ j ∈ Finset.range 6, (14 - 2 * (j : ℤ)) * layerA f j := by
      rw [sum_subsetsLe5_eq_layers]
      apply Finset.sum_congr rfl
      intro j _
      unfold layerA
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have hcard : T.card = j := (Finset.mem_powersetCard.mp hT).2
      rw [← Finset.mul_sum]
      simp_rw [walshSign_unit]
      rw [sum_unit_sign, hcard]; ring
    rw [hrhs, sum_range_six] at hsum
    norm_num at hsum
    linarith
  -- Moment 3: sum over ordered pairs i ≠ k
  have hm3 :
      182 * layerA f 0 + 130 * layerA f 1 + 86 * layerA f 2 +
        50 * layerA f 3 + 22 * layerA f 4 + 2 * layerA f 5 =
          64 * (91 - (layerTrueCard f 2 : ℤ)) - 2912 := by
    have hsum :
        ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
            16 * hInt f (fun j => decide (j = i ∨ j = k)) =
          ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
            ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k)) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      exact walsh_expansion_deg5_dim14 f hdeg _
    have hlhs :
        ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
            16 * hInt f (fun j => decide (j = i ∨ j = k)) =
          64 * (91 - (layerTrueCard f 2 : ℤ)) - 2912 := by
      have h182 : ∑ i : Fin 14, ∑ _k ∈ Finset.univ.erase i, (16 : ℤ) = 2912 := by
        have hinner : ∀ i : Fin 14, ∑ _k ∈ Finset.univ.erase i, (16 : ℤ) = 208 := by
          intro i
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
          norm_num
        simp [hinner]
      have hexp :
          ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
              16 * hInt f (fun j => decide (j = i ∨ j = k)) =
            (∑ i : Fin 14, ∑ _k ∈ Finset.univ.erase i, (16 : ℤ)) -
              32 * ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
                boolToInt (f (fun j => decide (j = i ∨ j = k))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _
        unfold hInt; ring
      rw [hexp, h182, ← layerTrueCard_two_eq_pairs f]
      ring
    have hrhs :
        ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
            ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k)) =
          ∑ j ∈ Finset.range 6, (182 - 56 * (j : ℤ) + 4 * (j : ℤ) ^ 2) * layerA f j := by
      have hswap :
          ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
              ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k)) =
            ∑ T ∈ subsetsLe5, zCoeff f T *
              (∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
                walshSign T (fun j => decide (j = i ∨ j = k))) := by
        calc ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
                ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k))
            = ∑ i : Fin 14, ∑ T ∈ subsetsLe5, ∑ k ∈ Finset.univ.erase i,
                zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k)) := by
              apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          _ = ∑ T ∈ subsetsLe5, ∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
                zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k)) := Finset.sum_comm
          _ = ∑ T ∈ subsetsLe5, zCoeff f T *
                (∑ i : Fin 14, ∑ k ∈ Finset.univ.erase i,
                  walshSign T (fun j => decide (j = i ∨ j = k))) := by
              apply Finset.sum_congr rfl; intro T _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
      rw [hswap, sum_subsetsLe5_eq_layers]
      apply Finset.sum_congr rfl; intro j _
      unfold layerA
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T hT
      have hcard : T.card = j := (Finset.mem_powersetCard.mp hT).2
      rw [sum_ordered_pairs_walsh, hcard]; ring
    rw [hlhs, hrhs, sum_range_six] at hsum
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hsum
    linarith
  -- Moment 4: x = 1^14 (uses Forced Antipode!)
  have hm4 : layerA f 0 - layerA f 1 + layerA f 2 - layerA f 3 + layerA f 4 - layerA f 5 = -16 := by
    have h := walsh_expansion_deg5_dim14 f hdeg (fun _ => true)
    simp only [hInt, hantipode, boolToInt_true, mul_one, walshSign_allOnes] at h
    rw [sum_subsetsLe5_eq_layers] at h
    have hlayers :
        ∑ j ∈ Finset.range 6,
            ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)),
              zCoeff f T * (-1 : ℤ) ^ T.card =
          ∑ j ∈ Finset.range 6, (-1 : ℤ) ^ j * layerA f j := by
      apply Finset.sum_congr rfl; intro j _
      unfold layerA; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]; ring
    rw [hlayers, sum_range_six] at h
    linarith
  -- Moment 5: sum over x = 1^14 ⊕ e_i
  have hm5 :
      14 * layerA f 0 - 12 * layerA f 1 + 10 * layerA f 2 -
        8 * layerA f 3 + 6 * layerA f 4 - 4 * layerA f 5 =
          224 - 32 * (layerTrueCard f 13 : ℤ) := by
    have hsum :
        ∑ i : Fin 14, 16 * hInt f (fun j => decide (j ≠ i)) =
          ∑ i : Fin 14, ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => decide (j ≠ i)) :=
      Finset.sum_congr rfl (fun i _ => walsh_expansion_deg5_dim14 f hdeg _)
    have hlhs :
        ∑ i : Fin 14, 16 * hInt f (fun j => decide (j ≠ i)) =
          224 - 32 * (layerTrueCard f 13 : ℤ) := by
      have hexp :
          ∑ i : Fin 14, 16 * hInt f (fun j => decide (j ≠ i)) =
            (∑ _i : Fin 14, (16 : ℤ)) -
              32 * ∑ i : Fin 14, boolToInt (f (fun j => decide (j ≠ i))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; unfold hInt; ring
      rw [hexp, ← layerTrueCard_thirteen_eq_sum f]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hrhs :
        ∑ i : Fin 14, ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => decide (j ≠ i)) =
          ∑ j ∈ Finset.range 6, (-1 : ℤ) ^ j * (14 - 2 * (j : ℤ)) * layerA f j := by
      rw [Finset.sum_comm, sum_subsetsLe5_eq_layers]
      apply Finset.sum_congr rfl; intro j _
      unfold layerA; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T hT
      have hcard : T.card = j := (Finset.mem_powersetCard.mp hT).2
      rw [← Finset.mul_sum]
      simp_rw [walshSign_antipode_unit, ← Finset.mul_sum]
      rw [sum_unit_sign, hcard]; ring
    rw [hlhs, hrhs, sum_range_six] at hsum
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hsum
    linarith
  dsimp only
  omega

/-! ### Part 4: Spectral Slack, Antipodal Rigidity Identity, and Unconditional Bounds -/

/-- Exact non-negative integer spectral slack measuring departures of `zCoeff f T` from
standard ranges: `{1,2}` (deg 1), `{-1,0}` (deg 2,3), `{0,1}` (deg 4,5). -/
def spectralSlack (f : BooleanFun 14) : ℤ :=
  (∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)), (zCoeff f T - 1) * (zCoeff f T - 2)) +
  (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T + 1)) +
  (∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T + 1)) +
  (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T - 1)) +
  (∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T - 1))

private lemma int_mul_sub_one_nonneg (z : ℤ) : 0 ≤ z * (z - 1) := by
  by_cases h : z ≤ 0 <;> nlinarith

private lemma int_mul_add_one_nonneg (z : ℤ) : 0 ≤ z * (z + 1) := by
  by_cases h : z ≤ -1 <;> nlinarith

private lemma int_sub_one_sub_two_nonneg (z : ℤ) : 0 ≤ (z - 1) * (z - 2) := by
  by_cases h : z ≤ 1 <;> nlinarith

lemma spectralSlack_nonneg (f : BooleanFun 14) : 0 ≤ spectralSlack f := by
  unfold spectralSlack
  have h1 : 0 ≤ ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
      (zCoeff f T - 1) * (zCoeff f T - 2) :=
    Finset.sum_nonneg (fun T _ => int_sub_one_sub_two_nonneg _)
  have h2 : 0 ≤ ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T + 1) :=
    Finset.sum_nonneg (fun T _ => int_mul_add_one_nonneg _)
  have h3 : 0 ≤ ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T + 1) :=
    Finset.sum_nonneg (fun T _ => int_mul_add_one_nonneg _)
  have h4 : 0 ≤ ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T - 1) :=
    Finset.sum_nonneg (fun T _ => int_mul_sub_one_nonneg _)
  have h5 : 0 ≤ ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T - 1) :=
    Finset.sum_nonneg (fun T _ => int_mul_sub_one_nonneg _)
  linarith

/-- **Antipodal Spectral Rigidity Identity**:
For every normalized degree-`≤ 5` Boolean function `f : {0,1}^14 → {0,1}`,
`12 * ((91 - S_2(f)) + S_13(f)) + (A_0 - 1) * (A_0 - 2) + spectralSlack f = 30`. -/
theorem antipodal_spectral_rigidity_identity_deg5_dim14 (f : BooleanFun 14)
    (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    12 * ((91 - (layerTrueCard f 2 : ℤ)) + (layerTrueCard f 13 : ℤ)) +
      (layerA f 0 - 1) * (layerA f 0 - 2) + spectralSlack f = 30 := by
  have hP := parseval_zCoeff_deg5_dim14 f hdeg
  rw [sum_subsetsLe5_eq_layers, sum_range_six] at hP
  have hE0 :
      ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2 =
        (layerA f 0) ^ 2 := by
    rw [layerA_zero]
    have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by
      ext T; simp
    rw [h0set, Finset.sum_singleton]
  have hS1 :
      ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
          (zCoeff f T - 1) * (zCoeff f T - 2) =
        (∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) -
          3 * layerA f 1 + 28 := by
    have hcard1 : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))).card = 14 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; norm_num
    have hexp :
        ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
            (zCoeff f T - 1) * (zCoeff f T - 2) =
          ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
            ((zCoeff f T) ^ 2 - 3 * zCoeff f T + 2) := by
      apply Finset.sum_congr rfl; intro T _; ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard1]
    unfold layerA; norm_num
  have hS2 :
      ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T + 1) =
        (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) +
          layerA f 2 := by
    have hexp :
        ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T + 1) =
          ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
            ((zCoeff f T) ^ 2 + zCoeff f T) := by
      apply Finset.sum_congr rfl; intro T _; ring
    rw [hexp, Finset.sum_add_distrib]; rfl
  have hS3 :
      ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T + 1) =
        (∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) +
          layerA f 3 := by
    have hexp :
        ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T + 1) =
          ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
            ((zCoeff f T) ^ 2 + zCoeff f T) := by
      apply Finset.sum_congr rfl; intro T _; ring
    rw [hexp, Finset.sum_add_distrib]; rfl
  have hS4 :
      ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T - 1) =
        (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) -
          layerA f 4 := by
    have hexp :
        ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T - 1) =
          ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
            ((zCoeff f T) ^ 2 - zCoeff f T) := by
      apply Finset.sum_congr rfl; intro T _; ring
    rw [hexp, Finset.sum_sub_distrib]; rfl
  have hS5 :
      ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T - 1) =
        (∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) -
          layerA f 5 := by
    have hexp :
        ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T - 1) =
          ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
            ((zCoeff f T) ^ 2 - zCoeff f T) := by
      apply Finset.sum_congr rfl; intro T _; ring
    rw [hexp, Finset.sum_sub_distrib]; rfl
  have hSlackEq :
      (layerA f 0 - 1) * (layerA f 0 - 2) + spectralSlack f =
        286 - 3 * layerA f 0 - 3 * layerA f 1 + layerA f 2 + layerA f 3 - layerA f 4 - layerA f 5 := by
    unfold spectralSlack
    rw [hS1, hS2, hS3, hS4, hS5]
    rw [hE0] at hP
    linarith
  obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
  linarith

/-- **Antipodal Defect Sum Bound (`89 + S_13(f) ≤ S_2(f)`)**:
Equivalently `(91 - S_2(f)) + S_13(f) ≤ 2`, implying `S_2(f) ≥ 89` and `S_13(f) ≤ 2`. -/
theorem antipodal_defect_sum_le_two_deg5_dim14_proof :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      89 + (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card ≤
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card := by
  intro f hdeg h0 h1
  have hid := antipodal_spectral_rigidity_identity_deg5_dim14 f hdeg h0 h1
  have ha := int_sub_one_sub_two_nonneg (layerA f 0)
  have hR := spectralSlack_nonneg f
  change 89 + layerTrueCard f 13 ≤ layerTrueCard f 2
  omega

/-- **Unconditional Layer-2 Bound (`S_2(f) ≥ 89`)**:
Strictly sharpens `layer2_ge_85_deg5_dim14` via pure integer Fourier–Parseval rigidity,
forcing the defect graph `G_f` to have at most `2` edges (`E_14`, `K_2`, `2K_2`, or `P_3`). -/
theorem layer2_ge_89_deg5_dim14_proof :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      89 ≤ (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card := by
  intro f hdeg h0 h1
  have h := antipodal_defect_sum_le_two_deg5_dim14_proof f hdeg h0 h1
  omega

/-- **Boundary Spectral Rigidity**: When `(91 - S_2(f)) + S_13(f) = 2`, the total spectral
slack satisfies `spectralSlack f ≤ 6`. -/
theorem spectral_slack_le_six_of_defect_eq_two (f : BooleanFun 14)
    (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (heq : (91 - (layerTrueCard f 2 : ℤ)) + (layerTrueCard f 13 : ℤ) = 2) :
    spectralSlack f ≤ 6 := by
  have hid := antipodal_spectral_rigidity_identity_deg5_dim14 f hdeg h0 h1
  have ha := int_sub_one_sub_two_nonneg (layerA f 0)
  linarith

/-! ### Part 5: Existence-Preserving Odd-Degree Self-Dualization (Towell `selfdualization.md`) -/

private lemma walshSign_comp (T : Finset (Fin 14)) (x : Fin 14 → Bool) :
    walshSign T (fun j => !x j) = (-1 : ℤ) ^ T.card * walshSign T x := by
  rw [walshSign, walshSign, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases x j <;> simp

private lemma walshPoly_eval (T : Finset (Fin 14)) (x : Fin 14 → Bool) :
    MvPolynomial.eval (fun i => boolToReal (x i))
      (∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin 14) ℝ)) =
      (walshSign T x : ℝ) := by
  rw [map_prod]
  simp only [map_sub, map_one, map_mul, map_ofNat, MvPolynomial.eval_X, walshSign, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> norm_num [boolToReal]

private lemma totalDegree_walshPoly_le (T : Finset (Fin 14)) :
    (∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin 14) ℝ)).totalDegree ≤ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (1 - 2 * MvPolynomial.X a : MvPolynomial (Fin 14) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      have hX : (-(2 * MvPolynomial.X a) : MvPolynomial (Fin 14) ℝ).totalDegree ≤ 1 := by
        have hneg : (-(2 * MvPolynomial.X a) : MvPolynomial (Fin 14) ℝ) =
            MvPolynomial.C (-2 : ℝ) * MvPolynomial.X a := by
          simp [map_neg, map_ofNat]
        rw [hneg]
        calc (MvPolynomial.C (-2 : ℝ) * MvPolynomial.X a).totalDegree
            ≤ (MvPolynomial.C (-2 : ℝ)).totalDegree + (MvPolynomial.X a).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + 1 := by
              rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
          _ = 1 := by norm_num
      have hadd := MvPolynomial.totalDegree_add (1 : MvPolynomial (Fin 14) ℝ) (-(2 * MvPolynomial.X a))
      have h10 : (1 : MvPolynomial (Fin 14) ℝ).totalDegree = 0 := MvPolynomial.totalDegree_one
      omega
    have hmul := MvPolynomial.totalDegree_mul (1 - 2 * MvPolynomial.X a : MvPolynomial (Fin 14) ℝ)
      (∏ i ∈ s, (1 - 2 * MvPolynomial.X i))
    omega

/-- **Existence-Preserving Odd-Degree Self-Dualization** (`n = 14, d = 5`, attributed to Towell
`selfdualization.md`): if a normalized degree-`≤ 5` Boolean function `f : {0,1}^14 → {0,1}`
satisfies `S_13(f) ≤ 1`, then there exists a **self-dual** (`F (!x) = !F x`) normalized
degree-`≤ 5` Boolean function `F`. -/
theorem self_dual_reduction_of_layer13_le_one_deg5_dim14_proof :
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
  intro f hdeg h0 h1 hS13
  have hantipode : f (fun _ => true) = true := forced_antipode_deg5_dim14_proof f hdeg h0 h1
  -- Pick the unique coordinate `i₀` where `f(1 ⊕ e_{i₀}) = true`, or `0` if none exists.
  have hgood : ∃ i₀ : Fin 14, ∀ j : Fin 14, j ≠ i₀ → f (fun k => decide (k ≠ j)) = false := by
    let bad : Finset (Fin 14) := Finset.univ.filter (fun j => f (fun k => decide (k ≠ j)) = true)
    have hbad_card : bad.card ≤ 1 := by
      have hEq : (layerTrueCard f 13 : ℤ) = (bad.card : ℤ) := by
        rw [layerTrueCard_thirteen_eq_sum f]
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _; cases f (fun j => decide (j ≠ i)) <;> simp [boolToInt]
      change layerTrueCard f 13 ≤ 1 at hS13
      omega
    by_cases hne : bad.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      refine ⟨i₀, fun j hji => ?_⟩
      by_contra htf
      have htrue : f (fun k => decide (k ≠ j)) = true := Bool.eq_true_of_not_eq_false htf
      have hjmem : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩
      have hpair : ({i₀, j} : Finset (Fin 14)) ⊆ bad := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have h2 : 2 ≤ bad.card := by
        have := Finset.card_le_card hpair
        rw [Finset.card_pair (Ne.symm hji)] at this
        exact this
      omega
    · refine ⟨⟨0, by decide⟩, fun j _ => ?_⟩
      by_contra htf
      have htrue : f (fun k => decide (k ≠ j)) = true := Bool.eq_true_of_not_eq_false htf
      exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩⟩
  obtain ⟨i₀, hi₀⟩ := hgood
  let F : BooleanFun 14 := fun x => if x i₀ then f x else !(f (fun j => !x j))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · -- Degree ≤ 5 via explicit real polynomial `P_F = P_f + (1 - X i₀) * H_even`
    obtain ⟨Pf, hPf_rep, hPf_deg⟩ := polyDegree_le_iff.mp hdeg
    let evenSubsets : Finset (Finset (Fin 14)) :=
      subsetsLe5.filter (fun T => Even T.card)
    let Heven : MvPolynomial (Fin 14) ℝ :=
      ∑ T ∈ evenSubsets,
        MvPolynomial.C ((zCoeff f T : ℝ) / 16) *
          ∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin 14) ℝ)
    let PF : MvPolynomial (Fin 14) ℝ :=
      Pf + (1 - MvPolynomial.X i₀) * Heven
    have hHeven_eval : ∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => boolToReal (x i)) Heven =
          1 - boolToReal (f x) - boolToReal (f (fun j => !x j)) := by
      intro x
      have hx1 := walsh_expansion_deg5_dim14 f hdeg x
      have hx2 := walsh_expansion_deg5_dim14 f hdeg (fun j => !x j)
      have hsum_int :
          16 * (hInt f x + hInt f (fun j => !x j)) =
            2 * ∑ T ∈ evenSubsets, zCoeff f T * walshSign T x := by
        have hadd :
            16 * (hInt f x + hInt f (fun j => !x j)) =
              ∑ T ∈ subsetsLe5, zCoeff f T * (walshSign T x + walshSign T (fun j => !x j)) := by
          calc 16 * (hInt f x + hInt f (fun j => !x j))
              = 16 * hInt f x + 16 * hInt f (fun j => !x j) := by ring
            _ = (∑ T ∈ subsetsLe5, zCoeff f T * walshSign T x) +
                  (∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => !x j)) := by rw [hx1, hx2]
            _ = ∑ T ∈ subsetsLe5, zCoeff f T * (walshSign T x + walshSign T (fun j => !x j)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro T _; ring
        rw [hadd, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin 14) => Even T.card) subsetsLe5)]
        · apply Finset.sum_congr rfl
          intro T hT
          have hev : Even T.card := (Finset.mem_filter.mp hT).2
          rw [walshSign_comp, Even.neg_one_pow hev]; ring
        · intro T _ hnot
          have hodd : Odd T.card := Nat.not_even_iff_odd.mp (fun hev => hnot (Finset.mem_filter.mpr ⟨‹_›, hev⟩))
          rw [walshSign_comp, Odd.neg_one_pow hodd]; ring
      have hsum_real :
          ((16 * (hInt f x + hInt f (fun j => !x j)) : ℤ) : ℝ) =
            ((2 * ∑ T ∈ evenSubsets, zCoeff f T * walshSign T x : ℤ) : ℝ) := by
        exact_mod_cast hsum_int
      have heval :
          MvPolynomial.eval (fun i => boolToReal (x i)) Heven =
            (∑ T ∈ evenSubsets, ((zCoeff f T : ℝ) * (walshSign T x : ℝ))) / 16 := by
        dsimp only [Heven]
        rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro T _
        rw [map_mul, MvPolynomial.eval_C, walshPoly_eval]
        ring
      rw [heval]
      have hcast_h : (hInt f x : ℝ) = 1 - 2 * boolToReal (f x) := by
        unfold hInt; rw [boolToReal_eq_cast]; push_cast; ring
      have hcast_h2 : (hInt f (fun j => !x j) : ℝ) = 1 - 2 * boolToReal (f (fun j => !x j)) := by
        unfold hInt; rw [boolToReal_eq_cast]; push_cast; ring
      push_cast at hsum_real
      rw [hcast_h, hcast_h2] at hsum_real
      linarith
    have hPF_rep : RepresentsPoly PF F := by
      intro x
      change MvPolynomial.eval (fun i => boolToReal (x i)) PF = boolToReal (F x)
      dsimp only [PF]
      rw [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, hHeven_eval]
      have hPfx : MvPolynomial.eval (fun i => boolToReal (x i)) Pf = boolToReal (f x) := hPf_rep x
      rw [hPfx]
      dsimp only [F]
      cases x i₀ <;> cases f x <;> cases f (fun j => !x j) <;>
        simp [boolToReal]
    have hHeven_deg : Heven.totalDegree ≤ 4 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro T hT
      have hTle5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hTeven : Even T.card := (Finset.mem_filter.mp hT).2
      have hTle4 : T.card ≤ 4 := by
        obtain ⟨k, hk⟩ := hTeven
        omega
      calc (MvPolynomial.C ((zCoeff f T : ℝ) / 16) *
              ∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin 14) ℝ)).totalDegree
          ≤ (MvPolynomial.C ((zCoeff f T : ℝ) / 16)).totalDegree +
              (∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin 14) ℝ)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + T.card := by
            rw [MvPolynomial.totalDegree_C]; exact Nat.add_le_add_left (totalDegree_walshPoly_le T) 0
        _ ≤ 4 := by omega
    have hPF_deg : PF.totalDegree ≤ 5 := by
      dsimp only [PF]
      have h1x : (1 - MvPolynomial.X i₀ : MvPolynomial (Fin 14) ℝ).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        have hneg : (-MvPolynomial.X i₀ : MvPolynomial (Fin 14) ℝ).totalDegree ≤ 1 := by
          have heq : (-MvPolynomial.X i₀ : MvPolynomial (Fin 14) ℝ) =
              MvPolynomial.C (-1 : ℝ) * MvPolynomial.X i₀ := by simp
          rw [heq]
          calc (MvPolynomial.C (-1 : ℝ) * MvPolynomial.X i₀).totalDegree
              ≤ (MvPolynomial.C (-1 : ℝ)).totalDegree + (MvPolynomial.X i₀).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ ≤ 0 + 1 := by
              rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
            _ = 1 := by norm_num
        have := MvPolynomial.totalDegree_add (1 : MvPolynomial (Fin 14) ℝ) (-MvPolynomial.X i₀)
        rw [MvPolynomial.totalDegree_one] at this
        omega
      have hmul : ((1 - MvPolynomial.X i₀) * Heven).totalDegree ≤ 5 := by
        have := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X i₀) Heven
        omega
      have hadd := MvPolynomial.totalDegree_add Pf ((1 - MvPolynomial.X i₀) * Heven)
      omega
    exact polyDegree_le_iff.mpr ⟨PF, hPF_rep, hPF_deg⟩
  · -- F(0) = false
    dsimp only [F]
    simp [hantipode]
  · -- F(e_j) = true for all j
    intro j
    dsimp only [F]
    by_cases hji : j = i₀
    · subst hji; simp [h1 j]
    · have hne : decide (i₀ = j) = false := decide_eq_false (Ne.symm hji)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hfun : (fun k : Fin 14 => !decide (k = j)) = (fun k : Fin 14 => decide (k ≠ j)) := by
        funext k; by_cases hkj : k = j <;> simp [hkj]
      rw [hfun, hi₀ j hji]
      rfl
  · -- Self-duality: F(!x) = !F(x)
    intro x
    dsimp only [F]
    have hinv : (fun j : Fin 14 => !!x j) = x := by funext j; simp
    rw [hinv]
    rcases Bool.eq_false_or_eq_true (x i₀) with hxi | hxi <;> simp [hxi]

end DegreeSensitivity
