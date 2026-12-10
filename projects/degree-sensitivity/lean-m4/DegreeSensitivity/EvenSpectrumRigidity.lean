module

public import DegreeSensitivity.AntipodalSpectralRigidity

@[expose] public section

/-!
# Even-Spectrum Triangle Rigidity, Local Antipodal Incidence, and Automatic Self-Duality at `S_2 = 89`

Pure-integer Walsh–Fourier proofs (zero `sorry`, zero `native_decide`, zero LP/SDP certificates,
standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing the complete
`240 → 29 → 12` layer-profile collapse and automatic pointwise self-duality on the `S_2 = 89` branch:

1. **Even-Spectrum Triangle Inequality** (`even_spectrum_triangle_bound_deg5_dim14`):
   For `E(x) = 8 * (h(x) + h(!x)) ∈ {-16, 0, 16}`, the pointwise inequality `E(x)^2 ≥ ±16 E(x)`
   (strict at `x = e_i` whenever `f(1 ⊕ e_i) = true`) yields:
   - `16 * |A_0| ≤ 28 + 6 * A_0 - 12 * e - 4 * t`,
   - `t ≥ 1 → 16 * A_0 + 1 ≤ 28 + 6 * A_0 - 12 * e - 4 * t`.

2. **Local Antipodal Incidence Bound** (`local_antipodal_incidence_bound_deg5_dim14`):
   Whenever `f(1 ⊕ e_i) = true`, evaluating `E(e_i) = -16` forces `D_2(i) + D_4(i) = 8`, hence:
   `16 ≤ 2 * A_4 + spectralSlack f` (equivalently `A_0^2 - 5 * A_0 + 12 * e + 4 * t ≤ 12`).

3. **Walsh–Schwartz–Zippel Support Lower Bound** (`walsh_support_card_ge`):
   Every nonzero integer Walsh polynomial of degree `≤ d` on `n` bits has support size `≥ 2^(n - d)`.

4. **Automatic Pointwise Self-Duality at `S_2 = 89`** (`layer2_eq_89_forces_self_dual_deg5_dim14_proof`):
   Every normalized `(14, 5)` Boolean function with `S_2(f) = 89` has `A_0 = 0`, `S_13(f) = 0`,
   even spectral energy `≤ 4 < 16`, and is therefore **automatically pointwise self-dual**
   (`∀ x, f (!x) = !f x`).

5. **Two-Profile Collapse for `S_13 = 2`** (`layer13_eq_2_forces_layerA0_zero_or_one`):
   Every normalized `(14, 5)` Boolean function with `S_13(f) = 2` satisfies `S_2(f) = 91` and
   `A_0 ∈ {0, 1}` (leaving only `(91, 231, 287, 274)` and `(91, 232, 296, 310)`).
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Even-Spectrum Part `E(x) = 8 * (h(x) + h(!x))` and Exact Parseval -/

/-- The scaled complement-even part `E(x) = 8 * (h(x) + h(!x)) ∈ {-16, 0, 16}`. -/
def evenPartInt (f : BooleanFun 14) (x : Fin 14 → Bool) : ℤ :=
  8 * (hInt f x + hInt f (fun j => !x j))

/-- The subsets of `Fin 14` of even cardinality at most `4` (`0, 2, 4`). -/
def evenSubsetsLe4 : Finset (Finset (Fin 14)) :=
  subsetsLe5.filter (fun T => Even T.card)

lemma evenPartInt_values (f : BooleanFun 14) (x : Fin 14 → Bool) :
    evenPartInt f x = -16 ∨ evenPartInt f x = 0 ∨ evenPartInt f x = 16 := by
  unfold evenPartInt hInt
  cases f x <;> cases f (fun j => !x j) <;> simp [boolToInt]

lemma evenPartInt_sq_ge_pos (f : BooleanFun 14) (x : Fin 14 → Bool) :
    16 * evenPartInt f x ≤ (evenPartInt f x) ^ 2 := by
  rcases evenPartInt_values f x with h | h | h <;> rw [h] <;> norm_num

lemma evenPartInt_sq_ge_neg (f : BooleanFun 14) (x : Fin 14 → Bool) :
    -16 * evenPartInt f x ≤ (evenPartInt f x) ^ 2 := by
  rcases evenPartInt_values f x with h | h | h <;> rw [h] <;> norm_num

lemma evenPartInt_eq_sum (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) (x : Fin 14 → Bool) :
    evenPartInt f x = ∑ T ∈ evenSubsetsLe4, zCoeff f T * walshSign T x := by
  have hx1 := walsh_expansion_deg5_dim14 f hdeg x
  have hx2 := walsh_expansion_deg5_dim14 f hdeg (fun j => !x j)
  have hwalsh_comp : ∀ T : Finset (Fin 14),
      walshSign T (fun j => !x j) = (-1 : ℤ) ^ T.card * walshSign T x := by
    intro T
    rw [walshSign, walshSign, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases x j <;> simp
  have h2 : 2 * evenPartInt f x = 2 * ∑ T ∈ evenSubsetsLe4, zCoeff f T * walshSign T x := by
    calc 2 * evenPartInt f x
        = 16 * hInt f x + 16 * hInt f (fun j => !x j) := by unfold evenPartInt; ring
      _ = (∑ T ∈ subsetsLe5, zCoeff f T * walshSign T x) +
            (∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (fun j => !x j)) := by rw [hx1, hx2]
      _ = ∑ T ∈ subsetsLe5, zCoeff f T * (walshSign T x + walshSign T (fun j => !x j)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro T _; ring
      _ = ∑ T ∈ evenSubsetsLe4, zCoeff f T * (walshSign T x + walshSign T (fun j => !x j)) := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro T hT hnot
            have hodd : Odd T.card :=
              Nat.not_even_iff_odd.mp (fun hev => hnot (Finset.mem_filter.mpr ⟨hT, hev⟩))
            rw [hwalsh_comp T, Odd.neg_one_pow hodd]; ring
      _ = 2 * ∑ T ∈ evenSubsetsLe4, zCoeff f T * walshSign T x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro T hT
            have hev : Even T.card := (Finset.mem_filter.mp hT).2
            rw [hwalsh_comp T, Even.neg_one_pow hev]; ring
  omega

lemma sum_evenSubsetsLe4_eq_layers (g : Finset (Fin 14) → ℤ) :
    ∑ T ∈ evenSubsetsLe4, g T =
      (∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), g T) +
      (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), g T) +
      (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), g T) := by
  have hunion :
      evenSubsetsLe4 =
        Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) ∪
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)) ∪
         Finset.powersetCard 4 (Finset.univ : Finset (Fin 14))) := by
    ext T
    simp only [evenSubsetsLe4, subsetsLe5, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨hle, ⟨k, hk⟩⟩; omega
    · rintro (h0 | h2 | h4)
      · exact ⟨by omega, ⟨0, by omega⟩⟩
      · exact ⟨by omega, ⟨1, by omega⟩⟩
      · exact ⟨by omega, ⟨2, by omega⟩⟩
  have hd24 : Disjoint (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)))
      (Finset.powersetCard 4 (Finset.univ : Finset (Fin 14))) := by
    rw [Finset.disjoint_left]
    intro T h2 h4
    have := (Finset.mem_powersetCard.mp h2).2
    have := (Finset.mem_powersetCard.mp h4).2
    omega
  have hd024 : Disjoint (Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)))
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)) ∪
       Finset.powersetCard 4 (Finset.univ : Finset (Fin 14))) := by
    rw [Finset.disjoint_left]
    intro T h0 h24
    have h0' := (Finset.mem_powersetCard.mp h0).2
    rcases Finset.mem_union.mp h24 with h2 | h4
    · have := (Finset.mem_powersetCard.mp h2).2; omega
    · have := (Finset.mem_powersetCard.mp h4).2; omega
  rw [hunion, Finset.sum_union hd024, Finset.sum_union hd24]
  ring

lemma parseval_evenPartInt (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) :
    ∑ x : Fin 14 → Bool, (evenPartInt f x) ^ 2 =
      (2 : ℤ) ^ 14 * ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 := by
  calc ∑ x : Fin 14 → Bool, (evenPartInt f x) ^ 2
      = ∑ x : Fin 14 → Bool,
          ∑ S ∈ evenSubsetsLe4, ∑ T ∈ evenSubsetsLe4,
            zCoeff f S * zCoeff f T * (walshSign S x * walshSign T x) := by
        apply Finset.sum_congr rfl; intro x _
        rw [evenPartInt_eq_sum f hdeg x, sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro S _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro T _; ring
    _ = ∑ S ∈ evenSubsetsLe4, ∑ x : Fin 14 → Bool, ∑ T ∈ evenSubsetsLe4,
          zCoeff f S * zCoeff f T * (walshSign S x * walshSign T x) := Finset.sum_comm
    _ = ∑ S ∈ evenSubsetsLe4, ∑ T ∈ evenSubsetsLe4,
          zCoeff f S * zCoeff f T * (∑ x : Fin 14 → Bool, walshSign S x * walshSign T x) := by
        apply Finset.sum_congr rfl; intro S _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _
        rw [← Finset.mul_sum]
    _ = ∑ S ∈ evenSubsetsLe4, zCoeff f S * zCoeff f S * (2 : ℤ) ^ 14 := by
        apply Finset.sum_congr rfl; intro S hS
        simp_rw [sum_walshSign_mul]
        rw [Finset.sum_eq_single S]
        · simp
        · intro T _ hTS; simp [Ne.symm hTS]
        · intro h; exact absurd hS h
    _ = (2 : ℤ) ^ 14 * ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro T _; ring

lemma sum_evenPartInt (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) :
    ∑ x : Fin 14 → Bool, evenPartInt f x = (2 : ℤ) ^ 14 * layerA f 0 := by
  calc ∑ x : Fin 14 → Bool, evenPartInt f x
      = ∑ x : Fin 14 → Bool, ∑ T ∈ evenSubsetsLe4, zCoeff f T * walshSign T x := by
        apply Finset.sum_congr rfl; intro x _; exact evenPartInt_eq_sum f hdeg x
    _ = ∑ T ∈ evenSubsetsLe4, zCoeff f T * ∑ x : Fin 14 → Bool, walshSign T x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _; rw [← Finset.mul_sum]
    _ = zCoeff f ∅ * (2 : ℤ) ^ 14 := by
        simp_rw [sum_walshSign]
        rw [Finset.sum_eq_single (∅ : Finset (Fin 14))]
        · simp
        · intro T _ hT; simp [hT]
        · intro h; exfalso; apply h
          simp [evenSubsetsLe4, subsetsLe5]
    _ = (2 : ℤ) ^ 14 * layerA f 0 := by rw [layerA_zero]; ring

/-- Exact upper bound on the even-level spectral energy from Antipodal Spectral Rigidity:
`∑_{|T| ∈ {0,2,4}} z_T^2 ≤ 28 + 6 * A_0 - 12 * e - 4 * t`. -/
lemma even_energy_le_rigidity_rhs (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 ≤
      28 + 6 * layerA f 0 - 12 * (91 - (layerTrueCard f 2 : ℤ)) - 4 * (layerTrueCard f 13 : ℤ) := by
  rw [sum_evenSubsetsLe4_eq_layers]
  have hE0 :
      ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2 =
        (layerA f 0) ^ 2 := by
    rw [layerA_zero]
    have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
    rw [h0set, Finset.sum_singleton]
  have hR2 :
      (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) +
          layerA f 2 =
        ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T + 1) := by
    unfold layerA
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro T _; ring
  have hR4 :
      (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) -
          layerA f 4 =
        ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T - 1) := by
    unfold layerA
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro T _; ring
  have hR_nonneg_odd :
      (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T + 1)) +
      (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T - 1)) ≤ spectralSlack f := by
    unfold spectralSlack
    have h1n : 0 ≤ ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
        (zCoeff f T - 1) * (zCoeff f T - 2) :=
      Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ 1 <;> nlinarith)
    have h3n : 0 ≤ ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T + 1) :=
      Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ -1 <;> nlinarith)
    have h5n : 0 ≤ ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T - 1) :=
      Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ 0 <;> nlinarith)
    linarith
  obtain ⟨_, hA2, _, hA4, _⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
  have hid := antipodal_spectral_rigidity_identity_deg5_dim14 f hdeg h0 h1
  rw [hE0]
  nlinarith

/-- **Even-Spectrum Triangle Inequality** (pure integer proof):
- `16 * layerA f 0 ≤ 28 + 6 * layerA f 0 - 12 * e - 4 * t` (so `5*a + 6*e + 2*t ≤ 14`),
- `-16 * layerA f 0 ≤ 28 + 6 * layerA f 0 - 12 * e - 4 * t` (so `-11*a + 6*e + 2*t ≤ 14`),
- When `S_13(f) ≥ 1`, strictly `16 * layerA f 0 + 1 ≤ 28 + 6 * layerA f 0 - 12 * e - 4 * t`. -/
theorem even_spectrum_triangle_bound_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    let e : ℤ := 91 - (layerTrueCard f 2 : ℤ)
    let t : ℤ := (layerTrueCard f 13 : ℤ)
    let a : ℤ := layerA f 0
    16 * a ≤ 28 + 6 * a - 12 * e - 4 * t ∧
    -16 * a ≤ 28 + 6 * a - 12 * e - 4 * t ∧
    (1 ≤ layerTrueCard f 13 → 16 * a + 1 ≤ 28 + 6 * a - 12 * e - 4 * t) := by
  have hEub := even_energy_le_rigidity_rhs f hdeg h0 h1
  have hP := parseval_evenPartInt f hdeg
  have hS := sum_evenPartInt f hdeg
  have hpos_sum : 16 * (∑ x : Fin 14 → Bool, evenPartInt f x) ≤
      ∑ x : Fin 14 → Bool, (evenPartInt f x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => evenPartInt_sq_ge_pos f x)
  have hneg_sum : -16 * (∑ x : Fin 14 → Bool, evenPartInt f x) ≤
      ∑ x : Fin 14 → Bool, (evenPartInt f x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => evenPartInt_sq_ge_neg f x)
  rw [hP, hS] at hpos_sum hneg_sum
  have hpos : 16 * layerA f 0 ≤ ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 := by omega
  have hneg : -16 * layerA f 0 ≤ ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 := by omega
  refine ⟨by linarith, by linarith, ?_⟩
  intro ht1
  -- Since S_13(f) ≥ 1, there exists `i₀` with `f (fun j => decide (j ≠ i₀)) = true`.
  have hex : ∃ i₀ : Fin 14, f (fun j => decide (j ≠ i₀)) = true := by
    by_contra hall
    push Not at hall
    have hzero : layerTrueCard f 13 = 0 := by
      unfold layerTrueCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      rintro ⟨h13, hfx⟩
      have hScard : ((Finset.univ : Finset (Fin 14)) \ supportOf x).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        change 14 - (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 1
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hScard
      have hxEq : x = (fun j : Fin 14 => decide (j ≠ i₀)) := by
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
      rw [hxEq] at hfx
      exact hall i₀ hfx
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  let x₀ : Fin 14 → Bool := fun j => decide (j = i₀)
  have hcomp : (fun j : Fin 14 => !x₀ j) = (fun j => decide (j ≠ i₀)) := by
    funext j; by_cases h : j = i₀ <;> simp [x₀, h]
  have hx0_val : evenPartInt f x₀ = -16 := by
    unfold evenPartInt hInt
    rw [hcomp, h1 i₀, hi₀]
    norm_num [boolToInt]
  have hdiff_nonneg : ∀ x : Fin 14 → Bool, 0 ≤ (evenPartInt f x) ^ 2 - 16 * evenPartInt f x := by
    intro x; have := evenPartInt_sq_ge_pos f x; linarith
  have hstrict :
      (evenPartInt f x₀) ^ 2 - 16 * evenPartInt f x₀ ≤
        ∑ x : Fin 14 → Bool, ((evenPartInt f x) ^ 2 - 16 * evenPartInt f x) :=
    Finset.single_le_sum (fun x _ => hdiff_nonneg x) (Finset.mem_univ x₀)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP, hS, hx0_val] at hstrict
  have hstrict_E : 16 * layerA f 0 + 1 ≤ ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 := by omega
  linarith

/-! ### Part 2: Local Antipodal Even-Incidence Bound (`t ≥ 1 → 16 ≤ 2 * A_4 + R`) -/

/-- **Local Antipodal Incidence Bound**: Whenever `S_13(f) ≥ 1`, evaluating `E(e_{i₀}) = -16`
yields `D_2(i₀) + D_4(i₀) = 8`, which implies `16 ≤ 2 * layerA f 4 + spectralSlack f`. -/
theorem local_antipodal_incidence_bound_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (ht1 : 1 ≤ layerTrueCard f 13) :
    16 ≤ 2 * layerA f 4 + spectralSlack f := by
  have hex : ∃ i₀ : Fin 14, f (fun j => decide (j ≠ i₀)) = true := by
    by_contra hall
    push Not at hall
    have hzero : layerTrueCard f 13 = 0 := by
      unfold layerTrueCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; rintro ⟨h13, hfx⟩
      have hScard : ((Finset.univ : Finset (Fin 14)) \ supportOf x).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        change 14 - (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 1
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hScard
      have hxEq : x = (fun j : Fin 14 => decide (j ≠ i₀)) := by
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
      rw [hxEq] at hfx
      exact hall i₀ hfx
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  let x₀ : Fin 14 → Bool := fun j => decide (j = i₀)
  have hcomp : (fun j : Fin 14 => !x₀ j) = (fun j => decide (j ≠ i₀)) := by
    funext j; by_cases h : j = i₀ <;> simp [x₀, h]
  have hx0 : evenPartInt f x₀ = -16 := by
    unfold evenPartInt hInt
    rw [hcomp, h1 i₀, hi₀]; norm_num [boolToInt]
  have heval := evenPartInt_eq_sum f hdeg x₀
  rw [hx0, sum_evenSubsetsLe4_eq_layers] at heval
  have h0term :
      ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x₀ =
        layerA f 0 := by
    have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
    rw [h0set, Finset.sum_singleton, walshSign_empty, mul_one, layerA_zero]
  let D2 : ℤ := ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
    if i₀ ∈ T then zCoeff f T else 0
  let D4 : ℤ := ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
    if i₀ ∈ T then zCoeff f T else 0
  have h2term :
      ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x₀ =
        layerA f 2 - 2 * D2 := by
    unfold layerA D2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro T _
    rw [walshSign_unit]; by_cases hi : i₀ ∈ T <;> simp [hi] <;> ring_nf
  have h4term :
      ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x₀ =
        layerA f 4 - 2 * D4 := by
    unfold layerA D4
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro T _
    rw [walshSign_unit]; by_cases hi : i₀ ∈ T <;> simp [hi] <;> ring_nf
  rw [h0term, h2term, h4term] at heval
  obtain ⟨_, hA2, _, hA4, _⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
  have hDsum : D2 + D4 = 8 := by linarith
  -- Bound `2 * D2 ≤ R_2` and `2 * (D4 - A_4) ≤ R_4`
  have h2D2 :
      2 * D2 ≤ ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T + 1) := by
    unfold D2; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro T _
    by_cases hi : i₀ ∈ T
    · simp only [hi, ↓reduceIte]
      by_cases hz : zCoeff f T ≤ 0 <;> nlinarith
    · simp only [hi, ↓reduceIte, mul_zero]
      by_cases hz : zCoeff f T ≤ -1 <;> nlinarith
  have h2D4 :
      2 * (D4 - layerA f 4) ≤ ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T - 1) := by
    unfold D4 layerA
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro T _
    by_cases hi : i₀ ∈ T
    · simp only [hi, ↓reduceIte, sub_self, mul_zero]
      by_cases hz : zCoeff f T ≤ 0 <;> nlinarith
    · simp only [hi, ↓reduceIte, zero_sub]
      by_cases hz : zCoeff f T ≤ -1 <;> nlinarith
  have hR_le :
      (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T + 1)) +
      (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
          zCoeff f T * (zCoeff f T - 1)) ≤ spectralSlack f := by
    unfold spectralSlack
    have h1n : 0 ≤ ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
        (zCoeff f T - 1) * (zCoeff f T - 2) :=
      Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ 1 <;> nlinarith)
    have h3n : 0 ≤ ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T + 1) :=
      Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ -1 <;> nlinarith)
    have h5n : 0 ≤ ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * (zCoeff f T - 1) :=
      Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ 0 <;> nlinarith)
    linarith
  linarith

/-! ### Part 3: Pure-Integer Walsh–Schwartz–Zippel Support Lower Bound -/

/-- Extend an `n`-bit vector by one trailing bit `b` to an `(n + 1)`-bit vector. -/
def snocBool {n : ℕ} (y : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc y b

lemma walshSign_snoc_not_mem {n : ℕ} (T : Finset (Fin n)) (y : Fin n → Bool) (b : Bool) :
    walshSign (T.map Fin.castSuccEmb) (snocBool y b) = walshSign T y := by
  unfold walshSign snocBool
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fin.snoc_castSucc]

lemma walshSign_snoc_insert_last {n : ℕ} (T : Finset (Fin n)) (y : Fin n → Bool) (b : Bool) :
    walshSign (insert (Fin.last n) (T.map Fin.castSuccEmb)) (snocBool y b) =
      (if b then (-1 : ℤ) else 1) * walshSign T y := by
  have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro i _ h
    exact (Fin.castSucc_lt_last i).ne h
  rw [walshSign_insert hnot, walshSign_snoc_not_mem]
  simp [snocBool, Fin.snoc_last]

/-- **Walsh–Schwartz–Zippel Support Lower Bound**:
Every nonzero integer Walsh polynomial of degree `≤ d` on `n` bits takes nonzero values on
at least `2 ^ (n - d)` points of `{0, 1}^n`. -/
theorem walsh_support_card_ge :
    ∀ (n d : ℕ) (c : Finset (Fin n) → ℤ),
      (∀ T : Finset (Fin n), d < T.card → c T = 0) →
      (∃ x : Fin n → Bool, (∑ T : Finset (Fin n), c T * walshSign T x) ≠ 0) →
      2 ^ (n - d) ≤
        (Finset.univ.filter (fun x : Fin n → Bool =>
          (∑ T : Finset (Fin n), c T * walshSign T x) ≠ 0)).card
  | 0, d, c, _, ⟨x, hx⟩ => by
      have h0 : 0 - d = 0 := Nat.zero_sub d
      rw [h0, pow_zero]
      exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  | n + 1, d, c, hdeg, ⟨x₀, hx₀⟩ => by
      let g : (Fin (n + 1) → Bool) → ℤ := fun x => ∑ T : Finset (Fin (n + 1)), c T * walshSign T x
      let c0 : Finset (Fin n) → ℤ := fun S => c (S.map Fin.castSuccEmb)
      let c1 : Finset (Fin n) → ℤ := fun S => c (insert (Fin.last n) (S.map Fin.castSuccEmb))
      -- Split sum over `Finset (Fin (n+1))` into subsets omitting `Fin.last n` and containing `Fin.last n`.
      have hsplit : ∀ (y : Fin n → Bool) (b : Bool),
          g (snocBool y b) =
            (∑ S : Finset (Fin n), c0 S * walshSign S y) +
            (if b then (-1 : ℤ) else 1) * (∑ S : Finset (Fin n), c1 S * walshSign S y) := by
        intro y b
        unfold g
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun T : Finset (Fin (n + 1)) => Fin.last n ∉ T)]
        have hpart0 :
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) => Fin.last n ∉ T),
                c T * walshSign T (snocBool y b) =
              ∑ S : Finset (Fin n), c0 S * walshSign S y := by
          symm
          apply Finset.sum_nbij (fun S : Finset (Fin n) => S.map Fin.castSuccEmb)
          · intro S _
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro i _ h; exact (Fin.castSucc_lt_last i).ne h
          · intro S₁ _ S₂ _ hEq
            exact Finset.map_injective Fin.castSuccEmb hEq
          · intro T hT
            have hnot : Fin.last n ∉ T := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
            refine ⟨T.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective n h),
              Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            ext i
            simp only [Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
            · intro hiT
              have hne : i ≠ Fin.last n := fun h => hnot (h ▸ hiT)
              obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
              exact ⟨j, Finset.mem_preimage.mpr hiT, rfl⟩
          · intro S _; exact congrArg (c0 S * ·) (walshSign_snoc_not_mem S y b).symm
        have hpart1 :
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) => ¬ Fin.last n ∉ T),
                c T * walshSign T (snocBool y b) =
              (if b then (-1 : ℤ) else 1) * ∑ S : Finset (Fin n), c1 S * walshSign S y := by
          rw [Finset.mul_sum]
          symm
          apply Finset.sum_nbij (fun S : Finset (Fin n) => insert (Fin.last n) (S.map Fin.castSuccEmb))
          · intro S _
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self _ _)⟩
          · intro S₁ _ S₂ _ hEq
            have hn1 : Fin.last n ∉ S₁.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro i _ h; exact (Fin.castSucc_lt_last i).ne h
            have hn2 : Fin.last n ∉ S₂.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro i _ h; exact (Fin.castSucc_lt_last i).ne h
            have := congrArg (fun U => U.erase (Fin.last n)) hEq
            simp only [Finset.erase_insert hn1, Finset.erase_insert hn2] at this
            exact Finset.map_injective Fin.castSuccEmb this
          · intro T hT
            have hmem : Fin.last n ∈ T := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
            refine ⟨(T.erase (Fin.last n)).preimage Fin.castSucc
                (fun a _ b _ h => Fin.castSucc_injective n h),
              Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            ext i
            simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact hmem
              · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hj)).2
            · intro hiT
              by_cases hlast : i = Fin.last n
              · exact Or.inl hlast
              · right
                obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
                exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨hlast, hiT⟩), rfl⟩
          · intro S _
            rw [walshSign_snoc_insert_last]
            dsimp only [c1]; ring
        rw [hpart0, hpart1]
      -- Case split on whether the degree-`(d - 1)` derivative `g1(y) = ∑ c1 S * χ_S(y)` vanishes identically.
      by_cases hdiff : ∃ y : Fin n → Bool, (∑ S : Finset (Fin n), c1 S * walshSign S y) ≠ 0
      · -- Nonzero derivative: `d ≥ 1` (otherwise `c1 ≡ 0`), apply IH at `(n, d - 1)`.
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          obtain ⟨y, hy⟩ := hdiff
          apply hy
          apply Finset.sum_eq_zero; intro S _
          have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro i _ h; exact (Fin.castSucc_lt_last i).ne h
          have hcard : (insert (Fin.last n) (S.map Fin.castSuccEmb)).card = S.card + 1 := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
          have hc0 : c1 S = 0 := hdeg _ (by omega)
          simp [hc0]
        have hc1_deg : ∀ S : Finset (Fin n), d - 1 < S.card → c1 S = 0 := by
          intro S hS
          have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro i _ h; exact (Fin.castSucc_lt_last i).ne h
          have hcard : (insert (Fin.last n) (S.map Fin.castSuccEmb)).card = S.card + 1 := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
          exact hdeg _ (by omega)
        have hih := walsh_support_card_ge n (d - 1) c1 hc1_deg hdiff
        have hexp : n + 1 - d = n - (d - 1) := by omega
        rw [hexp]
        -- For every `y` with `∑ c1 S χ_S(y) ≠ 0`, either `g (snocBool y false) ≠ 0` or `g (snocBool y true) ≠ 0`.
        have hinj :
            (Finset.univ.filter (fun y : Fin n → Bool =>
                (∑ S : Finset (Fin n), c1 S * walshSign S y) ≠ 0)).card ≤
              (Finset.univ.filter (fun x : Fin (n + 1) → Bool => g x ≠ 0)).card := by
          let pick : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun y =>
            if g (snocBool y false) ≠ 0 then snocBool y false else snocBool y true
          apply Finset.card_le_card_of_injOn pick
          · intro y hy
            have hyne : (∑ S : Finset (Fin n), c1 S * walshSign S y) ≠ 0 :=
              (Finset.mem_filter.mp hy).2
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [pick]
            by_cases hf : g (snocBool y false) ≠ 0
            · simp [hf]
            · simp only [hf, ↓reduceIte]
              push Not at hf
              have h0 := hsplit y false
              have h1 := hsplit y true
              simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h0
              simp only [↓reduceIte] at h1
              intro ht
              have : 2 * (∑ S : Finset (Fin n), c1 S * walshSign S y) = 0 := by linarith
              omega
          · intro y₁ _ y₂ _ hEq
            dsimp only [pick] at hEq
            funext i
            have hi := congrFun hEq i.castSucc
            split_ifs at hi
            all_goals simpa [snocBool, Fin.snoc_castSucc] using hi
        exact hih.trans hinj
      · -- Derivative vanishes identically: `g (snocBool y b) = ∑ c0 S χ_S(y)` is independent of `b`!
        push Not at hdiff
        have hconst : ∀ (y : Fin n → Bool) (b : Bool),
            g (snocBool y b) = ∑ S : Finset (Fin n), c0 S * walshSign S y := by
          intro y b; rw [hsplit y b, hdiff y, mul_zero, add_zero]
        have hc0_deg : ∀ S : Finset (Fin n), d < S.card → c0 S = 0 := by
          intro S hS
          exact hdeg (S.map Fin.castSuccEmb) (by rw [Finset.card_map]; exact hS)
        have hne0 : ∃ y : Fin n → Bool, (∑ S : Finset (Fin n), c0 S * walshSign S y) ≠ 0 := by
          let y₀ : Fin n → Bool := fun i => x₀ i.castSucc
          have hxEq : snocBool y₀ (x₀ (Fin.last n)) = x₀ := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [snocBool, Fin.snoc_last]
            · simp [snocBool, Fin.snoc_castSucc, y₀]
          refine ⟨y₀, ?_⟩
          rw [← hconst y₀ (x₀ (Fin.last n)), hxEq]
          exact hx₀
        have hih := walsh_support_card_ge n d c0 hc0_deg hne0
        -- Both `(y, false)` and `(y, true)` lie in the support of `g`, giving `2 * card(supp(g0))`!
        let S0 := Finset.univ.filter (fun y : Fin n → Bool =>
          (∑ S : Finset (Fin n), c0 S * walshSign S y) ≠ 0)
        let imgF := S0.image (fun y => snocBool y false)
        let imgT := S0.image (fun y => snocBool y true)
        have hdisj : Disjoint imgF imgT := by
          rw [Finset.disjoint_left]
          intro x hxF hxT
          obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hxF
          obtain ⟨y₂, _, hEq⟩ := Finset.mem_image.mp hxT
          have := congrFun hEq (Fin.last n)
          simp [snocBool, Fin.snoc_last] at this
        have hsub : imgF ∪ imgT ⊆ Finset.univ.filter (fun x : Fin (n + 1) → Bool => g x ≠ 0) := by
          intro x hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hx with hF | hT
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF
            rw [hconst y false]; exact (Finset.mem_filter.mp hy).2
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hT
            rw [hconst y true]; exact (Finset.mem_filter.mp hy).2
        have hcardF : imgF.card = S0.card := by
          apply Finset.card_image_of_injective
          intro y₁ y₂ hEq; funext i
          have := congrFun hEq i.castSucc
          simpa [snocBool, Fin.snoc_castSucc] using this
        have hcardT : imgT.card = S0.card := by
          apply Finset.card_image_of_injective
          intro y₁ y₂ hEq; funext i
          have := congrFun hEq i.castSucc
          simpa [snocBool, Fin.snoc_castSucc] using this
        have h2card : 2 * S0.card ≤
            (Finset.univ.filter (fun x : Fin (n + 1) → Bool => g x ≠ 0)).card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hcardF, hcardT] at this
          omega
        have hpow_le : 2 ^ (n + 1 - d) ≤ 2 * 2 ^ (n - d) := by
          by_cases hnd : d ≤ n
          · have : n + 1 - d = (n - d) + 1 := by omega
            rw [this, pow_succ]; omega
          · have : n + 1 - d ≤ 1 := by omega
            have h1 : 2 ^ (n + 1 - d) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
            have h2 : 1 ≤ 2 ^ (n - d) := Nat.one_le_pow _ _ (by omega)
            omega
        change 2 ^ (n - d) ≤ S0.card at hih
        change 2 ^ (n + 1 - d) ≤ (Finset.univ.filter (fun x : Fin (n + 1) → Bool => g x ≠ 0)).card
        omega

/-! ### Part 4: Headline Corollaries (`S_2 = 89 ⇒ Self-Dual` and `S_13 = 2 ⇒ A_0 ∈ {0, 1}`) -/

/-- **Automatic Pointwise Self-Duality at `S_2 = 89`**:
Every normalized `(14, 5)` Boolean function `f` with `S_2(f) = 89` satisfies
`f (fun j => !x j) = !(f x)` for all `x : Fin 14 → Bool`!
Proof: `e = 2` forces `t = 0` (`e + t ≤ 2`), the Even-Spectrum Triangle Inequality forces
`A_0 = 0`, hence the even spectral energy is `≤ 4 < 16`, so by Walsh–Schwartz–Zippel for
degree `≤ 4` on `14` variables, `E(x) = 8(h(x) + h(!x))` must vanish identically! -/
theorem layer2_eq_89_forces_self_dual_deg5_dim14_proof :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 89 →
      ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x) := by
  intro f hdeg h0 h1 hS2
  have hdef := antipodal_defect_sum_le_two_deg5_dim14_proof f hdeg h0 h1
  change 89 + layerTrueCard f 13 ≤ layerTrueCard f 2 at hdef
  change layerTrueCard f 2 = 89 at hS2
  have ht0 : layerTrueCard f 13 = 0 := by omega
  obtain ⟨htri_pos, htri_neg, _⟩ := even_spectrum_triangle_bound_deg5_dim14 f hdeg h0 h1
  have ha0 : layerA f 0 = 0 := by omega
  have hEub := even_energy_le_rigidity_rhs f hdeg h0 h1
  have hE_le4 : ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 ≤ 4 := by
    rw [hS2, ht0, ha0] at hEub
    norm_num at hEub
    linarith
  -- Show `evenPartInt f x = 0` for all `x` using Walsh–Schwartz–Zippel (`d = 4, n = 14`).
  have hall_zero : ∀ x : Fin 14 → Bool, evenPartInt f x = 0 := by
    by_contra hne
    push Not at hne
    let cEven : Finset (Fin 14) → ℤ := fun T => if T ∈ evenSubsetsLe4 then zCoeff f T else 0
    have hcEven_eq : ∀ x : Fin 14 → Bool,
        ∑ T : Finset (Fin 14), cEven T * walshSign T x = evenPartInt f x := by
      intro x
      rw [evenPartInt_eq_sum f hdeg x]
      dsimp only [cEven]
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext T; simp
    have hcEven_deg : ∀ T : Finset (Fin 14), 4 < T.card → cEven T = 0 := by
      intro T hT
      have hnot : T ∉ evenSubsetsLe4 := by
        simp only [evenSubsetsLe4, subsetsLe5, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hle ⟨k, hk⟩; omega
      simp [cEven, hnot]
    obtain ⟨x₀, hx₀⟩ := hne
    have hcard_ge := walsh_support_card_ge 14 4 cEven hcEven_deg ⟨x₀, by rwa [hcEven_eq]⟩
    -- Each nonzero point contributes `(±16)^2 = 256` to `∑ x, (evenPartInt f x)^2`.
    have hsum_ge :
        256 * ((Finset.univ.filter (fun x : Fin 14 → Bool => evenPartInt f x ≠ 0)).card : ℤ) ≤
          ∑ x : Fin 14 → Bool, (evenPartInt f x) ^ 2 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro x _
      rcases evenPartInt_values f x with h | h | h <;> rw [h] <;> norm_num
    have hfilt_eq :
        (Finset.univ.filter (fun x : Fin 14 → Bool =>
            (∑ T : Finset (Fin 14), cEven T * walshSign T x) ≠ 0)) =
          Finset.univ.filter (fun x : Fin 14 → Bool => evenPartInt f x ≠ 0) := by
      ext x; simp [hcEven_eq]
    rw [hfilt_eq] at hcard_ge
    have hP := parseval_evenPartInt f hdeg
    have h1024 : (1024 : ℤ) ≤ ((Finset.univ.filter (fun x : Fin 14 → Bool => evenPartInt f x ≠ 0)).card : ℤ) := by
      have : 1024 ≤ (Finset.univ.filter (fun x : Fin 14 → Bool => evenPartInt f x ≠ 0)).card := by
        simpa using hcard_ge
      exact_mod_cast this
    -- `256 * 1024 = 16 * 2^14 ≤ 2^14 * E_even ≤ 4 * 2^14`, contradiction!
    linarith
  intro x
  have hx := hall_zero x
  unfold evenPartInt hInt at hx
  cases hfx : f x <;> cases hfc : f (fun j => !x j) <;>
    simp [hfx, hfc, boolToInt] at hx ⊢

/-- **Two-Profile Collapse for `S_13 = 2`**:
Every normalized `(14, 5)` Boolean function with `S_13(f) = 2` satisfies `S_2(f) = 91` and
`layerA f 0 ∈ {0, 1}` (leaving only the two profiles `(91, 231, 287, 274)` and `(91, 232, 296, 310)`). -/
theorem layer13_eq_2_forces_layerA0_zero_or_one (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hS13 : layerTrueCard f 13 = 2) :
    layerTrueCard f 2 = 91 ∧ (layerA f 0 = 0 ∨ layerA f 0 = 1) := by
  have hdef := antipodal_defect_sum_le_two_deg5_dim14_proof f hdeg h0 h1
  change 89 + layerTrueCard f 13 ≤ layerTrueCard f 2 at hdef
  have hS2_le91 : layerTrueCard f 2 ≤ 91 := by
    have hsub :
        Finset.univ.filter (fun x : Fin 14 → Bool =>
            (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true) ⊆
          Finset.univ.filter (fun x : Fin 14 → Bool =>
            (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hcard_layer2 :
        (Finset.univ.filter (fun x : Fin 14 → Bool =>
            (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)).card = 91 := by
      have hbij :
          (Finset.univ.filter (fun x : Fin 14 → Bool =>
              (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)).card =
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))).card := by
        apply Finset.card_bij (fun x _ => supportOf x)
        · intro x hx
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ hEq
          rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
        · intro P hP
          refine ⟨indicator P, ?_, supportOf_indicator P⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (supportOf (indicator P)).card = 2
          rw [supportOf_indicator]
          exact (Finset.mem_powersetCard.mp hP).2
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_layer2)
  have hS2 : layerTrueCard f 2 = 91 := by omega
  obtain ⟨_, htri_neg, htri_strict⟩ := even_spectrum_triangle_bound_deg5_dim14 f hdeg h0 h1
  have hst := htri_strict (by omega)
  rw [hS2, hS13] at htri_neg hst
  exact ⟨hS2, by omega⟩

end DegreeSensitivity
