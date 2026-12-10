module

public import DegreeSensitivity.EvenSpectrumRigidity

@[expose] public section

/-!
# Self-Dual Local Incidence Identities, Pair Rigidity, and 2-adic Homology (`∂₄ C = 0`)

Pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) of the structural hypergraph and 2-adic
identities governing degree-5 Boolean functions on 14 variables:

1. **Exact 2-adic Fourier–Möbius Divisibility** (`sum_zCoeff_supseteq_eq_mobius`,
   `two_adic_fourier_divisibility_deg5_dim14`):
   For EVERY `f : BooleanFun 14` (not even assuming normalization or self-duality!) and
   every nonempty `U : Finset (Fin 14)` with `U.card ≤ 5`,
     `∑_{T ⊇ U, |T| ≤ 5} zCoeff f T = (-1)^(U.card + 1) * 2^(5 - U.card) * mobiusCoeff f U`,
   hence `2^(5 - U.card) ∣ ∑_{T ⊇ U, |T| ≤ 5} zCoeff f T`.

2. **Self-Dual Odd-Spectrum Vanishing & Boundary-Zero Homology** (`zCoeff_eq_zero_of_self_dual_even`,
   `self_dual_quintic_boundary_even`):
   If `f` is pointwise self-dual (`∀ x, f (!x) = !f x`), then `zCoeff f T = 0` for all even `|T|`,
   and for every 4-subset `U`, `Even (∑_{|T|=5, U ⊆ T} zCoeff f T)` (`∂₄ C = 0` over `𝔽₂`).

3. **Exact Self-Dual Slack & Local Hypergraph Incidence Identities**:
   For every self-dual normalized `(14, 5)` Boolean function `f` with defect edge count `e`,
   vertex defect degree `δ_i`, and vertex-incident sums `p_i = z_{i}`, `U_i = ∑_{|T|=3, i∈T} z_T`,
   `V_i = ∑_{|T|=5, i∈T} z_T`:
   - `spectralSlack f = 28 - 12 * e`,
   - `p_i + U_i + V_i = 16`,
   - `V_i = 36 + 4 * δ_i + p_i`,
   - `U_i = -20 - 4 * δ_i - 2 * p_i`,
   - For every distinct pair `i ≠ j`:
     `∑_{T ⊇ {i, j}, |T| ≤ 5} zCoeff f T = 8 + 8 * (if f(e_i + e_j) = false then 1 else 0)`.
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Exact 2-adic Fourier–Möbius Divisibility -/

private lemma sum_powerset_neg_one_pow_int {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ R ∈ D.powerset, (-1 : ℤ) ^ R.card = if D = ∅ then 1 else 0 := by
  have hR := sum_powerset_neg_one_pow D
  have hcast : ((∑ R ∈ D.powerset, (-1 : ℤ) ^ R.card : ℤ) : ℝ) =
      ((if D = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    push_cast
    convert hR using 1
  exact Int.cast_injective hcast

/-- **Exact 2-adic Fourier–Möbius Identity**:
For every `f : BooleanFun 14` and every nonempty subset `U` with `|U| ≤ 5`,
`∑_{T ⊇ U, |T| ≤ 5} zCoeff f T = (-1)^(U.card + 1) * 2^(5 - U.card) * mobiusCoeff f U`. -/
theorem sum_zCoeff_supseteq_eq_mobius (f : BooleanFun 14) {U : Finset (Fin 14)}
    (hUne : U ≠ ∅) (hUle : U.card ≤ 5) :
    ∑ T ∈ subsetsLe5.filter (fun T => U ⊆ T), zCoeff f T =
      (-1 : ℤ) ^ (U.card + 1) * (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U := by
  classical
  have hno_empty : ∀ T ∈ subsetsLe5.filter (fun T => U ⊆ T), T ≠ ∅ := by
    intro T hT hemp
    have hUT : U ⊆ T := (Finset.mem_filter.mp hT).2
    rw [hemp, Finset.subset_empty] at hUT
    exact hUne hUT
  calc ∑ T ∈ subsetsLe5.filter (fun T => U ⊆ T), zCoeff f T
      = ∑ T ∈ subsetsLe5.filter (fun T => U ⊆ T),
          -((-1 : ℤ) ^ T.card *
            ∑ W ∈ subsetsLe5.filter (fun W => T ⊆ W),
              (2 : ℤ) ^ (5 - W.card) * mobiusCoeff f W) := by
        apply Finset.sum_congr rfl
        intro T hT
        unfold zCoeff
        simp [hno_empty T hT]
    _ = -∑ T ∈ subsetsLe5.filter (fun T => U ⊆ T),
          ∑ W ∈ subsetsLe5.filter (fun W => U ⊆ W),
            if T ⊆ W then (-1 : ℤ) ^ T.card * ((2 : ℤ) ^ (5 - W.card) * mobiusCoeff f W) else 0 := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro T hT
        have hUT : U ⊆ T := (Finset.mem_filter.mp hT).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext W
        simp only [Finset.mem_filter, subsetsLe5, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hW, hTW⟩ => ⟨⟨hW, hUT.trans hTW⟩, hTW⟩, fun ⟨⟨hW, _⟩, hTW⟩ => ⟨hW, hTW⟩⟩
    _ = -∑ W ∈ subsetsLe5.filter (fun W => U ⊆ W),
          (∑ T ∈ (subsetsLe5.filter (fun T => U ⊆ T)).filter (fun T => T ⊆ W), (-1 : ℤ) ^ T.card) *
            ((2 : ℤ) ^ (5 - W.card) * mobiusCoeff f W) := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro W _
        rw [← Finset.sum_filter, Finset.sum_mul]
    _ = -∑ W ∈ subsetsLe5.filter (fun W => U ⊆ W),
          ((-1 : ℤ) ^ U.card * (if W \ U = ∅ then (1 : ℤ) else 0)) *
            ((2 : ℤ) ^ (5 - W.card) * mobiusCoeff f W) := by
        congr 1
        apply Finset.sum_congr rfl
        intro W hW
        have hWle : W.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hW).1).2
        have hUW : U ⊆ W := (Finset.mem_filter.mp hW).2
        congr 1
        rw [← sum_powerset_neg_one_pow_int (W \ U), Finset.mul_sum]
        symm
        apply Finset.sum_nbij (fun R => U ∪ R)
        · intro R hR
          have hRsub : R ⊆ W \ U := Finset.mem_powerset.mp hR
          have hsubW : U ∪ R ⊆ W := Finset.union_subset hUW (hRsub.trans Finset.sdiff_subset)
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card hsubW).trans hWle⟩,
            Finset.subset_union_left⟩, hsubW⟩
        · intro R₁ hR₁ R₂ hR₂ hEq
          have hd1 : Disjoint R₁ U := Finset.disjoint_of_subset_left
            (Finset.mem_powerset.mp (Finset.mem_coe.mp hR₁)) Finset.sdiff_disjoint
          have hd2 : Disjoint R₂ U := Finset.disjoint_of_subset_left
            (Finset.mem_powerset.mp (Finset.mem_coe.mp hR₂)) Finset.sdiff_disjoint
          have := congrArg (fun S => S \ U) hEq
          simpa [Finset.union_sdiff_cancel_left hd1.symm, Finset.union_sdiff_cancel_left hd2.symm] using this
        · intro T hT
          have hUT : U ⊆ T := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).1).2
          have hTW : T ⊆ W := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
          refine ⟨T \ U, Finset.mem_coe.mpr (Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff hTW (Finset.Subset.refl U))), ?_⟩
          exact Finset.union_sdiff_of_subset hUT
        · intro R hR
          have hd : Disjoint U R := (Finset.disjoint_of_subset_left
            (Finset.mem_powerset.mp hR) Finset.sdiff_disjoint).symm
          rw [Finset.card_union_of_disjoint hd, pow_add]
    _ = -((-1 : ℤ) ^ U.card * ((2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U)) := by
        congr 1
        rw [Finset.sum_eq_single U]
        · simp
        · intro W hW hne
          have hUW : U ⊆ W := (Finset.mem_filter.mp hW).2
          have hdiff : W \ U ≠ ∅ := by
            intro hemp
            exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hUW)
          simp [hdiff]
        · intro h; exfalso; apply h
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUle⟩, Finset.Subset.refl U⟩
    _ = (-1 : ℤ) ^ (U.card + 1) * (2 : ℤ) ^ (5 - U.card) * mobiusCoeff f U := by
        rw [pow_succ]; ring

/-- **2-adic Fourier Divisibility Theorem**:
For every `f : BooleanFun 14` and every nonempty `U` with `|U| ≤ 5`,
`2^(5 - |U|)` divides `∑_{T ⊇ U, |T| ≤ 5} zCoeff f T`. -/
theorem two_adic_fourier_divisibility_deg5_dim14 (f : BooleanFun 14) {U : Finset (Fin 14)}
    (hUne : U ≠ ∅) (hUle : U.card ≤ 5) :
    (2 : ℤ) ^ (5 - U.card) ∣ ∑ T ∈ subsetsLe5.filter (fun T => U ⊆ T), zCoeff f T := by
  rw [sum_zCoeff_supseteq_eq_mobius f hUne hUle]
  exact ⟨(-1 : ℤ) ^ (U.card + 1) * mobiusCoeff f U, by ring⟩

/-! ### Part 2: Self-Dual Spectrum Vanishing & `∂₄ C = 0` over `𝔽₂` -/

/-- For any pointwise self-dual degree-`≤ 5` Boolean function `f`, every even-degree
Walsh–Fourier coefficient `zCoeff f T` vanishes. -/
theorem zCoeff_eq_zero_of_self_dual_even (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    {T : Finset (Fin 14)} (hTle : T.card ≤ 5) (hTeven : Even T.card) :
    zCoeff f T = 0 := by
  have hE0 : ∀ x : Fin 14 → Bool, evenPartInt f x = 0 := by
    intro x
    unfold evenPartInt hInt
    rw [hsd x]
    cases f x <;> simp [boolToInt]
  have hP := parseval_evenPartInt f hdeg
  have hsum0 : ∑ x : Fin 14 → Bool, (evenPartInt f x) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro x _; rw [hE0 x]; norm_num
  rw [hsum0] at hP
  have hEsum0 : ∑ S ∈ evenSubsetsLe4, (zCoeff f S) ^ 2 = 0 := by
    have hpow : ((2 : ℤ) ^ 14) ≠ 0 := by norm_num
    exact mul_left_cancel₀ hpow (by linarith)
  have hTmem : T ∈ evenSubsetsLe4 :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTle⟩, hTeven⟩
  have hsq_le : (zCoeff f T) ^ 2 ≤ ∑ S ∈ evenSubsetsLe4, (zCoeff f S) ^ 2 :=
    Finset.single_le_sum (fun S _ => sq_nonneg _) hTmem
  have hsq0 : (zCoeff f T) ^ 2 = 0 := le_antisymm (hEsum0 ▸ hsq_le) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq0

/-- **Simplicial Homology Boundary-Zero Condition (`∂₄ C = 0` over `𝔽₂`)**:
For every pointwise self-dual degree-`≤ 5` Boolean function `f : {0,1}^14 → {0,1}` and every
4-subset `U`, the sum of incident quintic coefficients `∑_{|T|=5, U ⊆ T} zCoeff f T` is EVEN. -/
theorem self_dual_quintic_boundary_even (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    {U : Finset (Fin 14)} (hUcard : U.card = 4) :
    Even (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T),
      zCoeff f T) := by
  have hUne : U ≠ ∅ := by intro h; rw [h] at hUcard; simp at hUcard
  have hdiv := two_adic_fourier_divisibility_deg5_dim14 f hUne (by omega)
  rw [hUcard] at hdiv
  have h2div : (2 : ℤ) ∣ ∑ T ∈ subsetsLe5.filter (fun T => U ⊆ T), zCoeff f T := by
    simpa using hdiv
  have hsplit :
      ∑ T ∈ subsetsLe5.filter (fun T => U ⊆ T), zCoeff f T =
        zCoeff f U +
        ∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T),
          zCoeff f T := by
    have hset :
        subsetsLe5.filter (fun T => U ⊆ T) =
          insert U ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T)) := by
      ext T
      simp only [subsetsLe5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨hTle, hUT⟩
        have hge : 4 ≤ T.card := hUcard ▸ Finset.card_le_card hUT
        by_cases h4 : T.card = 4
        · left; exact (Finset.eq_of_subset_of_card_le hUT (by omega)).symm
        · right; exact ⟨by omega, hUT⟩
      · rintro (rfl | ⟨h5, hUT⟩)
        · exact ⟨by omega, Finset.Subset.refl _⟩
        · exact ⟨by omega, hUT⟩
    have hnotmem :
        U ∉ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T) := by
      simp [Finset.mem_powersetCard, hUcard]
    rw [hset, Finset.sum_insert hnotmem]
  have hzU : zCoeff f U = 0 :=
    zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨2, by omega⟩
  rw [hsplit, hzU, zero_add] at h2div
  exact even_iff_two_dvd.mpr h2div

/-! ### Part 3: Self-Dual Local Hypergraph Incidence Identities -/

/-- Sum of `zCoeff f T` over all subsets `T` of exact cardinality `j` containing `i`. -/
def incidentLayerSum (f : BooleanFun 14) (j : ℕ) (i : Fin 14) : ℤ :=
  ∑ T ∈ (Finset.powersetCard j (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T),
    zCoeff f T

/-- Defect-graph degree `δ_i = #{j ≠ i : f(e_i + e_j) = false}` of coordinate `i`. -/
def defectDeg (f : BooleanFun 14) (i : Fin 14) : ℤ :=
  ∑ k ∈ Finset.univ.erase i, if f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0

lemma self_dual_layer13_zero (f : BooleanFun 14)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) :
    layerTrueCard f 13 = 0 := by
  have hsum := layerTrueCard_thirteen_eq_sum f
  have hall : ∀ i : Fin 14, boolToInt (f (fun j => decide (j ≠ i))) = 0 := by
    intro i
    have hcomp : (fun j : Fin 14 => decide (j ≠ i)) = (fun j => !decide (j = i)) := by
      funext j; by_cases h : j = i <;> simp [h]
    rw [hcomp, hsd, h1 i]; rfl
  simp only [hall, Finset.sum_const_zero] at hsum
  omega

/-- For any self-dual normalized `(14, 5)` Boolean function, `spectralSlack f = 28 - 12 * e`. -/
theorem self_dual_slack_eq (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) :
    spectralSlack f = 28 - 12 * (91 - (layerTrueCard f 2 : ℤ)) := by
  have hid := antipodal_spectral_rigidity_identity_deg5_dim14 f hdeg h0 h1
  have ht0 := self_dual_layer13_zero f h1 hsd
  have ha0 : layerA f 0 = 0 := by
    rw [layerA_zero]
    exact zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by simp) ⟨0, by simp⟩
  rw [ht0, ha0] at hid
  simp only [Nat.cast_zero] at hid
  linarith

private lemma self_dual_walsh_expansion_odd (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) (x : Fin 14 → Bool) :
    16 * hInt f x =
      (∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x) +
      (∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x) +
      (∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x) := by
  have hexp := walsh_expansion_deg5_dim14 f hdeg x
  rw [sum_subsetsLe5_eq_layers, sum_range_six] at hexp
  have h0 : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x = 0 := by
    apply Finset.sum_eq_zero; intro T hT
    have hc : T.card = 0 := (Finset.mem_powersetCard.mp hT).2
    rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨0, by omega⟩, zero_mul]
  have h2 : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x = 0 := by
    apply Finset.sum_eq_zero; intro T hT
    have hc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
    rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨1, by omega⟩, zero_mul]
  have h4 : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T x = 0 := by
    apply Finset.sum_eq_zero; intro T hT
    have hc : T.card = 4 := (Finset.mem_powersetCard.mp hT).2
    rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨2, by omega⟩, zero_mul]
  rw [h0, h2, h4] at hexp
  linarith

private lemma sum_layer_walsh_unit (f : BooleanFun 14) (j : ℕ) (i : Fin 14) :
    ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)),
        zCoeff f T * walshSign T (fun k => decide (k = i)) =
      layerA f j - 2 * incidentLayerSum f j i := by
  unfold layerA incidentLayerSum
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro T _
  rw [walshSign_unit]; by_cases hi : i ∈ T <;> simp [hi]; ring

private lemma sum_erase_pair_walsh (T : Finset (Fin 14)) (i : Fin 14) :
    ∑ k ∈ Finset.univ.erase i, walshSign T (fun j => decide (j = i ∨ j = k)) =
      if i ∈ T then 2 * (T.card : ℤ) - 15 else 13 - 2 * (T.card : ℤ) := by
  let s : Fin 14 → ℤ := fun m => if m ∈ T then (-1 : ℤ) else 1
  have hcongr :
      ∑ k ∈ Finset.univ.erase i, walshSign T (fun j => decide (j = i ∨ j = k)) =
        s i * ∑ k ∈ Finset.univ.erase i, s k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    exact walshSign_pair T (Ne.symm (Finset.mem_erase.mp hk).1)
  have herase : ∑ k ∈ Finset.univ.erase i, s k = (14 - 2 * (T.card : ℤ)) - s i := by
    have hadd := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)
    have htot : ∑ k : Fin 14, s k = 14 - 2 * (T.card : ℤ) := sum_unit_sign T
    linarith
  rw [hcongr, herase]
  dsimp only [s]
  by_cases hi : i ∈ T <;> simp [hi] <;> ring

/-- **Exact Self-Dual Vertex Incidence Identities**:
For every self-dual normalized `(14, 5)` Boolean function `f` and every coordinate `i : Fin 14`:
  - `p_i + U_i + V_i = 16`,
  - `V_i = 36 + 4 * δ_i + p_i`,
  - `U_i = -20 - 4 * δ_i - 2 * p_i`. -/
theorem self_dual_vertex_incidence_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (i : Fin 14) :
    let p_i := incidentLayerSum f 1 i
    let U_i := incidentLayerSum f 3 i
    let V_i := incidentLayerSum f 5 i
    let δ_i := defectDeg f i
    p_i + U_i + V_i = 16 ∧
    V_i = 36 + 4 * δ_i + p_i ∧
    U_i = -20 - 4 * δ_i - 2 * p_i := by
  have ht0 := self_dual_layer13_zero f h1 hsd
  have ha0 : layerA f 0 = 0 := by
    rw [layerA_zero]; exact zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by simp) ⟨0, by simp⟩
  obtain ⟨hA1, _, hA3, _, hA5⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
  rw [ht0] at hA1 hA5
  rw [ha0] at hA1 hA3 hA5
  simp only [Nat.cast_zero] at hA1 hA5
  -- Equation 1: evaluate at `x = e_i`
  have heq1 : incidentLayerSum f 1 i + incidentLayerSum f 3 i + incidentLayerSum f 5 i = 16 := by
    have h := self_dual_walsh_expansion_odd f hdeg hsd (fun j => decide (j = i))
    rw [sum_layer_walsh_unit, sum_layer_walsh_unit, sum_layer_walsh_unit] at h
    have hlhs : 16 * hInt f (fun j => decide (j = i)) = -16 := by simp [hInt, h1 i]
    rw [hlhs] at h
    linarith
  -- Equation 2: sum over `k ≠ i` of `16 * hInt f (e_i + e_k)`
  have heq2 :
      24 * incidentLayerSum f 1 i + 16 * incidentLayerSum f 3 i + 8 * incidentLayerSum f 5 i =
        -32 - 32 * defectDeg f i := by
    have hsum :
        ∑ k ∈ Finset.univ.erase i, 16 * hInt f (fun j => decide (j = i ∨ j = k)) =
          ∑ k ∈ Finset.univ.erase i,
            ((∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
                zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k))) +
             (∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
                zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k))) +
             (∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
                zCoeff f T * walshSign T (fun j => decide (j = i ∨ j = k)))) :=
      Finset.sum_congr rfl (fun k _ => self_dual_walsh_expansion_odd f hdeg hsd _)
    have hlhs :
        ∑ k ∈ Finset.univ.erase i, 16 * hInt f (fun j => decide (j = i ∨ j = k)) =
          32 * defectDeg f i - 208 := by
      unfold defectDeg
      have hcard : (Finset.univ.erase i : Finset (Fin 14)).card = 13 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc ∑ k ∈ Finset.univ.erase i, 16 * hInt f (fun j => decide (j = i ∨ j = k))
          = ∑ k ∈ Finset.univ.erase i,
              (32 * (if f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) - 16) := by
            apply Finset.sum_congr rfl; intro k _
            unfold hInt; cases f (fun j => decide (j = i ∨ j = k)) <;> simp [boolToInt]
        _ = 32 * (∑ k ∈ Finset.univ.erase i,
              if f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) -
            ∑ _k ∈ Finset.univ.erase i, (16 : ℤ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 32 * (∑ k ∈ Finset.univ.erase i,
              if f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) - 208 := by
            rw [Finset.sum_const, hcard]; norm_num
    have hlayer_sum : ∀ j : ℕ,
        ∑ k ∈ Finset.univ.erase i,
          ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)),
            zCoeff f T * walshSign T (fun m => decide (m = i ∨ m = k)) =
          (13 - 2 * (j : ℤ)) * layerA f j + (4 * (j : ℤ) - 28) * incidentLayerSum f j i := by
      intro j
      rw [Finset.sum_comm]
      unfold layerA incidentLayerSum
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T hT
      have hc : T.card = j := (Finset.mem_powersetCard.mp hT).2
      rw [← Finset.mul_sum, sum_erase_pair_walsh, hc]
      by_cases hi : i ∈ T <;> simp [hi] <;> ring
    rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hlayer_sum 1, hlayer_sum 3, hlayer_sum 5] at hsum
    simp only [Nat.cast_one, Nat.cast_ofNat] at hsum
    linarith
  dsimp only
  refine ⟨heq1, by omega, by omega⟩

/-- **Exact Self-Dual Pair Incidence Identity**:
For every self-dual normalized `(14, 5)` Boolean function `f` and every distinct pair `i ≠ k`,
`∑_{T ⊇ {i, k}, |T| ≤ 5} zCoeff f T = 8 + 8 * (if f(e_i + e_k) = false then 1 else 0)`. -/
theorem self_dual_pair_incidence_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    {i k : Fin 14} (hik : i ≠ k) :
    ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ k ∈ T), zCoeff f T =
      8 + 8 * (if f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) := by
  have ht0 := self_dual_layer13_zero f h1 hsd
  have ha0 : layerA f 0 = 0 := by
    rw [layerA_zero]; exact zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by simp) ⟨0, by simp⟩
  obtain ⟨hA1, _, hA3, _, hA5⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
  rw [ht0] at hA1 hA5
  rw [ha0] at hA1 hA3 hA5
  simp only [Nat.cast_zero] at hA1 hA5
  obtain ⟨hDi, _, _⟩ := self_dual_vertex_incidence_deg5_dim14 f hdeg h0 h1 hsd i
  obtain ⟨hDk, _, _⟩ := self_dual_vertex_incidence_deg5_dim14 f hdeg h0 h1 hsd k
  have hpair := self_dual_walsh_expansion_odd f hdeg hsd (fun j => decide (j = i ∨ j = k))
  -- Expand each odd layer `j ∈ {1, 3, 5}` using `χ_T(e_i+e_k) = 1 - 2*1_{i∈T} - 2*1_{k∈T} + 4*1_{i∈T ∧ k∈T}`
  have hlayer_pair : ∀ j : ℕ,
      ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)),
          zCoeff f T * walshSign T (fun m => decide (m = i ∨ m = k)) =
        layerA f j - 2 * incidentLayerSum f j i - 2 * incidentLayerSum f j k +
          4 * ∑ T ∈ (Finset.powersetCard j (Finset.univ : Finset (Fin 14))).filter
              (fun T => i ∈ T ∧ k ∈ T), zCoeff f T := by
    intro j
    unfold layerA incidentLayerSum
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro T _
    rw [walshSign_pair T hik]
    by_cases hi : i ∈ T <;> by_cases hk : k ∈ T <;> simp [hi, hk] <;> ring_nf
  rw [hlayer_pair 1, hlayer_pair 3, hlayer_pair 5] at hpair
  -- Relate sum over `{1, 3, 5}` layers to `subsetsLe5.filter (fun T => i ∈ T ∧ k ∈ T)`
  have hodd_pair_sum :
      ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ k ∈ T), zCoeff f T =
        (∑ T ∈ (Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))).filter
            (fun T => i ∈ T ∧ k ∈ T), zCoeff f T) +
        (∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter
            (fun T => i ∈ T ∧ k ∈ T), zCoeff f T) +
        (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter
            (fun T => i ∈ T ∧ k ∈ T), zCoeff f T) := by
    rw [Finset.sum_filter, sum_subsetsLe5_eq_layers, sum_range_six]
    have h0z : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)),
        (if i ∈ T ∧ k ∈ T then zCoeff f T else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      have hc : T.card = 0 := (Finset.mem_powersetCard.mp hT).2
      rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨0, by omega⟩]; simp
    have h2z : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
        (if i ∈ T ∧ k ∈ T then zCoeff f T else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      have hc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
      rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨1, by omega⟩]; simp
    have h4z : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
        (if i ∈ T ∧ k ∈ T then zCoeff f T else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      have hc : T.card = 4 := (Finset.mem_powersetCard.mp hT).2
      rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨2, by omega⟩]; simp
    rw [h0z, h2z, h4z]
    simp only [Finset.sum_filter]
    ring
  have hlhs :
      16 * hInt f (fun j => decide (j = i ∨ j = k)) =
        32 * (if f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) - 16 := by
    unfold hInt; cases f (fun j => decide (j = i ∨ j = k)) <;> simp [boolToInt]
  rw [hlhs] at hpair
  linarith

end DegreeSensitivity
