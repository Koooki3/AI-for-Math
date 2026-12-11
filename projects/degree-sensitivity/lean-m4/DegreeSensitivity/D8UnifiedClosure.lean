module

public import DegreeSensitivity.SupportExtensionAndD8Reduction

@[expose] public section

/-!
# End-to-End `M4` Closure of `D = 8, w = (2^8, 1^k)` (`k ≥ 5`) via 7-Subcube Mod-3 Obstructions

Self-contained, solver-free, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) closing the entire registered
finite two-block weighted catalog:

1. **`no_deg4_dim8_u_slice_raw`**:
   No degree-`≤ 4` Boolean function `g : {0,1}^8 → {0,1}` satisfies `S_1(g) = 8` and `S_4(g) = 1`
   (covering the unified slice `U = (1, 8, 16, 9, 1, 10, 14, 5, 0)`).
   *3-line proof*: pick `i` in the support of the unique weight-4 `1`-input, restrict to `x_i = 0`,
   and set `f_7(y) := 1 - g(ι_i(y))` on `{0,1}^7`. Then `deg(f_7) ≤ 4`, `S_1(f_7) = 0`, `S_4(f_7) = 35`,
   so the exact 7-cube degree-`≤ 4` identity `S_7 = 15 S_0 - 10 S_1 + 6 S_2 - 3 S_3 + S_4` yields
   `S_7(f_7) ≡ 35 ≡ 2 (mod 3)`, contradicting `S_7(f_7) ∈ {0, 1}`!

2. **`no_deg4_dim8_p1_slice_raw`**:
   No degree-`≤ 4` Boolean function `g : {0,1}^8 → {0,1}` satisfies `S_0(g) = 0`, `S_1(g) = 8`,
   `S_2(g) = 28`, and `S_5(g) ∈ {1, 2}` (covering `P1 = (0, 8, 28, 33, 13, 2, 6, 5, 1)`).
   *3-line proof*: for EVERY coordinate `i : Fin 8`, restrict to `g_i(y) := g(ι_i(y))` on `{0,1}^7`.
   Then `deg(g_i) ≤ 4`, `S_0(g_i) = 0`, `S_1(g_i) = 7`, `S_2(g_i) = 21`, and `0 ≤ S_5(g_i) ≤ 2`.
   The exact 7-cube degree-`≤ 4` identity `S_5 = 21 S_0 - 15 S_1 + 10 S_2 - 6 S_3 + 3 S_4` yields
   `S_5(g_i) ≡ 105 ≡ 0 (mod 3)`, hence `S_5(g_i) = 0` for all `i : Fin 8`. Double-counting zeros
   of weight-5 vectors gives `3 * S_5(g) = ∑_i S_5(g_i) = 0`, contradicting `1 ≤ S_5(g)`!

3. **`d8_2x8_1x5_p2_p3_forces_u_slice_raw`**:
   Under `D = 8, w = (2^8, 1^5)`, the quadratic identity
   `M_3(1^5) = 6 M_3(0) - 3 ∑_{|y|=1} M_3(y) + ∑_{|y|=2} M_3(y)` (from `K_3^5 + 2 K_4^5 + 4 K_5^5`)
   together with `ValidSlice8` at `M_4 = -14` (`20 ≤ M_3(y) ≤ 36`, `M_0 = 1 → M_3 ≤ 25`,
   `M_0 = 1 ∧ M_3 = 25 → U`) forces at least 3 unit slices to equal `U` in `P2` and all 5 unit
   slices to equal `U` in `P3` (and under light-evenization, all 10 weight-2 slices equal `V`).

4. **`weighted_d8_no_2_8_1_k_poly_raw`**:
   Unconditional end-to-end No-Go theorem: for EVERY `k ≥ 5`, NO normalized, origin-sensitive
   Boolean function `F : {0,1}^{8+k} → {0,1}` admits a real polynomial representation of weighted
   degree `≤ 8` under `w = (2^8, 1^k)`.
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: 7-Cube Möbius Layer Identities (`deg ≤ 4`) & Coordinate-Zero Restriction -/

private def sliceM7 (g : BooleanFun 7) (a : ℕ) : ℤ :=
  ∑ U ∈ Finset.powersetCard a (Finset.univ : Finset (Fin 7)), mobiusCoeff g U

private def sliceS7 (g : BooleanFun 7) (k : ℕ) : ℤ :=
  ((Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = k ∧ g y = true)).card : ℤ)

private lemma sliceS7_eq_sum_sliceM7 (g : BooleanFun 7)
    (hdeg4 : ∀ U : Finset (Fin 7), 4 < U.card → mobiusCoeff g U = 0) (k : ℕ) :
    sliceS7 g k = ∑ a ∈ Finset.range 5,
      (if a ≤ k then (Nat.choose (7 - a) (k - a) : ℤ) else 0) * sliceM7 g a := by
  classical
  have hS : sliceS7 g k = ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = k), boolToInt (g y) := by
    unfold sliceS7
    have h1 : ∀ y : Fin 7 → Bool, boolToInt (g y) = if g y = true then (1 : ℤ) else 0 := by intro y; cases g y <;> rfl
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmob : ∀ y : Fin 7 → Bool,
      boolToInt (g y) = ∑ U ∈ (Finset.univ : Finset (Finset (Fin 7))).filter (fun U => U.card ≤ 4),
        (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff g U := by
    intro y; apply Int.cast_injective (α := ℝ)
    have h1 := representsPoly_mobius g y
    change MvPolynomial.eval (fun i => boolToReal (y i))
      (multilinearPoly (fun S => (mobiusCoeff g S : ℝ))) = boolToReal (g y) at h1
    rw [← boolToReal_eq_cast, ← h1]; unfold multilinearPoly; rw [map_sum]; push_cast
    symm; rw [Finset.sum_subset (Finset.filter_subset _ _)]
    · apply Finset.sum_congr rfl; intro U _
      unfold monomialPoly; rw [map_mul, MvPolynomial.eval_C, map_prod]
      have hprod : ∏ i ∈ U, MvPolynomial.eval (fun j => boolToReal (y j)) (MvPolynomial.X i) =
          if U ⊆ supportOf y then (1 : ℝ) else 0 := by
        simp only [MvPolynomial.eval_X]
        by_cases hsub : U ⊆ supportOf y
        · rw [if_pos hsub]; apply Finset.prod_eq_one; intro i hi
          have : y i = true := (Finset.mem_filter.mp (hsub hi)).2; simp [boolToReal, this]
        · rw [if_neg hsub]
          obtain ⟨i, hiU, hiy⟩ := Finset.not_subset.mp hsub
          have hfalse : y i = false := by
            cases hy : y i
            · rfl
            · exfalso; exact hiy (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩)
          exact Finset.prod_eq_zero hiU (by simp [boolToReal, hfalse])
      rw [hprod]; split_ifs <;> ring
    · intro U _ hnot
      have hgt : 4 < U.card := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      rw [hdeg4 U hgt]; simp
  rw [hS]; simp_rw [hmob]; rw [Finset.sum_comm]
  have hcnt : ∀ U : Finset (Fin 7),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = k),
        (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff g U =
      (if U.card ≤ k then (Nat.choose (7 - U.card) (k - U.card) : ℤ) else 0) * mobiusCoeff g U := by
    intro U; rw [← Finset.sum_mul]; congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    by_cases hUk : U.card ≤ k
    · rw [if_pos hUk]
      have hbij :
          (Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = k ∧ U ⊆ supportOf y)).card =
          (Finset.powersetCard (k - U.card) Uᶜ).card := by
        refine Finset.card_bij (fun y _ => supportOf y \ U) ?_ ?_ ?_
        · intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨hyk, hUy⟩
          rw [Finset.mem_powersetCard]
          refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
          rw [Finset.card_sdiff_of_subset hUy, hyk]
        · intro y₁ hy₁ y₂ hy₂ hEq
          have hs : supportOf y₁ = supportOf y₂ := by
            rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hy₁).2.2,
                ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hy₂).2.2, hEq]
          rw [← indicator_supportOf y₁, ← indicator_supportOf y₂, hs]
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
      have hemp : Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = k ∧ U ⊆ supportOf y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro y _ ⟨hyk, hUy⟩; have := Finset.card_le_card hUy; omega
      rw [hemp]; simp
  simp_rw [hcnt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)]
  · apply Finset.sum_congr rfl; intro a ha
    have ha4 : a ≤ 4 := by have := Finset.mem_range.mp ha; omega
    have hflt : ((Finset.univ : Finset (Finset (Fin 7))).filter (fun U => U.card ≤ 4)).filter (fun U => U.card = a) =
        Finset.powersetCard a Finset.univ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    rw [hflt]; unfold sliceM7; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro U hU; rw [(Finset.mem_powersetCard.mp hU).2]
  · intro U hU; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hU).2; omega

/-- Exact 7-cube degree-`≤ 4` layer identities (`S_5` and `S_7` in terms of `S_0..S_4`). -/
private lemma sliceS7_deg4_identities (g : BooleanFun 7) (P : MvPolynomial (Fin 7) ℝ)
    (hdegP : ∀ m ∈ P.support, (∑ i : Fin 7, m i) ≤ 4)
    (hrepP : ∀ y : Fin 7 → Bool, MvPolynomial.eval (fun i => boolToReal (y i)) P = boolToReal (g y)) :
    sliceS7 g 7 = 15 * sliceS7 g 0 - 10 * sliceS7 g 1 + 6 * sliceS7 g 2 - 3 * sliceS7 g 3 + sliceS7 g 4 ∧
    sliceS7 g 5 = 21 * sliceS7 g 0 - 15 * sliceS7 g 1 + 10 * sliceS7 g 2 - 6 * sliceS7 g 3 + 3 * sliceS7 g 4 := by
  have hdeg4 : ∀ U : Finset (Fin 7), 4 < U.card → mobiusCoeff g U = 0 := by
    intro U hU
    refine mobiusCoeff_eq_zero_of_wdeg_gt (D := 4) (fun _ => 1) g P ?_ hrepP ?_
    · intro m hm; simpa using hdegP m hm
    · simpa using hU
  have hS := sliceS7_eq_sum_sliceM7 g hdeg4
  have h0 := hS 0; have h1 := hS 1; have h2 := hS 2; have h3 := hS 3
  have h4 := hS 4; have h5 := hS 5; have h7 := hS 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at h0 h1 h2 h3 h4 h5 h7
  norm_num at h0 h1 h2 h3 h4 h5 h7
  constructor <;> linarith

/-- Restricting a degree-`≤ 4` polynomial on `Fin 8` by setting coordinate `i` to `0` yields a
degree-`≤ 4` polynomial on `Fin 7` representing `y ↦ g (Fin.insertNth i false y)`. -/
private lemma restrict_zero_deg4_dim8 (g : BooleanFun 8) (P : MvPolynomial (Fin 8) ℝ)
    (hdegP : ∀ m ∈ P.support, (∑ j : Fin 8, m j) ≤ 4)
    (hrepP : ∀ x : Fin 8 → Bool, MvPolynomial.eval (fun j => boolToReal (x j)) P = boolToReal (g x))
    (i : Fin 8) :
    ∃ P7 : MvPolynomial (Fin 7) ℝ,
      (∀ m ∈ P7.support, (∑ k : Fin 7, m k) ≤ 4) ∧
      (∀ y : Fin 7 → Bool, MvPolynomial.eval (fun k => boolToReal (y k)) P7 =
        boolToReal (g (Fin.insertNth i false y))) := by
  let sub : Fin 8 → MvPolynomial (Fin 7) ℝ := Fin.insertNth i 0 MvPolynomial.X
  let P7 : MvPolynomial (Fin 7) ℝ := MvPolynomial.bind₁ sub P
  refine ⟨P7, ?_, ?_⟩
  · intro m hm
    have hP7_sum : P7 = ∑ m₀ ∈ P.support.filter (fun m₀ => m₀ i = 0),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin 7 => m₀ (i.succAbove k))) (P.coeff m₀) := by
      dsimp only [P7]; conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum]
      trans ∑ m₀ ∈ P.support.filter (fun m₀ => m₀ i = 0),
          MvPolynomial.bind₁ sub (MvPolynomial.monomial m₀ (P.coeff m₀))
      · symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun m₀ hm₀ hnot => ?_)
        have hm0i : m₀ i ≠ 0 := by intro h; exact hnot (Finset.mem_filter.mpr ⟨hm₀, h⟩)
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
        simp_rw [map_pow, MvPolynomial.bind₁_X_right]
        have hi_mem : i ∈ m₀.support := Finsupp.mem_support_iff.mpr hm0i
        have hzero : (sub i) ^ m₀ i = 0 := by
          dsimp only [sub]; rw [Fin.insertNth_apply_same, zero_pow hm0i]
        rw [Finset.prod_eq_zero hi_mem hzero, mul_zero]
      · apply Finset.sum_congr rfl; intro m₀ hm₀
        have hm0i : m₀ i = 0 := (Finset.mem_filter.mp hm₀).2
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
        simp_rw [map_pow, MvPolynomial.bind₁_X_right]
        have hprod_all : ∏ v ∈ m₀.support, (sub v) ^ m₀ v = ∏ v : Fin 8, (sub v) ^ m₀ v :=
          Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
        rw [hprod_all, Fin.prod_univ_succAbove _ i]
        have hself : (sub i) ^ m₀ i = 1 := by rw [hm0i, pow_zero]
        rw [hself, one_mul]
        have hrest : ∏ k : Fin 7, (sub (i.succAbove k)) ^ m₀ (i.succAbove k) =
            ∏ k : Fin 7, (MvPolynomial.X k : MvPolynomial (Fin 7) ℝ) ^ m₀ (i.succAbove k) := by
          apply Finset.prod_congr rfl; intro k _
          dsimp only [sub]; rw [Fin.insertNth_apply_succAbove]
        rw [hrest, MvPolynomial.monomial_eq, Finsupp.prod]
        congr 1; symm
        refine Finset.prod_subset (Finset.subset_univ _) (fun k _ hk => ?_)
        have : (Finsupp.equivFunOnFinite.symm (fun k : Fin 7 => m₀ (i.succAbove k))) k = 0 :=
          Finsupp.notMem_support_iff.mp hk
        simpa using congrArg (fun e => (MvPolynomial.X k : MvPolynomial (Fin 7) ℝ) ^ e) this
    rw [hP7_sum] at hm
    have hex : ∃ m₀ ∈ P.support.filter (fun m₀ => m₀ i = 0),
        m = Finsupp.equivFunOnFinite.symm (fun k : Fin 7 => m₀ (i.succAbove k)) := by
      classical
      by_contra hno; push_neg at hno
      have h0 : (∑ m₀ ∈ P.support.filter (fun m₀ => m₀ i = 0),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin 7 => m₀ (i.succAbove k))) (P.coeff m₀)).coeff m = 0 := by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero (fun m₀ hm₀ => by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm (hno m₀ hm₀))])
      exact (MvPolynomial.mem_support_iff.mp hm) h0
    obtain ⟨m₀, hm₀, rfl⟩ := hex
    have hm0s : m₀ ∈ P.support := (Finset.mem_filter.mp hm₀).1
    have hm0i : m₀ i = 0 := (Finset.mem_filter.mp hm₀).2
    have hsum : ∑ k : Fin 7, (Finsupp.equivFunOnFinite.symm (fun k : Fin 7 => m₀ (i.succAbove k))) k =
        ∑ j : Fin 8, m₀ j := by
      have h1 := Fin.sum_univ_succAbove (fun j : Fin 8 => m₀ j) i
      change ∑ k : Fin 7, m₀ (i.succAbove k) = ∑ j : Fin 8, m₀ j
      rw [h1, hm0i, zero_add]
    rw [hsum]; exact hdegP m₀ hm0s
  · intro y; dsimp only [P7]; rw [eval_bind1_d8]
    have harg : (fun j : Fin 8 => MvPolynomial.eval (fun k => boolToReal (y k)) (sub j)) =
        fun j : Fin 8 => boolToReal ((Fin.insertNth i false y : Fin 8 → Bool) j) := by
      funext j
      by_cases hji : j = i
      · subst hji; dsimp only [sub]; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, map_zero]; rfl
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        dsimp only [sub]; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, MvPolynomial.eval_X]
    rw [harg, hrepP]

/-! ### Part 2: Solver-Free `M4` Exclusion of `U` (`no_deg4_dim8_u_slice_raw`) -/

/-- **Solver-Free `M4` Nonexistence of Slice `U` (`S_1 = 8, S_4 = 1`)**:
No degree-`≤ 4` Boolean function `g : {0,1}^8 → {0,1}` satisfies `S_1(g) = 8` and `S_4(g) = 1`.
In particular, the unified `D = 8` slice `U = (1, 8, 16, 9, 1, 10, 14, 5, 0)` cannot be realized
by any real polynomial of degree `≤ 4`. -/
theorem no_deg4_dim8_u_slice_raw :
    ∀ (g : BooleanFun 8) (P : MvPolynomial (Fin 8) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 8, m i) ≤ 4) →
      (∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if g x then 1 else 0) →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ g x = true)).card = 8 →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 4 ∧ g x = true)).card = 1 →
      False := by
  intro g P hdegP hrepP hS1 hS4
  have hrep_b : ∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (g x) := by
    intro x; simpa [boolToReal] using hrepP x
  -- Extract the unique weight-4 `1`-input `x*` and a coordinate `i ∈ supportOf x*`
  obtain ⟨xstar, hxstar⟩ := Finset.card_eq_one.mp hS4
  have hxstar_mem : xstar ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 4 ∧ g x = true) := by
    have : xstar ∈ ({xstar} : Finset (Fin 8 → Bool)) := Finset.mem_singleton_self xstar
    rwa [← hxstar] at this
  have hxstar_card : (supportOf xstar).card = 4 := (Finset.mem_filter.mp hxstar_mem).2.1
  have hxstar_pos : (supportOf xstar).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi_supp⟩ := hxstar_pos
  have hxstar_i : xstar i = true := (Finset.mem_filter.mp hi_supp).2
  -- Restrict `g` to `x_i = false` and complement: `f7(y) := !(g (Fin.insertNth i false y))`
  obtain ⟨P7, hdegP7, hrepP7⟩ := restrict_zero_deg4_dim8 g P hdegP hrep_b i
  let f7 : BooleanFun 7 := fun y => !(g (Fin.insertNth i false y))
  let Q7 : MvPolynomial (Fin 7) ℝ := 1 - P7
  have hdegQ7 : ∀ m ∈ Q7.support, (∑ k : Fin 7, m k) ≤ 4 := by
    intro m hm
    have hsub : Q7 = 1 + MvPolynomial.C (-1 : ℝ) * P7 := by dsimp only [Q7]; rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
    rw [hsub] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · have hm0 : m = 0 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp h1) (by rw [← MvPolynomial.C_1, MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
      subst hm0; simp
    · have hne : (MvPolynomial.C (-1 : ℝ) * P7).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp h2
      rw [MvPolynomial.coeff_C_mul] at hne
      exact hdegP7 m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  have hrepQ7 : ∀ y : Fin 7 → Bool, MvPolynomial.eval (fun k => boolToReal (y k)) Q7 = boolToReal (f7 y) := by
    intro y; dsimp only [Q7, f7]; rw [map_sub, map_one, hrepP7 y]
    cases g (Fin.insertNth i false y) <;> simp [boolToReal]
  -- All weight-1 inputs of `g` are true (since `S_1(g) = 8 = C(8,1)`), so `S_1(f7) = 0`
  have hg_w1 : ∀ x : Fin 8 → Bool, (supportOf x).card = 1 → g x = true := by
    intro x hx
    have hsub : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ g x = true) ⊆
        Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1) :=
      fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.1⟩
    have hcard_eq : (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ g x = true)).card =
        (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1)).card := by
      rw [card_layer_d8 8 1]; change _ = Nat.choose 8 1; norm_num [Nat.choose]; exact hS1
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ g x = true) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    exact (Finset.mem_filter.mp hmem).2.2
  have hf7_S1 : sliceS7 f7 1 = 0 := by
    unfold sliceS7
    have hemp : Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 1 ∧ f7 y = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro y _ ⟨hy1, hyf⟩
      have hx1 : (supportOf (Fin.insertNth i false y)).card = 1 := by rw [card_supportOf_insertNth_false, hy1]
      have hgt := hg_w1 (Fin.insertNth i false y) hx1
      dsimp only [f7] at hyf; rw [hgt] at hyf; exact Bool.noConfusion hyf
    rw [hemp]; simp
  -- Every weight-4 input of `f7` has `x_i = false ≠ true = xstar i`, hence `g = false`, `f7 = true`, so `S_4(f7) = 35`
  have hf7_S4 : sliceS7 f7 4 = 35 := by
    unfold sliceS7
    have heq : Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 4 ∧ f7 y = true) =
        Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 4) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hy4; dsimp only [f7]
      have hgf : g (Fin.insertNth i false y) = false := by
        cases hval : g (Fin.insertNth i false y)
        · rfl
        · exfalso
          have hmem : Fin.insertNth i false y ∈ Finset.univ.filter (fun x : Fin 8 → Bool =>
              (Finset.univ.filter (fun j : Fin 8 => x j = true)).card = 4 ∧ g x = true) := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, hval⟩
            change (supportOf (Fin.insertNth i false y)).card = 4
            rw [card_supportOf_insertNth_false, hy4]
          rw [hxstar, Finset.mem_singleton] at hmem
          have hi_eq := congrFun hmem i
          rw [Fin.insertNth_apply_same, hxstar_i] at hi_eq
          exact Bool.noConfusion hi_eq
      rw [hgf]; rfl
    rw [heq, card_layer_d8 7 4]; norm_num [Nat.choose]
  have hf7_S7_bounds : 0 ≤ sliceS7 f7 7 ∧ sliceS7 f7 7 ≤ 1 := by
    unfold sliceS7; constructor
    · exact Nat.cast_nonneg _
    · exact_mod_cast (calc (Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 7 ∧ f7 y = true)).card
          ≤ (Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 7)).card :=
            Finset.card_le_card (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩)
        _ = Nat.choose 7 7 := card_layer_d8 7 7
        _ = 1 := by decide)
  have hid := (sliceS7_deg4_identities f7 Q7 hdegQ7 hrepQ7).1
  -- `S_7 = 15 S_0 + 6 S_2 - 3 S_3 + 35 ≡ 2 (mod 3)`, contradicting `0 ≤ S_7 ≤ 1`!
  omega

/-! ### Part 3: Solver-Free `M4` Exclusion of `P1` (`no_deg4_dim8_p1_slice_raw`) -/

/-- **Solver-Free `M4` Nonexistence of Slice `P1` (`S_0 = 0, S_1 = 8, S_2 = 28, S_5 ∈ {1, 2}`)**:
No degree-`≤ 4` Boolean function `g : {0,1}^8 → {0,1}` satisfies `g(0) = false`, `S_1(g) = 8`,
`S_2(g) = 28`, and `1 ≤ S_5(g) ≤ 2` (in particular excluding `P1 = (0, 8, 28, 33, 13, 2, 6, 5, 1)`). -/
theorem no_deg4_dim8_p1_slice_raw :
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
  intro g P hdegP hrepP h0 hS1 hS2 hS5_lo hS5_hi
  have hrep_b : ∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (g x) := by
    intro x; simpa [boolToReal] using hrepP x
  have hg_w1 : ∀ x : Fin 8 → Bool, (supportOf x).card = 1 → g x = true := by
    intro x hx
    have hsub : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ g x = true) ⊆
        Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1) :=
      fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.1⟩
    have hcard_eq : (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ g x = true)).card =
        (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1)).card := by
      rw [card_layer_d8 8 1]; change _ = Nat.choose 8 1; norm_num [Nat.choose]; exact hS1
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ g x = true) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    exact (Finset.mem_filter.mp hmem).2.2
  have hg_w2 : ∀ x : Fin 8 → Bool, (supportOf x).card = 2 → g x = true := by
    intro x hx
    have hsub : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 2 ∧ g x = true) ⊆
        Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 2) :=
      fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.1⟩
    have hcard_eq : (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 2 ∧ g x = true)).card =
        (Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 2)).card := by
      rw [card_layer_d8 8 2]; change _ = Nat.choose 8 2; norm_num [Nat.choose]; exact hS2
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : x ∈ Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 2 ∧ g x = true) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    exact (Finset.mem_filter.mp hmem).2.2
  -- Show that for EVERY coordinate `i : Fin 8`, the 7-subcube `x_i = false` has ZERO weight-5 `1`-inputs!
  have hzero_slice : ∀ i : Fin 8,
      (Finset.univ.filter (fun y : Fin 7 → Bool =>
        (supportOf y).card = 5 ∧ g (Fin.insertNth i false y) = true)).card = 0 := by
    intro i
    obtain ⟨P7, hdegP7, hrepP7⟩ := restrict_zero_deg4_dim8 g P hdegP hrep_b i
    let gi : BooleanFun 7 := fun y => g (Fin.insertNth i false y)
    have hgi_S0 : sliceS7 gi 0 = 0 := by
      unfold sliceS7
      have hemp : Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 0 ∧ gi y = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro y _ ⟨hy0, hyg⟩
        have hyf : y = fun _ => false := by
          funext k; cases hk : y k
          · rfl
          · exfalso; have : k ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
            rw [Finset.card_eq_zero.mp hy0] at this; simp at this
        have hxf : Fin.insertNth i false y = fun _ => false := by
          subst hyf; funext j
          by_cases hji : j = i
          · rw [hji, Fin.insertNth_apply_same]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
            rw [Fin.insertNth_apply_succAbove]
        dsimp only [gi] at hyg; rw [hxf, h0] at hyg; exact Bool.noConfusion hyg
      rw [hemp]; simp
    have hgi_S1 : sliceS7 gi 1 = 7 := by
      unfold sliceS7
      have heq : Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 1 ∧ gi y = true) =
          Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 1) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hy1; exact hg_w1 _ (by rw [card_supportOf_insertNth_false, hy1])
      rw [heq, card_layer_d8 7 1]; norm_num [Nat.choose]
    have hgi_S2 : sliceS7 gi 2 = 21 := by
      unfold sliceS7
      have heq : Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 2 ∧ gi y = true) =
          Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 2) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hy2; exact hg_w2 _ (by rw [card_supportOf_insertNth_false, hy2])
      rw [heq, card_layer_d8 7 2]; norm_num [Nat.choose]
    have hgi_S5_le : sliceS7 gi 5 ≤ 2 := by
      unfold sliceS7
      have hcard_le : (Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 5 ∧ gi y = true)).card ≤
          (Finset.univ.filter (fun x : Fin 8 → Bool =>
            (Finset.univ.filter (fun j : Fin 8 => x j = true)).card = 5 ∧ g x = true)).card := by
        refine Finset.card_le_card_of_injOn (fun y => Fin.insertNth i false y) ?_ ?_
        · intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨hy5, hyg⟩
          rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, hyg⟩
          change (supportOf (Fin.insertNth i false y)).card = 5
          rw [card_supportOf_insertNth_false, hy5]
        · intro y₁ _ y₂ _ hEq; funext k
          have h' := congrFun hEq (i.succAbove k)
          dsimp only at h'
          rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at h'
      omega
    have hgi_S5_nn : 0 ≤ sliceS7 gi 5 := Nat.cast_nonneg _
    have hid := (sliceS7_deg4_identities gi P7 hdegP7 hrepP7).2
    -- `S_5(gi) = 105 - 6 S_3 + 3 S_4 ≡ 0 (mod 3)` and `0 ≤ S_5(gi) ≤ 2` ⇒ `S_5(gi) = 0`!
    have h0' : sliceS7 gi 5 = 0 := by omega
    unfold sliceS7 at h0'; exact_mod_cast h0'
  -- Pick any weight-5 `1`-input `x` (exists since `S_5(g) ≥ 1`); since `|supp(x)| = 5 < 8`, some `x i = false`!
  have hne : (Finset.univ.filter (fun x : Fin 8 → Bool =>
      (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 5 ∧ g x = true)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  rcases (Finset.mem_filter.mp hx).2 with ⟨hx5, hxg⟩
  have hlt : (supportOf x).card < (Finset.univ : Finset (Fin 8)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; change (Finset.univ.filter (fun i : Fin 8 => x i = true)).card < 8; omega
  obtain ⟨i, _, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hxi : x i = false := by
    cases hval : x i
    · rfl
    · exfalso; exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hval⟩)
  let y : Fin 7 → Bool := fun k => x (i.succAbove k)
  have hins : Fin.insertNth i false y = x := by
    funext j
    by_cases hji : j = i
    · subst hji; rw [Fin.insertNth_apply_same, hxi]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      rw [Fin.insertNth_apply_succAbove]
  have hy5 : (supportOf y).card = 5 := by
    have := card_supportOf_insertNth_false i y; rw [hins] at this; change (supportOf x).card = (supportOf y).card at this
    have : (supportOf x).card = 5 := hx5
    omega
  have hy_mem : y ∈ Finset.univ.filter (fun y : Fin 7 → Bool =>
      (supportOf y).card = 5 ∧ g (Fin.insertNth i false y) = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy5, by rw [hins]; exact hxg⟩
  have hpos : 0 < (Finset.univ.filter (fun y : Fin 7 → Bool =>
      (supportOf y).card = 5 ∧ g (Fin.insertNth i false y) = true)).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hz := hzero_slice i
  omega

/-! ### Part 4: Quadratic `M_3` Identity & `P2 / P3 ⇒ U` Slice Forcing -/

/-- All `M_4 = -14` slice bounds follow in one `omega` call from `ValidSlice8`. -/
private lemma validSlice8_m4_neg14_bounds (m0 m1 m2 m3 : ℤ)
    (hv : ValidSlice8 m0 m1 m2 m3 (-14)) :
    (20 ≤ m3 ∧ m3 ≤ 36) ∧
    (m0 = 1 → m3 ≤ 25) ∧
    (m0 = 1 → m3 = 25 → m1 = 0 ∧ m2 = -12) ∧
    (m3 = 20 → m0 = 1 ∧ m1 = -2 ∧ m2 = -5) := by
  unfold ValidSlice8 at hv
  have hm0 : m0 = 0 ∨ m0 = 1 := by omega
  rcases hm0 with rfl | rfl
  · have hm1 : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 ∨ m1 = 8 := by omega
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨⟨by omega, by omega⟩, fun h => by omega, fun h _ => by omega, fun _ => by omega⟩
  · have hm1 : m1 = -8 ∨ m1 = -7 ∨ m1 = -6 ∨ m1 = -5 ∨ m1 = -4 ∨ m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 := by omega
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨⟨by omega, by omega⟩,
        fun _ => by
          by_contra hgt
          have hm3c : m3 = 26 ∨ m3 = 27 ∨ m3 = 28 ∨ m3 = 29 ∨ m3 = 30 ∨ m3 = 31 ∨ m3 = 32 ∨ m3 = 33 ∨ m3 = 34 ∨ m3 = 35 ∨ m3 = 36 := by omega
          rcases hm3c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega,
        fun _ _ => ⟨by omega, by omega⟩, fun _ => ⟨rfl, by omega, by omega⟩⟩

/-- Exact quadratic `M_3` identity on the 5-cube of light variables (`K_3^5 + 2 K_4^5 + 4 K_5^5`):
`6 * M_3(0) - 3 * ∑_{|y|=1} M_3(y) + ∑_{|y|=2} M_3(y) - M_3(1^5) = 0`. -/
private lemma light_quadratic_M3_identity
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y)) :
    6 * sliceM8 (fun x => F x (fun _ => false)) 3 -
      3 * (∑ y ∈ layer5 1, sliceM8 (fun x => F x y) 3) +
      (∑ y ∈ layer5 2, sliceM8 (fun x => F x y) 3) -
      sliceM8 (fun x => F x (fun _ => true)) 3 = 0 := by
  have h3 := sliceM8_walsh_vanish F P hwdeg hrep 3 3 (by omega)
  have h4 := sliceM8_walsh_vanish F P hwdeg hrep 3 4 (by omega)
  have h5 := sliceM8_walsh_vanish F P hwdeg hrep 3 5 (by omega)
  rw [sum_kraw5_layers] at h3 h4 h5
  have hL5 : layer5 5 = {fun _ => true} := by
    ext y; unfold layer5
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy; funext j
      have hsub : supportOf y = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      have : j ∈ supportOf y := by rw [hsub]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp this).2
    · intro hy; subst hy
      have : supportOf (fun _ : Fin 5 => true) = Finset.univ := by ext j; simp [supportOf]
      rw [this, Finset.card_univ, Fintype.card_fin]
  rw [hL5, Finset.sum_singleton] at h3 h4 h5
  have hk30 : krawSumD8 5 0 3 = 10 := by decide
  have hk31 : krawSumD8 5 1 3 = -2 := by decide
  have hk32 : krawSumD8 5 2 3 = -2 := by decide
  have hk33 : krawSumD8 5 3 3 = 2 := by decide
  have hk34 : krawSumD8 5 4 3 = 2 := by decide
  have hk35 : krawSumD8 5 5 3 = -10 := by decide
  have hk40 : krawSumD8 5 0 4 = 5 := by decide
  have hk41 : krawSumD8 5 1 4 = -3 := by decide
  have hk42 : krawSumD8 5 2 4 = 1 := by decide
  have hk43 : krawSumD8 5 3 4 = 1 := by decide
  have hk44 : krawSumD8 5 4 4 = -3 := by decide
  have hk45 : krawSumD8 5 5 4 = 5 := by decide
  have hk50 : krawSumD8 5 0 5 = 1 := by decide
  have hk51 : krawSumD8 5 1 5 = -1 := by decide
  have hk52 : krawSumD8 5 2 5 = 1 := by decide
  have hk53 : krawSumD8 5 3 5 = -1 := by decide
  have hk54 : krawSumD8 5 4 5 = 1 := by decide
  have hk55 : krawSumD8 5 5 5 = -1 := by decide
  rw [hk30, hk31, hk32, hk33, hk34, hk35] at h3
  rw [hk40, hk41, hk42, hk43, hk44, hk45] at h4
  rw [hk50, hk51, hk52, hk53, hk54, hk55] at h5
  linarith

/-- Extracting a degree-`≤ 4` polynomial on `Fin 8` for a fixed light slice `y : Fin 5 → Bool`. -/
private lemma slice_poly_from_d8
    (F : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool)
    (P : MvPolynomial (Fin 8 ⊕ Fin 5) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 8, 2 * m (Sum.inl i)) + (∑ j : Fin 5, m (Sum.inr j)) ≤ 8)
    (hrep : ∀ (x : Fin 8 → Bool) (y : Fin 5 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (y : Fin 5 → Bool) :
    ∃ Py : MvPolynomial (Fin 8) ℝ,
      (∀ m ∈ Py.support, (∑ i : Fin 8, m i) ≤ 4) ∧
      (∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) Py = if F x y then 1 else 0) := by
  let subY : (Fin 8 ⊕ Fin 5) → MvPolynomial (Fin 8) ℝ :=
    Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (boolToReal (y j)))
  let Py : MvPolynomial (Fin 8) ℝ := MvPolynomial.bind₁ subY P
  refine ⟨Py, ?_, ?_⟩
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
        symm; refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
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
    have harg : (fun v => MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) (subY v)) =
        Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) := by
      funext v; cases v with
      | inl i => simp [subY, boolToReal]
      | inr j => simp [subY]
    rw [harg, hrep x y]; cases F x y <;> simp [boolToReal]

/-- **Unified `P2 / P3 ⇒ U` Forcing Theorem**:
In any `D = 8, w = (2^8, 1^5)` normalized, origin-sensitive Boolean function whose base slice `F_0`
has profile `P2` (`S_2 = 28, S_3 = 34, S_4 = 16`) or `P3` (`S_2 = 28, S_3 = 35, S_4 = 21`),
at least 3 unit light slices (and all 5 in `P3`) realize the unified slice `U` (`S_1 = 8, S_4 = 1`). -/
theorem d8_2x8_1x5_p2_p3_forces_u_slice_raw :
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
  intro F P hwdeg hrep h0 h1
  dsimp only
  intro hS2 hP23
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
  let F0 : BooleanFun 8 := fun x => F85 x (fun _ => false)
  have hS_eq : ∀ k : ℕ, sliceS8 F0 k =
      ((Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = k ∧
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) = true)).card : ℤ) := by
    intro k; unfold sliceS8; congr 1; congr 1; ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, supportOf, F0, F85]
    apply and_congr_right; intro _
    have : F (fun i => Sum.elim x (fun _ => false) (fin13Equiv85 i)) =
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) := by
      apply congrArg F; funext r; dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs <;> rfl
    rw [this]
  obtain ⟨P0, hdegP0, hrepP0⟩ := slice_poly_from_d8 F85 P85 hwP85 hrepP85 (fun _ => false)
  have hdeg4_0 : ∀ U : Finset (Fin 8), 4 < U.card → mobiusCoeff F0 U = 0 := by
    intro U hU
    refine mobiusCoeff_eq_zero_of_wdeg_gt (D := 4) (fun _ => 1) F0 P0 ?_ (fun x => by simpa [boolToReal] using hrepP0 x) ?_
    · intro m hm; simpa using hdegP0 m hm
    · simpa using hU
  have hSk0 := sliceS8_eq_sum_sliceM8 F0 hdeg4_0
  have hs0 := hSk0 0; have hs1 := hSk0 1; have hs2 := hSk0 2; have hs3 := hSk0 3; have hs4 := hSk0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at hs0 hs1 hs2 hs3 hs4
  norm_num at hs0 hs1 hs2 hs3 hs4
  have hS0_0 : sliceS8 F0 0 = 0 := by
    unfold sliceS8
    have hemp : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 0 ∧ F0 x = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x _ ⟨hx0, hxf⟩
      have hxe : x = fun _ => false := by
        funext i; cases h : x i
        · rfl
        · exfalso; have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          rw [Finset.card_eq_zero.mp hx0] at this; simp at this
      subst hxe; dsimp only [F0] at hxf; rw [h0'] at hxf; exact Bool.noConfusion hxf
    rw [hemp]; simp
  have hS1_0 : sliceS8 F0 1 = 8 := by
    unfold sliceS8
    have heq : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ F0 x = true) =
        Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hx1; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx1
      have hxe : x = fun a => decide (a = i) := by
        funext a; have : a ∈ ({i} : Finset (Fin 8)) ↔ x a = true := by rw [← hi]; simp [supportOf]
        simp only [Finset.mem_singleton] at this; cases hxa : x a <;> simp_all
      rw [hxe]; exact h1h' i
    rw [heq, card_layer_d8 8 1]; norm_num [Nat.choose]
  have hS2_0 : sliceS8 F0 2 = 28 := by rw [hS_eq 2]; exact_mod_cast hS2
  have hM3_0_ge : 34 ≤ sliceM8 F0 3 ∧ sliceM8 F0 4 = -14 := by
    rcases hP23 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hS3 : sliceS8 F0 3 = 34 := by rw [hS_eq 3]; exact_mod_cast h3
      have hS4 : sliceS8 F0 4 = 16 := by rw [hS_eq 4]; exact_mod_cast h4
      omega
    · have hS3 : sliceS8 F0 3 = 35 := by rw [hS_eq 3]; exact_mod_cast h3
      have hS4 : sliceS8 F0 4 = 21 := by rw [hS_eq 4]; exact_mod_cast h4
      omega
  have hM4_all : ∀ y : Fin 5 → Bool, sliceM8 (fun x => F85 x y) 4 = -14 := by
    intro y; rw [sliceM8_m4_const F85 P85 hwP85 hrepP85 y]; exact hM3_0_ge.2
  -- Quadratic identity + `ValidSlice8` bounds force `∑_{y ∈ layer5 1} M_3(y) ≥ 123`!
  have hquad := light_quadratic_M3_identity F85 P85 hwP85 hrepP85
  have hM3_top : sliceM8 (fun x => F85 x (fun _ => true)) 3 ≤ 36 := by
    have hv := slice8_valid_from_d8 F85 P85 hwP85 hrepP85 (fun _ => true)
    rw [hM4_all] at hv
    exact (validSlice8_m4_neg14_bounds _ _ _ _ hv).1.2
  have hM3_l2 : (200 : ℤ) ≤ ∑ y ∈ layer5 2, sliceM8 (fun x => F85 x y) 3 := by
    calc (200 : ℤ) = ∑ _y ∈ layer5 2, (20 : ℤ) := by rw [Finset.sum_const, card_layer5_2]; norm_num
      _ ≤ ∑ y ∈ layer5 2, sliceM8 (fun x => F85 x y) 3 := by
        apply Finset.sum_le_sum; intro y _
        have hv := slice8_valid_from_d8 F85 P85 hwP85 hrepP85 y
        rw [hM4_all] at hv
        exact (validSlice8_m4_neg14_bounds _ _ _ _ hv).1.1
  have hsum1_ge : (123 : ℤ) ≤ ∑ y ∈ layer5 1, sliceM8 (fun x => F85 x y) 3 := by linarith
  -- Since `|layer5 1| = 5` and every `y ∈ layer5 1` has `M_3(y) ≤ 25`, some `y ∈ layer5 1` has `M_3(y) = 25`!
  have hex_y : ∃ y ∈ layer5 1, sliceM8 (fun x => F85 x y) 3 = 25 := by
    by_contra hno; push_neg at hno
    have hsum_le : ∑ y ∈ layer5 1, sliceM8 (fun x => F85 x y) 3 ≤ 120 := by
      calc ∑ y ∈ layer5 1, sliceM8 (fun x => F85 x y) 3
          ≤ ∑ _y ∈ layer5 1, (24 : ℤ) := by
            apply Finset.sum_le_sum; intro y hy
            have hv := slice8_valid_from_d8 F85 P85 hwP85 hrepP85 y
            rw [hM4_all] at hv
            have hm0 := sliceM8_m0_layer1 F85 h1l' y hy
            have hle25 := (validSlice8_m4_neg14_bounds _ _ _ _ hv).2.1 hm0
            have hne25 := hno y hy
            omega
        _ = 120 := by rw [Finset.sum_const, card_layer5_1]; norm_num
    omega
  obtain ⟨y, hy1, hM3_25⟩ := hex_y
  have hv_y := slice8_valid_from_d8 F85 P85 hwP85 hrepP85 y
  rw [hM4_all] at hv_y
  have hm0_y := sliceM8_m0_layer1 F85 h1l' y hy1
  obtain ⟨hm1_y, hm2_y⟩ := (validSlice8_m4_neg14_bounds _ _ _ _ hv_y).2.2.1 hm0_y hM3_25
  -- Extract `j : Fin 5` with `y = e_j` and verify `S_1(F_j) = 8`, `S_4(F_j) = 1`!
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy1).2
  have hyeq : y = fun b => decide (b = j) := by
    funext b; have hmem : b ∈ ({j} : Finset (Fin 5)) ↔ y b = true := by rw [← hj]; simp [supportOf]
    rw [Finset.mem_singleton] at hmem
    cases hyb : y b
    · have hne : b ≠ j := fun h => by have := hmem.mp h; rw [hyb] at this; exact Bool.noConfusion this
      exact (decide_eq_false hne).symm
    · exact (decide_eq_true (hmem.mpr hyb)).symm
  obtain ⟨Py, hdegPy, hrepPy⟩ := slice_poly_from_d8 F85 P85 hwP85 hrepP85 y
  have hdeg4_y : ∀ U : Finset (Fin 8), 4 < U.card → mobiusCoeff (fun x => F85 x y) U = 0 := by
    intro U hU
    refine mobiusCoeff_eq_zero_of_wdeg_gt (D := 4) (fun _ => 1) (fun x => F85 x y) Py ?_
      (fun x => by simpa [boolToReal] using hrepPy x) ?_
    · intro m hm; simpa using hdegPy m hm
    · simpa using hU
  have hSky := sliceS8_eq_sum_sliceM8 (fun x => F85 x y) hdeg4_y
  have hyS1 := hSky 1; have hyS4 := hSky 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at hyS1 hyS4
  norm_num at hyS1 hyS4
  have hS1_eq : sliceS8 (fun x => F85 x y) 1 = 8 := by linarith [hm0_y, hm1_y]
  have hS4_eq : sliceS8 (fun x => F85 x y) 4 = 1 := by linarith [hm0_y, hm1_y, hm2_y, hM3_25, hM4_all y]
  refine ⟨j, ?_, ?_⟩
  · have hfe : ∀ x : Fin 8 → Bool, F85 x y =
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val)) := by
      intro x; dsimp only [F85]; rw [hyeq]; apply congrArg F; funext r
      dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hr
      · rfl
      · simp [Fin.ext_iff]
    unfold sliceS8 at hS1_eq
    have heqf : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1 ∧ F85 x y = true) =
        Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val)) = true) := by
      ext x; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, supportOf, hfe x]
    rw [heqf] at hS1_eq; exact_mod_cast hS1_eq
  · have hfe : ∀ x : Fin 8 → Bool, F85 x y =
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val)) := by
      intro x; dsimp only [F85]; rw [hyeq]; apply congrArg F; funext r
      dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hr
      · rfl
      · simp [Fin.ext_iff]
    unfold sliceS8 at hS4_eq
    have heqf : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 4 ∧ F85 x y = true) =
        Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 4 ∧
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val)) = true) := by
      ext x; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, supportOf, hfe x]
    rw [heqf] at hS4_eq; exact_mod_cast hS4_eq

/-! ### Part 5: End-to-End `M4` Closure Theorem for `D = 8, w = (2^8, 1^k)` (`∀ k ≥ 5`) -/

/-- **End-to-End `M4` No-Go Theorem for `D = 8, w = (2^8, 1^5)`**:
No normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` admits a real
multivariate polynomial representation of weighted degree `≤ 8` under weights `w = (2^8, 1^5)`. -/
theorem weighted_d8_no_2_8_1_5_poly_raw :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      False := by
  intro F P hwdeg hrep h0 h1
  have hred := d8_2x8_1x5_three_profile_reduction_raw F P hwdeg hrep h0 h1
  dsimp only at hred
  rcases hred with ⟨hS2, hcases⟩
  let F85 : (Fin 8 → Bool) → (Fin 5 → Bool) → Bool :=
    fun x y => F (fun i => Sum.elim x y (fin13Equiv85 i))
  obtain ⟨P85, hwP85, hrepP85⟩ := split_d8_poly F P hwdeg hrep
  rcases hcases with ⟨hS3, hS4⟩ | ⟨hS3, hS4⟩ | ⟨hS3, hS4, _⟩
  · -- Case P1: `S_2 = 28, S_3 = 33, S_4 = 13` ⇒ `S_5(F_0) = 2` ⇒ contradiction by `no_deg4_dim8_p1_slice_raw`!
    let F0 : BooleanFun 8 := fun x => F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false)
    have hF0_eq : (fun x => F85 x (fun _ => false)) = F0 := by
      funext x; dsimp only [F85, F0]; apply congrArg F; funext r
      dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs <;> rfl
    obtain ⟨P0, hdegP0, hrepP0⟩ := slice_poly_from_d8 F85 P85 hwP85 hrepP85 (fun _ => false)
    have hrepP0' : ∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P0 = if F0 x then 1 else 0 := by
      intro x; rw [← hF0_eq]; exact hrepP0 x
    have hF0_0 : F0 (fun _ => false) = false := by
      dsimp only [F0]; have : (fun r : Fin 13 => if h : r.val < 8 then false else false) = fun _ => false := by
        funext r; split_ifs <;> rfl
      rw [this]; exact h0
    have hF0_S1 : (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ F0 x = true)).card = 8 := by
      have heq : Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ F0 x = true) =
          Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 1) := by
        ext x; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, supportOf, and_iff_left_iff_imp]
        intro hx1; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx1
        have hxe : x = fun a => decide (a = i) := by
          funext a; have : a ∈ ({i} : Finset (Fin 8)) ↔ x a = true := by rw [← hi]; simp [supportOf]
          simp only [Finset.mem_singleton] at this; cases hxa : x a <;> simp_all
        rw [hxe]; dsimp only [F0]
        have : (fun r : Fin 13 => if h : r.val < 8 then decide ((⟨r.val, h⟩ : Fin 8) = i) else false) =
            fun r : Fin 13 => decide (r = ⟨i.val, by omega⟩) := by
          funext r; split_ifs with hr <;> simp [Fin.ext_iff]; omega
        rw [this]; exact h1 ⟨i.val, by omega⟩
      rw [heq, card_layer_d8 8 1]; norm_num [Nat.choose]
    have hdeg4_0 : ∀ U : Finset (Fin 8), 4 < U.card → mobiusCoeff F0 U = 0 := by
      intro U hU
      refine mobiusCoeff_eq_zero_of_wdeg_gt (D := 4) (fun _ => 1) F0 P0 ?_
        (fun x => by simpa [boolToReal] using hrepP0' x) ?_
      · intro m hm; simpa using hdegP0 m hm
      · simpa using hU
    have hSk := sliceS8_eq_sum_sliceM8 F0 hdeg4_0
    have hs0 := hSk 0; have hs1 := hSk 1; have hs2 := hSk 2
    have hs3 := hSk 3; have hs4 := hSk 4; have hs5 := hSk 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at hs0 hs1 hs2 hs3 hs4 hs5
    norm_num at hs0 hs1 hs2 hs3 hs4 hs5
    have hS0_0 : sliceS8 F0 0 = 0 := by
      unfold sliceS8
      have hemp : Finset.univ.filter (fun x : Fin 8 → Bool => (supportOf x).card = 0 ∧ F0 x = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x _ ⟨hx0, hxf⟩
        have hxe : x = fun _ => false := by
          funext i; cases h : x i
          · rfl
          · exfalso; have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
            rw [Finset.card_eq_zero.mp hx0] at this; simp at this
        subst hxe; rw [hF0_0] at hxf; exact Bool.noConfusion hxf
      rw [hemp]; simp
    have hS1_z : sliceS8 F0 1 = 8 := by unfold sliceS8; exact_mod_cast hF0_S1
    have hS2_z : sliceS8 F0 2 = 28 := by unfold sliceS8; exact_mod_cast hS2
    have hS3_z : sliceS8 F0 3 = 33 := by unfold sliceS8; exact_mod_cast hS3
    have hS4_z : sliceS8 F0 4 = 13 := by unfold sliceS8; exact_mod_cast hS4
    have hS5_z : sliceS8 F0 5 = 2 := by omega
    have hS5_nat : (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 5 ∧ F0 x = true)).card = 2 := by
      unfold sliceS8 at hS5_z; exact_mod_cast hS5_z
    exact no_deg4_dim8_p1_slice_raw F0 P0 hdegP0 hrepP0' hF0_0 hF0_S1 hS2 (by omega) (by omega)
  · -- Case P2: `P2 ⇒ ∃ unit slice U` ⇒ contradiction by `no_deg4_dim8_u_slice_raw`!
    obtain ⟨j, hU1, hU4⟩ := d8_2x8_1x5_p2_p3_forces_u_slice_raw F P hwdeg hrep h0 h1 hS2 (Or.inl ⟨hS3, hS4⟩)
    let y : Fin 5 → Bool := fun b => decide (b = j)
    obtain ⟨Py, hdegPy, hrepPy⟩ := slice_poly_from_d8 F85 P85 hwP85 hrepP85 y
    have hfe : ∀ x : Fin 8 → Bool, F85 x y =
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val)) := by
      intro x; dsimp only [F85, y]; apply congrArg F; funext r
      dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hr
      · rfl
      · simp [Fin.ext_iff]
    exact no_deg4_dim8_u_slice_raw _ Py hdegPy (fun x => by rw [← hfe x]; exact hrepPy x) hU1 hU4
  · -- Case P3: `P3 ⇒ ∃ unit slice U` ⇒ contradiction by `no_deg4_dim8_u_slice_raw`!
    obtain ⟨j, hU1, hU4⟩ := d8_2x8_1x5_p2_p3_forces_u_slice_raw F P hwdeg hrep h0 h1 hS2 (Or.inr ⟨hS3, hS4⟩)
    let y : Fin 5 → Bool := fun b => decide (b = j)
    obtain ⟨Py, hdegPy, hrepPy⟩ := slice_poly_from_d8 F85 P85 hwP85 hrepP85 y
    have hfe : ∀ x : Fin 8 → Bool, F85 x y =
        F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val)) := by
      intro x; dsimp only [F85, y]; apply congrArg F; funext r
      dsimp only [fin13Equiv85, Equiv.coe_fn_mk]; split_ifs with hr
      · rfl
      · simp [Fin.ext_iff]
    exact no_deg4_dim8_u_slice_raw _ Py hdegPy (fun x => by rw [← hfe x]; exact hrepPy x) hU1 hU4

/-- **End-to-End `M4` Closure Theorem for `D = 8, w = (2^8, 1^k)` (`∀ k ≥ 5`)**:
For EVERY `k ≥ 5` (including both `k = 5` and `k = 6`), NO normalized, origin-sensitive Boolean
function `F : {0,1}^{8+k} → {0,1}` admits a real multivariate polynomial representation of
weighted degree `≤ 8` under weights `(2^8, 1^k)`. Together with the Tier-5/6/8 `M4` theorems,
this closes the entire registered finite two-block weighted catalog at `M4` (without claiming
global optimality of Kushilevitz's `log_3 6` exponent over arbitrary degree/weight classes). -/
theorem weighted_d8_no_2_8_1_k_poly_raw :
    ∀ (k : ℕ), 5 ≤ k →
    ∀ (F : BooleanFun (8 + k)) (P : MvPolynomial (Fin (8 + k)) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin (8 + k), (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin (8 + k) → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin (8 + k), F (fun j => decide (j = i)) = true) →
      False := by
  intro k hk F P hwdeg hrep h0 h1
  let ext13 : (Fin 13 → Bool) → (Fin (8 + k) → Bool) :=
    fun x i => if hi : i.val < 13 then x ⟨i.val, hi⟩ else false
  let F13 : BooleanFun 13 := fun x => F (ext13 x)
  let sub13 : Fin (8 + k) → MvPolynomial (Fin 13) ℝ :=
    fun i => if hi : i.val < 13 then MvPolynomial.X ⟨i.val, hi⟩ else 0
  let P13 : MvPolynomial (Fin 13) ℝ := MvPolynomial.bind₁ sub13 P
  refine weighted_d8_no_2_8_1_5_poly_raw F13 P13 ?_ ?_ ?_ ?_
  · intro m hm
    have hP13_sum : P13 = ∑ m₀ ∈ P.support.filter (fun m₀ => ∀ i : Fin (8 + k), 13 ≤ i.val → m₀ i = 0),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin 13 => m₀ ⟨j.val, by omega⟩)) (P.coeff m₀) := by
      dsimp only [P13]; conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum]
      trans ∑ m₀ ∈ P.support.filter (fun m₀ => ∀ i : Fin (8 + k), 13 ≤ i.val → m₀ i = 0),
          MvPolynomial.bind₁ sub13 (MvPolynomial.monomial m₀ (P.coeff m₀))
      · symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun m₀ hm₀ hnot => ?_)
        have hex_tail : ∃ i : Fin (8 + k), 13 ≤ i.val ∧ m₀ i ≠ 0 := by
          by_contra hall; push_neg at hall
          exact hnot (Finset.mem_filter.mpr ⟨hm₀, hall⟩)
        obtain ⟨i, hi13, him0⟩ := hex_tail
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
        simp_rw [map_pow, MvPolynomial.bind₁_X_right]
        have hi_mem : i ∈ m₀.support := Finsupp.mem_support_iff.mpr him0
        have hzero : (sub13 i) ^ m₀ i = 0 := by
          dsimp only [sub13]; rw [dif_neg (by omega), zero_pow him0]
        rw [Finset.prod_eq_zero hi_mem hzero, mul_zero]
      · apply Finset.sum_congr rfl; intro m₀ hm₀
        have hm0_tail : ∀ i : Fin (8 + k), 13 ≤ i.val → m₀ i = 0 := (Finset.mem_filter.mp hm₀).2
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
        simp_rw [map_pow, MvPolynomial.bind₁_X_right]
        have hprod_all : ∏ v ∈ m₀.support, (sub13 v) ^ m₀ v = ∏ v : Fin (8 + k), (sub13 v) ^ m₀ v :=
          Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
        rw [hprod_all]
        have hsplit : ∏ v : Fin (8 + k), (sub13 v) ^ m₀ v =
            ∏ j : Fin 13, (MvPolynomial.X j : MvPolynomial (Fin 13) ℝ) ^ m₀ ⟨j.val, by omega⟩ := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin (8 + k) => v.val < 13)]
          have htail1 : ∏ v ∈ Finset.univ.filter (fun v : Fin (8 + k) => ¬ v.val < 13), (sub13 v) ^ m₀ v = 1 := by
            apply Finset.prod_eq_one; intro v hv
            have hge : 13 ≤ v.val := by have := (Finset.mem_filter.mp hv).2; omega
            rw [hm0_tail v hge, pow_zero]
          rw [htail1, mul_one]
          refine Finset.prod_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ _ v₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin 13 → ℕ) hEq)
          · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
          · intro v hv
            have hlt : v.val < 13 := (Finset.mem_filter.mp hv).2
            dsimp only [sub13]; rw [dif_pos hlt]
        rw [hsplit, MvPolynomial.monomial_eq, Finsupp.prod]
        congr 1; symm
        refine Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => ?_)
        have : (Finsupp.equivFunOnFinite.symm (fun j : Fin 13 => m₀ ⟨j.val, by omega⟩)) j = 0 :=
          Finsupp.notMem_support_iff.mp hj
        simpa using congrArg (fun e => (MvPolynomial.X j : MvPolynomial (Fin 13) ℝ) ^ e) this
    rw [hP13_sum] at hm
    have hex : ∃ m₀ ∈ P.support.filter (fun m₀ => ∀ i : Fin (8 + k), 13 ≤ i.val → m₀ i = 0),
        m = Finsupp.equivFunOnFinite.symm (fun j : Fin 13 => m₀ ⟨j.val, by omega⟩) := by
      classical
      by_contra hno; push_neg at hno
      have h0 : (∑ m₀ ∈ P.support.filter (fun m₀ => ∀ i : Fin (8 + k), 13 ≤ i.val → m₀ i = 0),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin 13 => m₀ ⟨j.val, by omega⟩)) (P.coeff m₀)).coeff m = 0 := by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero (fun m₀ hm₀ => by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm (hno m₀ hm₀))])
      exact (MvPolynomial.mem_support_iff.mp hm) h0
    obtain ⟨m₀, hm₀, rfl⟩ := hex
    have hm0s : m₀ ∈ P.support := (Finset.mem_filter.mp hm₀).1
    have hsum_le : ∑ j : Fin 13, (if j.val < 8 then 2 else 1) *
        (Finsupp.equivFunOnFinite.symm (fun j : Fin 13 => m₀ ⟨j.val, by omega⟩)) j ≤
        ∑ i : Fin (8 + k), (if i.val < 8 then 2 else 1) * m₀ i := by
      have h1 : ∑ j : Fin 13, (if j.val < 8 then 2 else 1) * m₀ ⟨j.val, by omega⟩ =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (8 + k) => i.val < 13), (if i.val < 8 then 2 else 1) * m₀ i := by
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin (8 + k) → ℕ) hEq)
        · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro _ _; rfl
      change ∑ j : Fin 13, (if j.val < 8 then 2 else 1) * m₀ ⟨j.val, by omega⟩ ≤ _
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hw := hwdeg m₀ hm0s; omega
  · intro x; dsimp only [P13, F13]; rw [eval_bind1_d8]
    have harg : (fun i : Fin (8 + k) => MvPolynomial.eval (fun j => if x j then (1 : ℝ) else 0) (sub13 i)) =
        fun i : Fin (8 + k) => if ext13 x i then (1 : ℝ) else 0 := by
      funext i; dsimp only [sub13, ext13]
      by_cases hi : i.val < 13
      · simp [hi]
      · simp [hi]
    rw [harg, hrep (ext13 x)]
  · dsimp only [F13, ext13]
    have : (fun i : Fin (8 + k) => if hi : i.val < 13 then false else false) = fun _ => false := by
      funext i; split_ifs <;> rfl
    rw [this]; exact h0
  · intro i; dsimp only [F13, ext13]
    have : (fun j : Fin (8 + k) => if hj : j.val < 13 then decide ((⟨j.val, hj⟩ : Fin 13) = i) else false) =
        fun j : Fin (8 + k) => decide (j = ⟨i.val, by omega⟩) := by
      funext j; split_ifs with hj <;> simp [Fin.ext_iff]; omega
    rw [this]; exact h1 ⟨i.val, by omega⟩

end DegreeSensitivity
