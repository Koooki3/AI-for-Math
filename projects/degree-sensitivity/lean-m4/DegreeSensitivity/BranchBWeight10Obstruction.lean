module

public import DegreeSensitivity.BranchBUniqueSpectrumAndConvolution

@[expose] public section

/-!
# Branch B Weight-10 Convolution Capacity Obstruction & Full `S_2 = 91` (`N_0 = 0`) Anomaly Bounds (Tier-13 `M4`)

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing:

1. **Branch (B) + FAC Weight-10 Convolution Capacity Obstruction**
   (`s2_eq_90_branchB_fac_weight10_capacity_obstruction_raw`):
   In the unique FAC Branch (B) spectrum `(n_3, p, q) = (0, 0, 8)` on `S_2 = 90`, let
   `N = {A ∈ C([14], 5) : z_A = -1}` (`|N| = 8`), `U10 = C([14], 10)` (`|U10| = 1001`),
   `m_U = |{A ∈ N : A ⊆ U}|`, and `r_v = |{A ∈ N : v ∈ A}|`. Then:
   - *(Sharpened Concentration Cap)* `m_U ≤ 4` for ALL `U ∈ U10`, AND whenever `U` meets the
     defect edge `D = {v : defectDeg f v > 0}`, **`m_U ≤ 3`** (proved in 4 lines via
     `a * (5 - a) ≤ 6` and `a * (4 - a) ≤ 4`).
   - *(Total Containment & Pair Counting)*
     `∑_{U ∈ U10} m_U = 1008`, `∑_v C(r_v, 2) ≥ 38`, `∑_{U ∈ U10} C(m_U, 2) ≥ 240`, and
     **`117 ≤ |{U ∈ U10 : m_U = 0}|`** (strictly sharpening `≥ 113` via `m_U ≤ 3` on `D`-meeting
     10-sets!).
   - *(Weight-10 Complementary-Pair Capacity)* Letting `P_U, N_U, M_U` count unordered disjoint
     5-partitions `{A, B}` of `U` with `(z_A, z_B)` equal to `(+1,+1)`, `(-1,-1)`, and mixed
     `{ (+1,-1), (-1,+1) }`, respectively:
     `P_U + N_U = M_U`, `2 * N_U + M_U ≤ m_U`, and **`P_U + 3 * N_U ≤ m_U ≤ 4`** (hence `N_U ≤ 1`).
   - *(Disjoint-Pair Third-Support & Forced-Positive Corollaries)*
     - If `A, B ∈ N` are disjoint (`Disjoint A B`), then `∃ C ∈ N, C ≠ A ∧ C ≠ B ∧ C ⊆ A ∪ B`
       (and if `(A ∪ B) ∩ D` is nonempty, automatically `m_{A ∪ B} = 3` and `P_{A ∪ B} = 0`).
     - Whenever `A, B ∈ N` are disjoint with `m_{A ∪ B} = 3` and unique third support `C ∈ N`,
       its complement `(A ∪ B) \ C` is forced to be a positive degree-5 support: `z_{(A ∪ B) \ C} = 1`.

2. **Full Unconditional `S_2 = 91` (`N_0 = 0`) Anomaly-Budget Bounds**
   (`s2_eq_91_no_clean_pair_full_anomaly_bounds_raw`):
   Strengthening `p ≤ 9` on `S_2 = 91` (`N_0 = 0`) to the full linear anomaly bound
   `5 * p + 7 * n_3 + 10 * n_1 + 20 * h_5 + 27 * h_3 + 30 * h_1 ≤ 49`
   (where `h_r` counts higher-slack anomalies `r_T ≥ 6` of degree `r ∈ {1, 3, 5}`), yielding
   unconditionally `p ≤ 9`, `n_3 ≤ 7`, `n_1 ≤ 4`, and `h_1 + h_3 + h_5 ≤ 2`.
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Elementary Helper Identities for Weight-10 Containment & Pair Sums -/

private lemma nat_quad_5_le_6 (a : ℕ) : a * (5 - a) ≤ 6 := by
  by_cases h : a ≤ 5
  · interval_cases a <;> omega
  · have : 5 - a = 0 := by omega
    rw [this]; omega

private lemma nat_quad_4_le_4 (a : ℕ) : a * (4 - a) ≤ 4 := by
  by_cases h : a ≤ 4
  · interval_cases a <;> omega
  · have : 4 - a = 0 := by omega
    rw [this]; omega

private lemma card_superset10_of_card (S : Finset (Fin 14)) (hS : S.card ≤ 10) :
    ((Finset.powersetCard 10 (Finset.univ : Finset (Fin 14))).filter (fun U => S ⊆ U)).card =
      Nat.choose (14 - S.card) (10 - S.card) := by
  let rest : Finset (Fin 14) := Finset.univ \ S
  have hrest_card : rest.card = 14 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hbij : ((Finset.powersetCard 10 (Finset.univ : Finset (Fin 14))).filter (fun U => S ⊆ U)) =
      (Finset.powersetCard (10 - S.card) rest).image (fun W => S ∪ W) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hU10, hSU⟩
      refine ⟨U \ S, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hSU⟩
      · intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff_of_subset hSU, hU10]
    · rintro ⟨W, ⟨hWsub, hWcard⟩, rfl⟩
      have hdisj : Disjoint S W := by
        rw [Finset.disjoint_left]; intro x hxS hxW
        exact (Finset.mem_sdiff.mp (hWsub hxW)).2 hxS
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hWcard]; omega
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, hrest_card]
  · intro W₁ h1 W₂ h2 hEq
    have h1s := (Finset.mem_powersetCard.mp h1).1
    have h2s := (Finset.mem_powersetCard.mp h2).1
    have hd1 : Disjoint S W₁ := by
      rw [Finset.disjoint_left]; intro x hxS hxW; exact (Finset.mem_sdiff.mp (h1s hxW)).2 hxS
    have hd2 : Disjoint S W₂ := by
      rw [Finset.disjoint_left]; intro x hxS hxW; exact (Finset.mem_sdiff.mp (h2s hxW)).2 hxS
    have h1' : (S ∪ W₁) \ S = W₁ := Finset.union_sdiff_cancel_left hd1
    have h2' : (S ∪ W₂) \ S = W₂ := Finset.union_sdiff_cancel_left hd2
    dsimp only at hEq
    rw [← h1', ← h2', hEq]

private lemma choose_4_add_r_ge (r : ℕ) (hr : r ≤ 4) : 10 * r ≤ Nat.choose (4 + r) 4 + 5 := by
  interval_cases r <;> decide

private lemma choose_2_mul2_le_3_pred (m : ℕ) (hm : m ≤ 4) :
    2 * Nat.choose m 2 ≤ 3 * (m - 1) + if m = 4 then 3 else 0 := by
  interval_cases m <;> decide

/-! ### Part 2: Main Branch (B) + FAC Weight-10 Convolution Capacity Obstruction (`M4`) -/

private lemma card_cov_le_sum_erase (I : Finset (Fin 14)) (N : Finset (Finset (Fin 14))) (i : Fin 14) :
    (I.filter (fun j => j ≠ i ∧ ∃ A ∈ N, i ∈ A ∧ j ∈ A)).card ≤
      ∑ A ∈ N.filter (fun A => i ∈ A), (A.erase i).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨_, hji, A, hAN, hiA, hjA⟩
  exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hAN, hiA⟩, Finset.mem_erase.mpr ⟨hji, hjA⟩⟩

private lemma card_cov_le_li_plus_sum_sdiff (I L : Finset (Fin 14))
    (N B : Finset (Finset (Fin 14))) (v : Fin 14)
    (hB : ∀ A ∈ N, v ∈ A → A ∈ B) :
    (I.filter (fun j => j ≠ v ∧ ∃ A ∈ N, v ∈ A ∧ j ∈ A)).card ≤
      ((L ∩ I).erase v).card + ∑ A ∈ B.filter (fun A => v ∈ A), (A \ L).card := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hjI, hjv, A, hAN, hvA, hjA⟩
  by_cases hjL : j ∈ L
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hjv, Finset.mem_inter.mpr ⟨hjL, hjI⟩⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hB A hAN hvA, hvA⟩, Finset.mem_sdiff.mpr ⟨hjA, hjL⟩⟩)

set_option maxHeartbeats 1200000 in
/-- Tier-13 Branch (B) + FAC Weight-10 Convolution Capacity Obstruction (internal `zCoeff` version). -/
theorem s2_eq_90_branchB_fac_weight10_capacity_obstruction_raw
    (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : layerTrueCard f 2 = 90)
    (hbranchB : ∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
      defectDeg f i = 0 → defectDeg f j = 0 → defectDeg f k = 0 →
      ¬ (pairSlack f i j = 0 ∧ pairSlack f i k = 0))
    (hfac : ∀ v : Fin 14, ∃ T ∈ subsetsLe5, coeffSlack f T ≠ 0 ∧ v ∈ T) :
    let N : Finset (Finset (Fin 14)) :=
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => zCoeff f T = -1)
    let U10 : Finset (Finset (Fin 14)) := Finset.powersetCard 10 (Finset.univ : Finset (Fin 14))
    let D : Finset (Fin 14) := Finset.univ.filter (fun v => defectDeg f v ≠ 0)
    let mU : Finset (Fin 14) → ℕ := fun U => (N.filter (fun A => A ⊆ U)).card
    let PU : Finset (Fin 14) → ℕ := fun U =>
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧ zCoeff f A = 1 ∧ zCoeff f B = 1)).card
    let NU : Finset (Fin 14) → ℕ := fun U =>
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧ zCoeff f A = -1 ∧ zCoeff f B = -1)).card
    let MU : Finset (Fin 14) → ℕ := fun U =>
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧
          ((zCoeff f A = 1 ∧ zCoeff f B = -1) ∨ (zCoeff f A = -1 ∧ zCoeff f B = 1)))).card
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
      ∀ C ∈ N, C ≠ A → C ≠ B → C ⊆ A ∪ B → zCoeff f ((A ∪ B) \ C) = 1) := by
  classical
  dsimp only
  -- Step 0: Unpack Tier-12 unique FAC spectrum `(0, 0, 8)` and `N = anom`!
  have hfac_flt : ∀ v : Fin 14, ∃ T ∈ subsetsLe5.filter (fun T => coeffSlack f T ≠ 0), v ∈ T := fun v => by
    obtain ⟨T, hTs, hcs, hv⟩ := hfac v
    exact ⟨T, Finset.mem_filter.mpr ⟨hTs, hcs⟩, hv⟩
  have huniq := s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners_raw f hdeg h0 h1 hsd hs2 hbranchB hfac_flt
  dsimp only at huniq
  rcases huniq with ⟨hn1_0, hp_0, hn3_0, hq_8, _, _, _, hS5_neg8, hS5_pos114, hS5_odd122, _, _⟩
  let S5 : Finset (Finset (Fin 14)) := Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))
  let N : Finset (Finset (Fin 14)) := S5.filter (fun T => zCoeff f T = -1)
  let U10 : Finset (Finset (Fin 14)) := Finset.powersetCard 10 (Finset.univ : Finset (Fin 14))
  let I : Finset (Fin 14) := Finset.univ.filter (fun v => defectDeg f v = 0)
  let D : Finset (Fin 14) := Finset.univ.filter (fun v => defectDeg f v ≠ 0)
  let anom : Finset (Finset (Fin 14)) := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
  let mU : Finset (Fin 14) → ℕ := fun U => (N.filter (fun A => A ⊆ U)).card
  have hN8 : N.card = 8 := hS5_neg8
  -- Show `N = anom` and `∀ T ∈ S5, zCoeff f T = -1 ∨ zCoeff f T = 0 ∨ zCoeff f T = 1`!
  have hR16 : ∑ T ∈ subsetsLe5, coeffSlack f T = 16 := by
    rw [sum_coeffSlack_eq_spectralSlack f]
    have hR := self_dual_slack_eq f hdeg h0 h1 hsd
    rw [hs2] at hR; norm_num at hR; exact hR
  have hN_sub_anom : N ⊆ anom := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTS5, hz⟩
    have hT5 : T.card = 5 := (Finset.mem_powersetCard.mp hTS5).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
    unfold coeffSlack; simp only [hT5, hz]; norm_num
  have hanom_card8 : anom.card = 8 := by
    have hge8 : 8 ≤ anom.card := hN8 ▸ Finset.card_le_card hN_sub_anom
    have hle8 : anom.card ≤ 8 := by
      have h2le : ∑ T ∈ anom, (2 : ℤ) ≤ ∑ T ∈ anom, coeffSlack f T :=
        Finset.sum_le_sum (fun T hT => coeffSlack_ge_two_of_ne_zero f T (Finset.mem_filter.mp hT).2)
      have hsum_eq : ∑ T ∈ anom, coeffSlack f T = 16 := by
        rw [← hR16]; dsimp only [anom]; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro T hT hnot; simp only [Finset.mem_filter, not_and, not_not] at hnot
        exact hnot hT
      rw [Finset.sum_const, nsmul_eq_mul, hsum_eq] at h2le; omega
    omega
  have hN_eq_anom : N = anom := Finset.eq_of_subset_of_card_le hN_sub_anom (by rw [hN8, hanom_card8])
  have hS5_vals : ∀ A ∈ S5, zCoeff f A = -1 ∨ zCoeff f A = 0 ∨ zCoeff f A = 1 := by
    intro A hA
    have hA5 : A.card = 5 := (Finset.mem_powersetCard.mp hA).2
    by_cases hcs : coeffSlack f A = 0
    · unfold coeffSlack at hcs; simp only [hA5] at hcs
      have hmul : zCoeff f A * (zCoeff f A - 1) = 0 := by simpa using hcs
      rcases mul_eq_zero.mp hmul with hz0 | hz1
      · exact Or.inr (Or.inl hz0)
      · exact Or.inr (Or.inr (by omega))
    · have hAm : A ∈ anom := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hcs⟩
      rw [← hN_eq_anom] at hAm
      exact Or.inl (Finset.mem_filter.mp hAm).2
  -- Partition `[14] = I ⊔ D` with `|I| = 12, |D| = 2`!
  have hI12 : I.card = 12 := by
    let L2all := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)
    let L2true := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)
    let L2false := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = false)
    have hL2all91 : L2all.card = 91 := by
      have hbij : L2all.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))).card := by
        refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
        · intro S hS; refine ⟨indicator S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, supportOf_indicator S⟩
          change (supportOf (indicator S)).card = 2; rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    have hdisj : Disjoint L2true L2false := by
      rw [Finset.disjoint_left]; intro x h1' h2'
      have a := (Finset.mem_filter.mp h1').2.2; have b := (Finset.mem_filter.mp h2').2.2; rw [a] at b; cases b
    have hun : L2true ∪ L2false = L2all := by
      ext x; simp only [L2true, L2false, L2all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases f x <;> simp
    have hL2false1 : L2false.card = 1 := by
      have := Finset.card_union_of_disjoint hdisj; rw [hun, hL2all91] at this
      change L2true.card = 90 at hs2; omega
    obtain ⟨x₀, hx₀Eq⟩ := Finset.card_eq_one.mp hL2false1
    have hx₀m : x₀ ∈ L2false := hx₀Eq ▸ Finset.mem_singleton_self x₀
    obtain ⟨u, v, huv, hsupp0⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hx₀m).2.1
    have hx₀f : f x₀ = false := (Finset.mem_filter.mp hx₀m).2.2
    have hx₀fun : x₀ = fun m => decide (m = u ∨ m = v) := by
      funext m; have hiff : m ∈ ({u, v} : Finset (Fin 14)) ↔ x₀ m = true := by rw [← hsupp0]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiff
      cases hm : x₀ m <;> simp_all
    have hdef_iff : ∀ a b : Fin 14, a ≠ b →
        (f (fun m => decide (m = a ∨ m = b)) = false ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      intro a b hab; constructor
      · intro hfab
        let y : Fin 14 → Bool := fun m => decide (m = a ∨ m = b)
        have hy : y ∈ L2false := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hfab⟩
          have hs : Finset.univ.filter (fun m : Fin 14 => y m = true) = {a, b} := by ext m; simp [y]
          rw [hs, Finset.card_pair hab]
        rw [hx₀Eq, Finset.mem_singleton] at hy
        have heqS : ({a, b} : Finset (Fin 14)) = {u, v} := by
          rw [← hsupp0]; ext m; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and]; rw [← hy]; simp [y]
        have ha : a = u ∨ a = v := by
          have : a ∈ ({u, v} : Finset (Fin 14)) := heqS ▸ Finset.mem_insert_self a {b}; simpa using this
        have hb : b = u ∨ b = v := by
          have : b ∈ ({u, v} : Finset (Fin 14)) := heqS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b); simpa using this
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · rw [ha, hb, ← hx₀fun]; exact hx₀f
        · rw [ha, hb]
          have : (fun m : Fin 14 => decide (m = v ∨ m = u)) = x₀ := by rw [hx₀fun]; funext m; simp [or_comm]
          rw [this]; exact hx₀f
    have hIeq : I = (Finset.univ.erase u).erase v := by
      ext x; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hx0; refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h] at hx0
          have h1' : defectDeg f v ≥ 1 := by
            unfold defectDeg
            have hle := Finset.single_le_sum (f := fun m => if f (fun r => decide (r = v ∨ r = m)) = false then (1 : ℤ) else 0)
              (fun _ _ => by split_ifs <;> omega) (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
            rw [if_pos ((hdef_iff v u huv.symm).mpr (Or.inr ⟨rfl, rfl⟩))] at hle; exact hle
          omega
        · rw [h] at hx0
          have h1' : defectDeg f u ≥ 1 := by
            unfold defectDeg
            have hle := Finset.single_le_sum (f := fun m => if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0)
              (fun _ _ => by split_ifs <;> omega) (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
            rw [if_pos ((hdef_iff u v huv).mpr (Or.inl ⟨rfl, rfl⟩))] at hle; exact hle
          omega
      · rintro ⟨hxv, hxu⟩; unfold defectDeg
        apply Finset.sum_eq_zero; intro m hm
        have hmx : m ≠ x := Finset.ne_of_mem_erase hm
        rw [if_neg]; intro hf
        rcases (hdef_iff x m hmx.symm).mp hf with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxu rfl
        · exact hxv rfl
    rw [hIeq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have hdisj_ID : Disjoint I D := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion_ID : I ∪ D = Finset.univ := by
    ext x; simp only [I, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _
  have hD2 : D.card = 2 := by
    have := Finset.card_union_of_disjoint hdisj_ID
    rw [hunion_ID, Finset.card_univ, Fintype.card_fin, hI12] at this; omega
  -- Every `i ∈ I` has `≥ 10` covered partners in `I` and degree `r_i ≥ 3`; every `v ∈ D` has `r_v ≥ 1`!
  have hr_ge1 : ∀ v : Fin 14, 1 ≤ (N.filter (fun A => v ∈ A)).card := by
    intro v; obtain ⟨T, hTs, hcs, hvT⟩ := hfac v
    have hTN : T ∈ N := hN_eq_anom.symm ▸ Finset.mem_filter.mpr ⟨hTs, hcs⟩
    exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTN, hvT⟩⟩
  have hpair0_of_noN : ∀ x y : Fin 14, (∀ A ∈ N, ¬ (x ∈ A ∧ y ∈ A)) → pairSlack f x y = 0 := by
    intro x y hno; unfold pairSlack
    apply Finset.sum_eq_zero; intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTs, hxT, hyT⟩
    by_contra hcs
    have hTN : T ∈ N := hN_eq_anom.symm ▸ Finset.mem_filter.mpr ⟨hTs, hcs⟩
    exact hno T hTN ⟨hxT, hyT⟩
  have hiso_partners : ∀ i ∈ I, 10 ≤ (I.filter (fun j => j ≠ i ∧ ∃ A ∈ N, i ∈ A ∧ j ∈ A)).card := by
    intro i hi
    let Uncov := (I.erase i).filter (fun j => ∀ A ∈ N, ¬ (i ∈ A ∧ j ∈ A))
    have hUncov_le1 : Uncov.card ≤ 1 := by
      by_contra hgt; push_neg at hgt
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hgt
      have hjm := Finset.mem_filter.mp hj; have hkm := Finset.mem_filter.mp hk
      have hji := (Finset.mem_erase.mp hjm.1).1; have hjI := (Finset.mem_erase.mp hjm.1).2
      have hki := (Finset.mem_erase.mp hkm.1).1; have hkI := (Finset.mem_erase.mp hkm.1).2
      have hcl_ij : pairSlack f i j = 0 := hpair0_of_noN i j hjm.2
      have hcl_ik : pairSlack f i k = 0 := hpair0_of_noN i k hkm.2
      exact hbranchB i j k hji.symm hki.symm hjk
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hjI).2 (Finset.mem_filter.mp hkI).2 ⟨hcl_ij, hcl_ik⟩
    have hCov_eq : (I.erase i).filter (fun j => ∃ A ∈ N, i ∈ A ∧ j ∈ A) =
        I.filter (fun j => j ≠ i ∧ ∃ A ∈ N, i ∈ A ∧ j ∈ A) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hne, hjI⟩, hex⟩ => ⟨hjI, hne, hex⟩, fun ⟨hjI, hne, hex⟩ => ⟨⟨hne, hjI⟩, hex⟩⟩
    have hd : Disjoint Uncov ((I.erase i).filter (fun j => ∃ A ∈ N, i ∈ A ∧ j ∈ A)) := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      obtain ⟨A, hAN, hij⟩ := (Finset.mem_filter.mp h2').2
      exact (Finset.mem_filter.mp h1').2 A hAN hij
    have hu : Uncov ∪ (I.erase i).filter (fun j => ∃ A ∈ N, i ∈ A ∧ j ∈ A) = I.erase i := by
      ext j; simp only [Uncov, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : ∃ A ∈ N, i ∈ A ∧ j ∈ A
        · exact Or.inr ⟨h, hx⟩
        · exact Or.inl ⟨h, fun A hAN hij => hx ⟨A, hAN, hij⟩⟩
    have h11 : (I.erase i).card = 11 := by rw [Finset.card_erase_of_mem hi, hI12]
    have := Finset.card_union_of_disjoint hd
    rw [hu, h11, hCov_eq] at this; omega
  have hr_iso_ge3 : ∀ i ∈ I, 3 ≤ (N.filter (fun A => i ∈ A)).card := by
    intro i hi
    have hle := card_cov_le_sum_erase I N i
    have heach4 : ∀ A ∈ N.filter (fun A => i ∈ A), (A.erase i).card = 4 := by
      intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAN, hiA⟩
      rw [Finset.card_erase_of_mem hiA, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAN).1).2]
    rw [Finset.sum_congr rfl heach4, Finset.sum_const, smul_eq_mul] at hle
    have h10 := hiso_partners i hi; omega

  -- Step 1: Core partner-sum bound for any `U ∈ U10` with complement `L = univ \ U` (`|L| = 4`):
  -- Let `B := N \ N_in` be the blocks meeting `L` (`|B| = 8 - mU U`).
  -- Summing `10 ≤ (|L ∩ I| - 1) + ∑_{A ∈ B, v ∈ A} (5 - |A ∩ L|)` over `v ∈ L ∩ I` gives:
  --   `10 * |L ∩ I| ≤ |L ∩ I| * (|L ∩ I| - 1) + ∑_{A ∈ B} |A ∩ L ∩ I| * (5 - |A ∩ L|)`!
  have hpartner_sum_L : ∀ U ∈ U10,
      let L : Finset (Fin 14) := Finset.univ \ U
      let LI : Finset (Fin 14) := L ∩ I
      let B : Finset (Finset (Fin 14)) := N.filter (fun A => ¬ (A ⊆ U))
      10 * LI.card ≤ LI.card * (LI.card - 1) +
        ∑ A ∈ B, (A ∩ LI).card * (5 - (A ∩ L).card) := by
    intro U hU
    dsimp only
    let L : Finset (Fin 14) := Finset.univ \ U
    let LI : Finset (Fin 14) := L ∩ I
    let B : Finset (Finset (Fin 14)) := N.filter (fun A => ¬ (A ⊆ U))
    have hper_v : ∀ v ∈ LI,
        10 ≤ (LI.card - 1) + ∑ A ∈ B.filter (fun A => v ∈ A), (5 - (A ∩ L).card) := by
      intro v hv
      have hvL : v ∈ L := (Finset.mem_inter.mp hv).1
      have hvI : v ∈ I := (Finset.mem_inter.mp hv).2
      have hcard_le : (I.filter (fun j => j ≠ v ∧ ∃ A ∈ N, v ∈ A ∧ j ∈ A)).card ≤ (LI.erase v).card +
          ∑ A ∈ B.filter (fun A => v ∈ A), (A \ L).card :=
        card_cov_le_li_plus_sum_sdiff I L N B v (fun A hAN hvA =>
          Finset.mem_filter.mpr ⟨hAN, fun hAU => (Finset.mem_sdiff.mp hvL).2 (hAU hvA)⟩)
      have her : (LI.erase v).card = LI.card - 1 := Finset.card_erase_of_mem hv
      have hsdiff_eq : ∀ A ∈ B.filter (fun A => v ∈ A), (A \ L).card = 5 - (A ∩ L).card := by
        intro A hA
        have hAN : A ∈ N := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
        have hA5 : A.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAN).1).2
        have := Finset.card_sdiff_add_card_inter A L; omega
      rw [her, Finset.sum_congr rfl hsdiff_eq] at hcard_le
      have h10 := hiso_partners v hvI; omega
    have hsum_v := Finset.sum_le_sum hper_v
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_v
    have hswap : ∑ v ∈ LI, ∑ A ∈ B.filter (fun A => v ∈ A), (5 - (A ∩ L).card) =
        ∑ A ∈ B, (A ∩ LI).card * (5 - (A ∩ L).card) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      have hflt : LI.filter (fun v => v ∈ A) = A ∩ LI := by
        ext v; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul]
    rw [hswap, mul_comm LI.card 10] at hsum_v
    exact hsum_v

  -- Step 2: Sharpened concentration cap:
  --   (a) `(U ∩ D).Nonempty → mU U ≤ 3`
  --   (b) `mU U ≤ 4` for ALL `U ∈ U10`!
  have hmU_le3_of_D : ∀ U ∈ U10, (U ∩ D).Nonempty → mU U ≤ 3 := by
    intro U hU hUD
    by_contra hgt; push_neg at hgt
    let L : Finset (Fin 14) := Finset.univ \ U
    let LI : Finset (Fin 14) := L ∩ I
    let LD : Finset (Fin 14) := L ∩ D
    let B : Finset (Finset (Fin 14)) := N.filter (fun A => ¬ (A ⊆ U))
    have hL4 : L.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hU).2]
    have hLsplit : LI.card + LD.card = 4 := by
      have hd : Disjoint LI LD := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_ID
      have hu : LI ∪ LD = L := by rw [← Finset.inter_union_distrib_left, hunion_ID, Finset.inter_univ]
      rw [← Finset.card_union_of_disjoint hd, hu, hL4]
    have hLD_le1 : LD.card ≤ 1 := by
      obtain ⟨d0, hd0⟩ := hUD
      have hd0U := (Finset.mem_inter.mp hd0).1
      have hd0D := (Finset.mem_inter.mp hd0).2
      have hsub : LD ⊆ D.erase d0 := by
        intro x hx; exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 (h ▸ hd0U), (Finset.mem_inter.mp hx).2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hd0D, hD2] at this; omega
    have hB_le4 : B.card ≤ 4 := by
      have htot : mU U + B.card = 8 := by
        have := Finset.card_filter_add_card_filter_not (s := N) (p := fun A => A ⊆ U)
        rw [hN8] at this; exact this
      omega
    have hps := hpartner_sum_L U hU
    dsimp only at hps
    change 10 * LI.card ≤ LI.card * (LI.card - 1) + ∑ A ∈ B, (A ∩ LI).card * (5 - (A ∩ L).card) at hps
    have hsplit_AL : ∀ A : Finset (Fin 14), (A ∩ L).card = (A ∩ LI).card + (A ∩ LD).card := by
      intro A
      have hd : Disjoint (A ∩ LI) (A ∩ LD) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_ID)
      have hu : (A ∩ LI) ∪ (A ∩ LD) = A ∩ L := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, hunion_ID, Finset.inter_univ]
      rw [← hu, Finset.card_union_of_disjoint hd]
    by_cases hLD0 : LD.card = 0
    · -- `|LI| = 4`: `40 ≤ 12 + 4 * 6 = 36`, contradiction!
      have hLI4 : LI.card = 4 := by omega
      have hterm6 : ∀ A ∈ B, (A ∩ LI).card * (5 - (A ∩ L).card) ≤ 6 := fun A _ => by
        have hle : (A ∩ LI).card ≤ (A ∩ L).card := Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_left)
        exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle 5)) (nat_quad_5_le_6 _)
      have hsum24 : ∑ A ∈ B, (A ∩ LI).card * (5 - (A ∩ L).card) ≤ 24 :=
        le_trans (Finset.sum_le_sum hterm6) (by rw [Finset.sum_const, smul_eq_mul]; omega)
      rw [hLI4] at hps; omega
    · -- `|LD| = 1`, `|LI| = 3`: some `A₀ ∈ B` contains the unique `d ∈ LD` (by FAC),
      -- giving `≤ 4` on `A₀` and `≤ 6` on the other `≤ 3` blocks -> `30 ≤ 6 + 22 = 28`, contradiction!
      have hLD1 : LD.card = 1 := by omega
      have hLI3 : LI.card = 3 := by omega
      obtain ⟨d, hdEq⟩ := Finset.card_eq_one.mp hLD1
      have hdL : d ∈ L := (Finset.mem_inter.mp (hdEq ▸ Finset.mem_singleton_self d)).1
      obtain ⟨A₀, hA0m⟩ := Finset.card_pos.mp (by have := hr_ge1 d; omega : 0 < (N.filter (fun A => d ∈ A)).card)
      have hA0N := (Finset.mem_filter.mp hA0m).1; have hdA0 := (Finset.mem_filter.mp hA0m).2
      have hA0B : A₀ ∈ B := Finset.mem_filter.mpr ⟨hA0N, fun hsub => (Finset.mem_sdiff.mp hdL).2 (hsub hdA0)⟩
      have hA0_le4 : (A₀ ∩ LI).card * (5 - (A₀ ∩ L).card) ≤ 4 := by
        have hdLD : d ∈ A₀ ∩ LD := Finset.mem_inter.mpr ⟨hdA0, hdEq ▸ Finset.mem_singleton_self d⟩
        have hge1 : 1 ≤ (A₀ ∩ LD).card := Finset.card_pos.mpr ⟨d, hdLD⟩
        have hsp := hsplit_AL A₀
        have hsub_le : 5 - (A₀ ∩ L).card ≤ 4 - (A₀ ∩ LI).card := by omega
        exact le_trans (Nat.mul_le_mul_left _ hsub_le) (nat_quad_4_le_4 _)
      have hrest_le : ∑ A ∈ B.erase A₀, (A ∩ LI).card * (5 - (A ∩ L).card) ≤ 18 := by
        have hterm6 : ∀ A ∈ B.erase A₀, (A ∩ LI).card * (5 - (A ∩ L).card) ≤ 6 := fun A _ => by
          have hle : (A ∩ LI).card ≤ (A ∩ L).card := Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_left)
          exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle 5)) (nat_quad_5_le_6 _)
        have hcard3 : (B.erase A₀).card ≤ 3 := by rw [Finset.card_erase_of_mem hA0B]; omega
        exact le_trans (Finset.sum_le_sum hterm6) (by rw [Finset.sum_const, smul_eq_mul]; omega)
      rw [← Finset.add_sum_erase _ _ hA0B, hLI3] at hps; omega

  have hmU_le4 : ∀ U ∈ U10, mU U ≤ 4 := by
    intro U hU
    by_cases hUD : (U ∩ D).Nonempty
    · have := hmU_le3_of_D U hU hUD; omega
    · -- `U ∩ D = ∅`, so `D ⊆ L`, hence `|LD| = 2`, `|LI| = 2`.
      -- If `mU U ≥ 5`, then `|B| ≤ 3`, so both vertices of `LI` have degree `≥ 3` inside `B`
      -- (`|B| = 3` and every `A ∈ B` contains BOTH vertices of `LI`!), while FAC forces `∑_{A ∈ B} |A ∩ LD| ≥ 2`,
      -- giving `20 ≤ 2 + ∑_{A ∈ B} 2 * (3 - |A ∩ LD|) = 2 + 18 - 2 * ∑ |A ∩ LD| ≤ 16`, contradiction!
      by_contra hgt; push_neg at hgt
      let L : Finset (Fin 14) := Finset.univ \ U
      let LI : Finset (Fin 14) := L ∩ I
      let LD : Finset (Fin 14) := L ∩ D
      let B : Finset (Finset (Fin 14)) := N.filter (fun A => ¬ (A ⊆ U))
      have hL4 : L.card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hU).2]
      have hDsubL : D ⊆ L := by
        intro d hd; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, fun hdU => hUD ⟨d, Finset.mem_inter.mpr ⟨hdU, hd⟩⟩⟩
      have hLD_eq : LD = D := Finset.inter_eq_right.mpr hDsubL
      have hLsplit : LI.card + LD.card = 4 := by
        have hd : Disjoint LI LD := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_ID
        have hu : LI ∪ LD = L := by rw [← Finset.inter_union_distrib_left, hunion_ID, Finset.inter_univ]
        rw [← Finset.card_union_of_disjoint hd, hu, hL4]
      have hLI2 : LI.card = 2 := by rw [hLD_eq, hD2] at hLsplit; omega
      have hB_le3 : B.card ≤ 3 := by
        have htot : mU U + B.card = 8 := by
          have := Finset.card_filter_add_card_filter_not (s := N) (p := fun A => A ⊆ U)
          rw [hN8] at this; exact this
        omega
      -- Every `v ∈ LI` has `r_v ≥ 3`, and every `A ∈ N` containing `v ∈ L` lies in `B`, so `|B| = 3` and `LI ⊆ A` for all `A ∈ B`!
      have hA_ge_LI : ∀ A ∈ B, (A ∩ LI).card = 2 := by
        have hsum_LI : ∑ A ∈ B, (A ∩ LI).card ≥ 6 := by
          have hswap : ∑ A ∈ B, (A ∩ LI).card = ∑ v ∈ LI, (B.filter (fun A => v ∈ A)).card := by
            have hr : ∀ A ∈ B, (A ∩ LI).card = ∑ v ∈ LI, if v ∈ A then 1 else 0 := fun A _ => by
              have hflt : LI.filter (fun v => v ∈ A) = A ∩ LI := by
                ext v; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
              rw [← Finset.card_filter, hflt]
            rw [Finset.sum_congr rfl hr, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro v _; rw [Finset.card_filter]
          rw [hswap]
          have hge3 : ∀ v ∈ LI, 3 ≤ (B.filter (fun A => v ∈ A)).card := by
            intro v hv
            have hflt : B.filter (fun A => v ∈ A) = N.filter (fun A => v ∈ A) := by
              ext A; simp only [B, Finset.mem_filter]
              exact ⟨fun ⟨⟨hAN, _⟩, hvA⟩ => ⟨hAN, hvA⟩,
                     fun ⟨hAN, hvA⟩ => ⟨⟨hAN, fun hsub => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).2 (hsub hvA)⟩, hvA⟩⟩
            rw [hflt]; exact hr_iso_ge3 v (Finset.mem_inter.mp hv).2
          exact le_trans (by rw [Finset.sum_const, smul_eq_mul, hLI2] : 6 ≤ ∑ _v ∈ LI, 3) (Finset.sum_le_sum hge3)
        have hle2 : ∀ A ∈ B, (A ∩ LI).card ≤ 2 := fun A _ => hLI2 ▸ Finset.card_le_card Finset.inter_subset_right
        intro A hA
        have hrest := Finset.sum_le_sum (s := B.erase A) (fun X hX => hle2 X (Finset.mem_of_mem_erase hX))
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hA] at hrest
        rw [← Finset.add_sum_erase _ _ hA] at hsum_LI
        have := hle2 A hA; omega
      have hsum_LD : 2 ≤ ∑ A ∈ B, (A ∩ LD).card := by
        have hswap : ∑ A ∈ B, (A ∩ LD).card = ∑ d ∈ LD, (B.filter (fun A => d ∈ A)).card := by
          have hr : ∀ A ∈ B, (A ∩ LD).card = ∑ d ∈ LD, if d ∈ A then 1 else 0 := fun A _ => by
            have hflt : LD.filter (fun d => d ∈ A) = A ∩ LD := by
              ext d; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
            rw [← Finset.card_filter, hflt]
          rw [Finset.sum_congr rfl hr, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _; rw [Finset.card_filter]
        rw [hswap]
        have hge1 : ∀ d ∈ LD, 1 ≤ (B.filter (fun A => d ∈ A)).card := by
          intro d hd
          have hflt : B.filter (fun A => d ∈ A) = N.filter (fun A => d ∈ A) := by
            ext A; simp only [B, Finset.mem_filter]
            exact ⟨fun ⟨⟨hAN, _⟩, hdA⟩ => ⟨hAN, hdA⟩,
                   fun ⟨hAN, hdA⟩ => ⟨⟨hAN, fun hsub => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hd).1).2 (hsub hdA)⟩, hdA⟩⟩
          rw [hflt]; exact hr_ge1 d
        exact le_trans (by rw [Finset.sum_const, smul_eq_mul, hLD_eq, hD2] : 2 ≤ ∑ _d ∈ LD, 1) (Finset.sum_le_sum hge1)
      have hsplit_AL : ∀ A : Finset (Fin 14), (A ∩ L).card = (A ∩ LI).card + (A ∩ LD).card := by
        intro A
        have hd : Disjoint (A ∩ LI) (A ∩ LD) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_ID)
        have hu : (A ∩ LI) ∪ (A ∩ LD) = A ∩ L := by
          rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, hunion_ID, Finset.inter_univ]
        rw [← hu, Finset.card_union_of_disjoint hd]
      have hps := hpartner_sum_L U hU
      dsimp only at hps
      change 10 * LI.card ≤ LI.card * (LI.card - 1) + ∑ A ∈ B, (A ∩ LI).card * (5 - (A ∩ L).card) at hps
      have hterm_le : ∀ A ∈ B, (A ∩ LI).card * (5 - (A ∩ L).card) + 2 * (A ∩ LD).card ≤ 6 := by
        intro A hA
        have h2 := hA_ge_LI A hA
        have hsp := hsplit_AL A
        have hld2 : (A ∩ LD).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [hLD_eq, hD2])
        rw [h2, hsp, h2]; omega
      have hsum_add := Finset.sum_le_sum hterm_le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_add
      rw [hLI2] at hps; omega

  -- Step 3: `∑_{U ∈ U10} mU U = 1008`, `∑_v C(r_v, 2) ≥ 38`, `∑_{U ∈ U10} C(mU U, 2) ≥ 240`, `|{U : mU = 0}| ≥ 117`!
  have hsum_mU : ∑ U ∈ U10, mU U = 1008 := by
    have hswap : ∑ U ∈ U10, mU U = ∑ A ∈ N, (U10.filter (fun U => A ⊆ U)).card := by
      have hr : ∀ U ∈ U10, mU U = ∑ A ∈ N, if A ⊆ U then 1 else 0 := fun U _ => by
        dsimp only [mU]; rw [Finset.card_filter]
      rw [Finset.sum_congr rfl hr, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
    rw [hswap]
    have heach126 : ∀ A ∈ N, (U10.filter (fun U => A ⊆ U)).card = 126 := by
      intro A hA
      have hA5 : A.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      rw [card_superset10_of_card A (by omega), hA5]; decide
    rw [Finset.sum_congr rfl heach126, Finset.sum_const, smul_eq_mul, hN8]
  have hsum_r_40 : ∑ v : Fin 14, (N.filter (fun A => v ∈ A)).card = 40 := by
    have hswap : ∑ v : Fin 14, (N.filter (fun A => v ∈ A)).card = ∑ A ∈ N, A.card := by
      have hr : ∀ v ∈ (Finset.univ : Finset (Fin 14)), (N.filter (fun A => v ∈ A)).card = ∑ A ∈ N, if v ∈ A then 1 else 0 :=
        fun _ _ => Finset.card_filter _ _
      rw [Finset.sum_congr rfl hr, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      have hflt : (Finset.univ : Finset (Fin 14)).filter (fun v => v ∈ A) = A := by ext v; simp
      rw [← Finset.card_filter, hflt]
    rw [hswap, Finset.sum_congr rfl (fun A hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2),
        Finset.sum_const, smul_eq_mul, hN8]
  have hsum_rv2_ge38 : 38 ≤ ∑ v : Fin 14, Nat.choose (N.filter (fun A => v ∈ A)).card 2 := by
    have htan : ∀ n : ℕ, 2 * n ≤ Nat.choose n 2 + 3 := by
      intro n
      have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      by_cases h : n ≤ 4
      · interval_cases n <;> decide
      · cases n with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel] at h2
          have h4 : 4 ≤ m := by omega
          have : 4 * (m + 1) ≤ (m + 1) * m := by nlinarith
          omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 14))) (fun v _ => htan (N.filter (fun A => v ∈ A)).card)
    rw [← Finset.mul_sum, hsum_r_40, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.card_univ, Fintype.card_fin] at hsum
    omega
  -- Double count `∑_{P ∈ C(N, 2)} |inter(P)| = ∑_v C(r_v, 2)` and `∑_{U ∈ U10} C(mU U, 2) = ∑_{P ∈ C(N, 2)} C(4 + |inter(P)|, 4)`!
  let N2 : Finset (Finset (Finset (Fin 14))) := Finset.powersetCard 2 N
  have hN2_28 : N2.card = 28 := by rw [Finset.card_powersetCard, hN8]; decide
  have hsum_inter_eq : ∑ P ∈ N2, (Finset.univ.filter (fun v : Fin 14 => ∀ A ∈ P, v ∈ A)).card =
      ∑ v : Fin 14, Nat.choose (N.filter (fun A => v ∈ A)).card 2 := by
    have hr : ∀ P ∈ N2, (Finset.univ.filter (fun v : Fin 14 => ∀ A ∈ P, v ∈ A)).card =
        ∑ v : Fin 14, if ∀ A ∈ P, v ∈ A then 1 else 0 := fun _ _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl hr, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    have hflt : N2.filter (fun P => ∀ A ∈ P, v ∈ A) = Finset.powersetCard 2 (N.filter (fun A => v ∈ A)) := by
      ext P; simp only [N2, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hPN, hP2⟩, hv⟩
        exact ⟨fun A hAP => Finset.mem_filter.mpr ⟨hPN hAP, hv A hAP⟩, hP2⟩
      · rintro ⟨hPsub, hP2⟩
        exact ⟨⟨fun A hAP => (Finset.mem_filter.mp (hPsub hAP)).1, hP2⟩,
               fun A hAP => (Finset.mem_filter.mp (hPsub hAP)).2⟩
    rw [← Finset.card_filter, hflt, Finset.card_powersetCard]
  have hsum_mU2_ge240 : 240 ≤ ∑ U ∈ U10, Nat.choose (mU U) 2 := by
    have hswap : ∑ U ∈ U10, Nat.choose (mU U) 2 =
        ∑ P ∈ N2, (U10.filter (fun U => ∀ A ∈ P, A ⊆ U)).card := by
      have hr : ∀ U ∈ U10, Nat.choose (mU U) 2 =
          ∑ P ∈ N2, if ∀ A ∈ P, A ⊆ U then 1 else 0 := by
        intro U _; dsimp only [mU]
        have hflt : Finset.powersetCard 2 (N.filter (fun A => A ⊆ U)) = N2.filter (fun P => ∀ A ∈ P, A ⊆ U) := by
          ext P; simp only [N2, Finset.mem_powersetCard, Finset.mem_filter]
          constructor
          · rintro ⟨hPsub, hP2⟩
            exact ⟨⟨fun A hAP => (Finset.mem_filter.mp (hPsub hAP)).1, hP2⟩,
                   fun A hAP => (Finset.mem_filter.mp (hPsub hAP)).2⟩
          · rintro ⟨⟨hPN, hP2⟩, hsub⟩
            exact ⟨fun A hAP => Finset.mem_filter.mpr ⟨hPN hAP, hsub A hAP⟩, hP2⟩
        rw [← Finset.card_powersetCard, hflt, Finset.card_filter]
      rw [Finset.sum_congr rfl hr, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro P _; rw [Finset.card_filter]
    rw [hswap]
    have hP_ge : ∀ P ∈ N2,
        10 * (Finset.univ.filter (fun v : Fin 14 => ∀ A ∈ P, v ∈ A)).card ≤
          (U10.filter (fun U => ∀ A ∈ P, A ⊆ U)).card + 5 := by
      intro P hP
      obtain ⟨hPN, hP2⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hP2
      have hAN : A ∈ N := hPN (Finset.mem_insert_self A {B})
      have hBN : B ∈ N := hPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
      have hA5 : A.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAN).1).2
      have hB5 : B.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hBN).1).2
      have hinter_eq : Finset.univ.filter (fun v : Fin 14 => ∀ X ∈ ({A, B} : Finset (Finset (Fin 14))), v ∈ X) = A ∩ B := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_inter]
        exact ⟨fun h => ⟨h A (Or.inl rfl), h B (Or.inr rfl)⟩,
               fun ⟨h1, h2⟩ X hX => hX.elim (fun h => h ▸ h1) (fun h => h ▸ h2)⟩
      have hun_flt : U10.filter (fun U => ∀ X ∈ ({A, B} : Finset (Finset (Fin 14))), X ⊆ U) =
          U10.filter (fun U => A ∪ B ⊆ U) := by
        ext U; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.union_subset_iff]
        constructor
        · rintro ⟨hU, h⟩; exact ⟨hU, h A (Or.inl rfl), h B (Or.inr rfl)⟩
        · rintro ⟨hU, h1, h2⟩; exact ⟨hU, fun X hX => hX.elim (fun h => h ▸ h1) (fun h => h ▸ h2)⟩
      have hr_le4 : (A ∩ B).card ≤ 4 := by
        by_contra hgt; push_neg at hgt
        have hle5 : (A ∩ B).card ≤ 5 := hA5 ▸ Finset.card_le_card Finset.inter_subset_left
        have h5 : (A ∩ B).card = 5 := by omega
        have hAs : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hBs : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hAB (hAs.symm.trans hBs)
      have hun_card : (A ∪ B).card = 10 - (A ∩ B).card := by
        have := Finset.card_union_add_card_inter A B; omega
      rw [hinter_eq, hun_flt, card_superset10_of_card (A ∪ B) (by omega), hun_card]
      have h14 : 14 - (10 - (A ∩ B).card) = 4 + (A ∩ B).card := by omega
      have h10 : 10 - (10 - (A ∩ B).card) = (A ∩ B).card := by omega
      rw [h14, h10, ← Nat.choose_symm (by omega : (A ∩ B).card ≤ 4 + (A ∩ B).card)]
      have hsub4 : 4 + (A ∩ B).card - (A ∩ B).card = 4 := by omega
      rw [hsub4]; exact choose_4_add_r_ge (A ∩ B).card hr_le4
    have hsum := Finset.sum_le_sum hP_ge
    rw [← Finset.mul_sum, hsum_inter_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hN2_28] at hsum
    omega
  -- Sharpened zero-`mU` bound: `117 ≤ |{U ∈ U10 : mU U = 0}|`!
  -- Because `mU U = 4` implies `U ⊆ I`, and `∑_{U ⊆ I} mU U = 21 * |{A ∈ N : A ⊆ I}| ≤ 21 * 7 = 147`,
  -- we get `n4 ≤ 36`, hence `2 * 240 ≤ 3 * ∑ (mU U - 1) + 3 * 36 => ∑ (mU U - 1) ≥ 124 => n0 ≥ 117`!
  have hzero_ge117 : 117 ≤ (U10.filter (fun U => mU U = 0)).card := by
    let U4 := U10.filter (fun U => mU U = 4)
    have hU4_subI : ∀ U ∈ U4, U ⊆ I := by
      intro U hU x hxU
      rcases Finset.mem_union.mp (hunion_ID ▸ Finset.mem_univ x) with hxI | hxD
      · exact hxI
      · exfalso
        have hle3 := hmU_le3_of_D U (Finset.mem_filter.mp hU).1 ⟨x, Finset.mem_inter.mpr ⟨hxU, hxD⟩⟩
        have h4 := (Finset.mem_filter.mp hU).2; omega
    have hNI_le7 : (N.filter (fun A => A ⊆ I)).card ≤ 7 := by
      obtain ⟨d0, hd0D⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      obtain ⟨A0, hA0m⟩ := Finset.card_pos.mp (by have := hr_ge1 d0; omega : 0 < (N.filter (fun A => d0 ∈ A)).card)
      have hA0N := (Finset.mem_filter.mp hA0m).1; have hd0A0 := (Finset.mem_filter.mp hA0m).2
      have hsub : N.filter (fun A => A ⊆ I) ⊆ N.erase A0 := by
        intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAN, hAI⟩
        refine Finset.mem_erase.mpr ⟨fun hEq => ?_, hAN⟩
        have hd0I : d0 ∈ I := hAI (hEq ▸ hd0A0)
        exact Finset.disjoint_left.mp hdisj_ID hd0I hd0D
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hA0N, hN8] at this; omega
    have h4U4_le147 : 4 * U4.card ≤ 147 := by
      let UI := Finset.powersetCard 10 I
      have hU4_sub_UI : U4 ⊆ UI := fun U hU =>
        Finset.mem_powersetCard.mpr ⟨hU4_subI U hU, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2⟩
      have h1 : 4 * U4.card ≤ ∑ U ∈ UI, mU U := by
        calc 4 * U4.card = ∑ U ∈ U4, mU U := by
              rw [Finset.sum_congr rfl (fun U hU => (Finset.mem_filter.mp hU).2), Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ U ∈ UI, mU U := Finset.sum_le_sum_of_subset hU4_sub_UI
      have h2 : ∑ U ∈ UI, mU U = ∑ A ∈ N.filter (fun A => A ⊆ I), (UI.filter (fun U => A ⊆ U)).card := by
        have hr : ∀ U ∈ UI, mU U = ∑ A ∈ N.filter (fun A => A ⊆ I), if A ⊆ U then 1 else 0 := by
          intro U hU
          have hUI := (Finset.mem_powersetCard.mp hU).1
          dsimp only [mU]
          have hflt : (N.filter (fun A => A ⊆ I)).filter (fun A => A ⊆ U) = N.filter (fun A => A ⊆ U) := by
            ext A; simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨hAN, _⟩, hAU⟩ => ⟨hAN, hAU⟩, fun ⟨hAN, hAU⟩ => ⟨⟨hAN, hAU.trans hUI⟩, hAU⟩⟩
          rw [← Finset.card_filter, hflt]
        rw [Finset.sum_congr rfl hr, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
      have h3 : ∀ A ∈ N.filter (fun A => A ⊆ I), (UI.filter (fun U => A ⊆ U)).card = 21 := by
        intro A hA
        have hAN := (Finset.mem_filter.mp hA).1; have hAI := (Finset.mem_filter.mp hA).2
        have hA5 : A.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAN).1).2
        have hbij : UI.filter (fun U => A ⊆ U) = (Finset.powersetCard 5 (I \ A)).image (fun W => A ∪ W) := by
          ext U; simp only [UI, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
          constructor
          · rintro ⟨⟨hUI, hU10⟩, hAU⟩
            refine ⟨U \ A, ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hUI (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩,
                    Finset.union_sdiff_of_subset hAU⟩
            rw [Finset.card_sdiff_of_subset hAU, hU10, hA5]
          · rintro ⟨W, ⟨hWsub, hW5⟩, rfl⟩
            have hdisj : Disjoint A W := by
              rw [Finset.disjoint_left]; intro x hxA hxW; exact (Finset.mem_sdiff.mp (hWsub hxW)).2 hxA
            refine ⟨⟨Finset.union_subset hAI (hWsub.trans Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
            rw [Finset.card_union_of_disjoint hdisj, hA5, hW5]
        rw [hbij, Finset.card_image_of_injOn]
        · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hAI, hI12, hA5]; decide
        · intro W₁ h1' W₂ h2' hEq
          have hd1 : Disjoint A W₁ := by
            rw [Finset.disjoint_left]; intro x hxA hxW; exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h1').1 hxW)).2 hxA
          have hd2 : Disjoint A W₂ := by
            rw [Finset.disjoint_left]; intro x hxA hxW; exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h2').1 hxW)).2 hxA
          have e1 := Finset.union_sdiff_cancel_left hd1; have e2 := Finset.union_sdiff_cancel_left hd2
          dsimp only at hEq; rw [← e1, ← e2, hEq]
      rw [h2, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h1; omega
    have hU4_le36 : U4.card ≤ 36 := by omega
    have hsum_ineq := Finset.sum_le_sum (fun U hU => choose_2_mul2_le_3_pred (mU U) (hmU_le4 U hU))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ineq
    have h3U4 : (∑ U ∈ U10, if mU U = 4 then 3 else 0) = 3 * U4.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h3U4] at hsum_ineq
    have hpred_ge124 : 124 ≤ ∑ U ∈ U10, (mU U - 1) := by omega
    -- Identity: `mU U + (if mU U = 0 then 1 else 0) = (mU U - 1) + 1` for every `U`!
    have hpt : ∀ U ∈ U10, mU U + (if mU U = 0 then 1 else 0) = (mU U - 1) + 1 := fun U _ => by
      by_cases h0' : mU U = 0 <;> simp [h0'] <;> omega
    have hsum_pt : ∑ U ∈ U10, (mU U + if mU U = 0 then 1 else 0) = ∑ U ∈ U10, ((mU U - 1) + 1) :=
      Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_mU, Finset.sum_const, smul_eq_mul,
        ← Finset.card_filter] at hsum_pt
    have hU10_1001 : U10.card = 1001 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    rw [hU10_1001] at hsum_pt; omega

  -- Step 4: Weight-10 Complementary-Pair Capacity (`PU U + NU U = MU U`, `2 * NU U + MU U ≤ mU U`, `PU U + 3 * NU U ≤ mU U`)!
  let PU : Finset (Fin 14) → ℕ := fun U =>
    ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
      ∃ A B, P = {A, B} ∧ Disjoint A B ∧ zCoeff f A = 1 ∧ zCoeff f B = 1)).card
  let NU : Finset (Fin 14) → ℕ := fun U =>
    ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
      ∃ A B, P = {A, B} ∧ Disjoint A B ∧ zCoeff f A = -1 ∧ zCoeff f B = -1)).card
  let MU : Finset (Fin 14) → ℕ := fun U =>
    ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
      ∃ A B, P = {A, B} ∧ Disjoint A B ∧
        ((zCoeff f A = 1 ∧ zCoeff f B = -1) ∨ (zCoeff f A = -1 ∧ zCoeff f B = 1)))).card
  have hcap : ∀ U ∈ U10, PU U + NU U = MU U ∧ 2 * NU U + MU U ≤ mU U ∧ PU U + 3 * NU U ≤ mU U := by
    intro U hU
    have hU10 : U.card = 10 := (Finset.mem_powersetCard.mp hU).2
    have hUne : U ≠ ∅ := fun h => by rw [h, Finset.card_empty] at hU10; omega
    have hconv := (fourier_booleanity_convolution_exact_and_mod2_parity_raw f hdeg U hUne).2.2 hU10
    have hsum0 : ∑ A ∈ Finset.powersetCard 5 U, zCoeff f A * zCoeff f (U \ A) = 0 := hconv.1
    let S5U := Finset.powersetCard 5 U
    have hcomp_mem : ∀ A ∈ S5U, U \ A ∈ S5U := fun A hA =>
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
        by rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1, hU10, (Finset.mem_powersetCard.mp hA).2]⟩
    have hcomp_ne : ∀ A ∈ S5U, A ≠ U \ A := fun A hA hEq => by
      have h5 := (Finset.mem_powersetCard.mp hA).2
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact (Finset.mem_sdiff.mp (hEq ▸ hxA)).2 hxA
    have hcomp_inv : ∀ A ∈ S5U, U \ (U \ A) = A := fun A hA =>
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA).1
    have hcomp_disj : ∀ A ∈ S5U, Disjoint A (U \ A) := fun _ _ => Finset.disjoint_sdiff
    -- Relate ordered counts on `S5U` to `2 * PU U`, `2 * NU U`, `2 * MU U` via the 2-to-1 map `A ↦ {A, U \ A}`!
    let ordP := S5U.filter (fun A => zCoeff f A = 1 ∧ zCoeff f (U \ A) = 1)
    let ordN := S5U.filter (fun A => zCoeff f A = -1 ∧ zCoeff f (U \ A) = -1)
    let ordM := S5U.filter (fun A => (zCoeff f A = 1 ∧ zCoeff f (U \ A) = -1) ∨ (zCoeff f A = -1 ∧ zCoeff f (U \ A) = 1))
    -- Helper: for any symmetric predicate `Q` on `S5U`, `|(S5U.filter Q)| = 2 * |(P2.filter ...)|`!
    have h2to1 : ∀ (Q : Finset (Fin 14) → Finset (Fin 14) → Prop) [DecidablePred (fun A => Q A (U \ A))]
        [DecidablePred (fun P : Finset (Finset (Fin 14)) => ∃ A B, P = {A, B} ∧ Disjoint A B ∧ Q A B)],
        (∀ A B, Q A B → Q B A) →
        (S5U.filter (fun A => Q A (U \ A))).card =
          2 * ((Finset.powersetCard 2 S5U).filter (fun P => ∃ A B, P = {A, B} ∧ Disjoint A B ∧ Q A B)).card := by
      intro Q _ _ hQsymm
      let F := S5U.filter (fun A => Q A (U \ A))
      let G := (Finset.powersetCard 2 S5U).filter (fun P => ∃ A B, P = {A, B} ∧ Disjoint A B ∧ Q A B)
      have hmaps : ∀ A ∈ F, ({A, U \ A} : Finset (Finset (Fin 14))) ∈ G := by
        intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAS, hQA⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (hcomp_ne A hAS)⟩,
          A, U \ A, rfl, hcomp_disj A hAS, hQA⟩
        intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl; exact hAS; exact hcomp_mem A hAS
      have hfib : ∀ P ∈ G, (F.filter (fun A => ({A, U \ A} : Finset (Finset (Fin 14))) = P)).card = 2 := by
        intro P hP; rcases Finset.mem_filter.mp hP with ⟨hP2, A, B, rfl, hdj, hQAB⟩
        have hAS : A ∈ S5U := (Finset.mem_powersetCard.mp hP2).1 (Finset.mem_insert_self A {B})
        have hBS : B ∈ S5U := (Finset.mem_powersetCard.mp hP2).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
        have hABne : A ≠ B := fun hEq => by
          subst hEq; have hc := (Finset.mem_powersetCard.mp hP2).2; simp at hc
        have hBeq : B = U \ A := by
          have hun : A ∪ B = U := Finset.eq_of_subset_of_card_le
            (Finset.union_subset (Finset.mem_powersetCard.mp hAS).1 (Finset.mem_powersetCard.mp hBS).1)
            (by rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.mp hAS).2, (Finset.mem_powersetCard.mp hBS).2, hU10])
          rw [← hun, Finset.union_sdiff_cancel_left hdj]
        have hAeq : A = U \ B := by rw [hBeq, hcomp_inv A hAS]
        have hflt : F.filter (fun X => ({X, U \ X} : Finset (Finset (Fin 14))) = {A, B}) = {A, B} := by
          ext X; simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hEq⟩
            have : X ∈ ({A, B} : Finset (Finset (Fin 14))) := hEq ▸ Finset.mem_insert_self X _
            simpa using this
          · rintro (hXA | hXB)
            · rw [hXA]; exact ⟨⟨hAS, hBeq ▸ hQAB⟩, by rw [hBeq]⟩
            · rw [hXB]; exact ⟨⟨hBS, hAeq ▸ hQsymm A B hQAB⟩, by rw [← hAeq, Finset.pair_comm]⟩
        rw [hflt, Finset.card_pair hABne]
      have hcnt := Finset.card_eq_sum_card_fiberwise (f := fun A => ({A, U \ A} : Finset (Finset (Fin 14)))) hmaps
      rw [hcnt, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hP2 : ordP.card = 2 * PU U := h2to1 (fun A B => zCoeff f A = 1 ∧ zCoeff f B = 1) (fun _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩)
    have hN2' : ordN.card = 2 * NU U := h2to1 (fun A B => zCoeff f A = -1 ∧ zCoeff f B = -1) (fun _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩)
    have hM2 : ordM.card = 2 * MU U := h2to1
      (fun A B => (zCoeff f A = 1 ∧ zCoeff f B = -1) ∨ (zCoeff f A = -1 ∧ zCoeff f B = 1))
      (fun _ _ h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))
    -- Evaluate `hsum0` by partitioning `S5U` according to `zCoeff f A * zCoeff f (U \ A) ∈ {-1, 0, 1}`!
    have hterm_eq : ∀ A ∈ S5U,
        zCoeff f A * zCoeff f (U \ A) =
          (if A ∈ ordP then (1 : ℤ) else 0) + (if A ∈ ordN then 1 else 0) - (if A ∈ ordM then 1 else 0) := by
      intro A hA
      have hA_in_S5 : A ∈ S5 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hA).2⟩
      have hUA_in_S5 : U \ A ∈ S5 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp (hcomp_mem A hA)).2⟩
      rcases hS5_vals A hA_in_S5 with ha | ha | ha <;> rcases hS5_vals (U \ A) hUA_in_S5 with hb | hb | hb <;>
        simp [ordP, ordN, ordM, hA, ha, hb]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum0
    have hsP : (∑ A ∈ S5U, if A ∈ ordP then (1 : ℤ) else 0) = (ordP.card : ℤ) := by
      have hflt : S5U.filter (fun A => A ∈ ordP) = ordP := by
        ext A; simp only [ordP, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsN : (∑ A ∈ S5U, if A ∈ ordN then (1 : ℤ) else 0) = (ordN.card : ℤ) := by
      have hflt : S5U.filter (fun A => A ∈ ordN) = ordN := by
        ext A; simp only [ordN, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsM : (∑ A ∈ S5U, if A ∈ ordM then (1 : ℤ) else 0) = (ordM.card : ℤ) := by
      have hflt : S5U.filter (fun A => A ∈ ordM) = ordM := by
        ext A; simp only [ordM, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsP, hsN, hsM] at hsum0
    have hPN_eq_M : PU U + NU U = MU U := by omega
    let ordM_neg := S5U.filter (fun A => zCoeff f A = -1 ∧ zCoeff f (U \ A) = 1)
    let ordM_pos := S5U.filter (fun A => zCoeff f A = 1 ∧ zCoeff f (U \ A) = -1)
    have hM_split : ordM.card = ordM_neg.card + ordM_pos.card := by
      have hd : Disjoint ordM_neg ordM_pos := by
        rw [Finset.disjoint_left]; intro A h1' h2'
        have a := (Finset.mem_filter.mp h1').2.1; have b := (Finset.mem_filter.mp h2').2.1; omega
      have hu : ordM_neg ∪ ordM_pos = ordM := by
        ext A; simp only [ordM_neg, ordM_pos, ordM, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim (fun ⟨hA, h1, h2⟩ => ⟨hA, Or.inr ⟨h1, h2⟩⟩) (fun ⟨hA, h1, h2⟩ => ⟨hA, Or.inl ⟨h1, h2⟩⟩),
               fun ⟨hA, hor⟩ => hor.elim (fun h => Or.inr ⟨hA, h⟩) (fun h => Or.inl ⟨hA, h⟩)⟩
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hM_symm : ordM_neg.card = ordM_pos.card := by
      have himg : ordM_neg.image (fun A => U \ A) = ordM_pos := by
        ext B; simp only [ordM_neg, ordM_pos, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨A, ⟨hAS, ha, hb⟩, rfl⟩; exact ⟨hcomp_mem A hAS, hb, by rw [hcomp_inv A hAS]; exact ha⟩
        · rintro ⟨hBS, hb, ha⟩; exact ⟨U \ B, ⟨hcomp_mem B hBS, ha, by rw [hcomp_inv B hBS]; exact hb⟩, hcomp_inv B hBS⟩
      rw [← himg, Finset.card_image_of_injOn]
      intro A₁ h1' A₂ h2' hEq
      have h1s := (Finset.mem_filter.mp h1').1; have h2s := (Finset.mem_filter.mp h2').1
      dsimp only at hEq; rw [← hcomp_inv A₁ h1s, ← hcomp_inv A₂ h2s, hEq]
    have hMneg_eq : ordM_neg.card = MU U := by omega
    have hdj_NM : Disjoint ordN ordM_neg := by
      rw [Finset.disjoint_left]; intro A h1' h2'
      have a := (Finset.mem_filter.mp h1').2.2; have b := (Finset.mem_filter.mp h2').2.2; omega
    have hsub_mU : ordN ∪ ordM_neg ⊆ N.filter (fun A => A ⊆ U) := by
      intro A hA
      have hAS : A ∈ S5U := (Finset.mem_union.mp hA).elim (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
      have hz : zCoeff f A = -1 := (Finset.mem_union.mp hA).elim (fun h => (Finset.mem_filter.mp h).2.1) (fun h => (Finset.mem_filter.mp h).2.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hAS).2⟩, hz⟩,
        (Finset.mem_powersetCard.mp hAS).1⟩
    have hle_mU : 2 * NU U + MU U ≤ mU U := by
      have := Finset.card_le_card hsub_mU
      rw [Finset.card_union_of_disjoint hdj_NM, hN2', hMneg_eq] at this; exact this
    exact ⟨hPN_eq_M, hle_mU, by omega⟩

  -- Step 5: Disjoint-Pair Third-Support & Unique-Third-Support Forced-Positive Corollaries!
  have hdisj_U10 : ∀ A ∈ N, ∀ B ∈ N, Disjoint A B → A ∪ B ∈ U10 := fun A hA B hB hdj =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint hdj,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2]⟩
  have hNU_ge1_of_disj : ∀ A ∈ N, ∀ B ∈ N, Disjoint A B → 1 ≤ NU (A ∪ B) := by
    intro A hA B hB hdj
    have hA5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have hB5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    have hABne : A ≠ B := fun hEq => by
      subst hEq; have h0' : A = ∅ := disjoint_self.mp hdj; rw [h0', Finset.card_empty] at hA5; omega
    refine Finset.card_pos.mpr ⟨{A, B}, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hABne⟩,
      A, B, rfl, hdj, (Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2⟩⟩
    intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hA5⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hB5⟩
  have hdisj_3rd : ∀ A ∈ N, ∀ B ∈ N, Disjoint A B → ∃ C ∈ N, C ≠ A ∧ C ≠ B ∧ C ⊆ A ∪ B := by
    intro A hA B hB hdj
    have hU := hdisj_U10 A hA B hB hdj
    have hNge1 := hNU_ge1_of_disj A hA B hB hdj
    have h3le : 3 ≤ mU (A ∪ B) := by have := (hcap (A ∪ B) hU).2.2; omega
    have hsub2 : ({A, B} : Finset (Finset (Fin 14))) ⊆ N.filter (fun X => X ⊆ A ∪ B) := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA, Finset.subset_union_left⟩
      · exact Finset.mem_filter.mpr ⟨hB, Finset.subset_union_right⟩
    have hA5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have hABne : A ≠ B := fun hEq => by
      subst hEq; have h0' : A = ∅ := disjoint_self.mp hdj; rw [h0', Finset.card_empty] at hA5; omega
    have hsdiff_pos : 0 < ((N.filter (fun X => X ⊆ A ∪ B)) \ {A, B}).card := by
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hABne]; dsimp only [mU] at h3le; omega
    obtain ⟨C, hCm⟩ := Finset.card_pos.mp hsdiff_pos
    rcases Finset.mem_sdiff.mp hCm with ⟨hCf, hCnot⟩
    rcases Finset.mem_filter.mp hCf with ⟨hCN, hCsub⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hCnot
    exact ⟨C, hCN, hCnot.1, hCnot.2, hCsub⟩
  have hdisj_D_lock : ∀ A ∈ N, ∀ B ∈ N, Disjoint A B → ((A ∪ B) ∩ D).Nonempty →
      mU (A ∪ B) = 3 ∧ PU (A ∪ B) = 0 := by
    intro A hA B hB hdj hUD
    have hU := hdisj_U10 A hA B hB hdj
    have hle3 := hmU_le3_of_D (A ∪ B) hU hUD
    have hNge1 := hNU_ge1_of_disj A hA B hB hdj
    have hP3N := (hcap (A ∪ B) hU).2.2
    omega
  have hdisj_forced_pos : ∀ A ∈ N, ∀ B ∈ N, Disjoint A B → mU (A ∪ B) = 3 →
      ∀ C ∈ N, C ≠ A → C ≠ B → C ⊆ A ∪ B → zCoeff f ((A ∪ B) \ C) = 1 := by
    intro A hA B hB hdj hm3 C hCN hCA hCB hCsub
    let U := A ∪ B
    have hU : U ∈ U10 := hdisj_U10 A hA B hB hdj
    have hU10 : U.card = 10 := (Finset.mem_powersetCard.mp hU).2
    have hNge1 : 1 ≤ NU U := hNU_ge1_of_disj A hA B hB hdj
    have hcapU := hcap U hU
    -- Since `PU U + 3 * NU U ≤ mU U = 3` and `NU U ≥ 1`, we get `NU U = 1`, `PU U = 0`, `MU U = 1`!
    have hm3' : mU U = 3 := hm3
    have hMU1 : MU U = 1 := by omega
    obtain ⟨P, hPm⟩ := Finset.card_pos.mp (by omega : 0 < MU U)
    rcases Finset.mem_filter.mp hPm with ⟨hP2, X, Y, rfl, hXYdj, hXYz⟩
    -- One of `X, Y` has `z = -1` (hence lies in `N.filter (⊆ U) = {A, B, C}`) and the other has `z = 1`!
    -- Wait: the one with `z = -1` CANNOT be `A` (since `U \ A = B` has `z = -1`, not `+1`) and CANNOT be `B`!
    -- Therefore it MUST be `C`, and its complement `U \ C` MUST be the one with `z = 1`!!
    have hXS5U : X ∈ Finset.powersetCard 5 U := (Finset.mem_powersetCard.mp hP2).1 (Finset.mem_insert_self X {Y})
    have hYS5U : Y ∈ Finset.powersetCard 5 U := (Finset.mem_powersetCard.mp hP2).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self Y))
    have hX5 := (Finset.mem_powersetCard.mp hXS5U).2; have hY5 := (Finset.mem_powersetCard.mp hYS5U).2
    have hXsub := (Finset.mem_powersetCard.mp hXS5U).1; have hYsub := (Finset.mem_powersetCard.mp hYS5U).1
    have hXYun : X ∪ Y = U := Finset.eq_of_subset_of_card_le (Finset.union_subset hXsub hYsub)
      (by rw [Finset.card_union_of_disjoint hXYdj, hX5, hY5, hU10])
    have hYeq : Y = U \ X := by rw [← hXYun, Finset.union_sdiff_cancel_left hXYdj]
    have hXeq : X = U \ Y := by rw [← hXYun, Finset.union_sdiff_cancel_right hXYdj]
    have hA5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have hABne : A ≠ B := fun hEq => by
      subst hEq; have h0' : A = ∅ := disjoint_self.mp hdj; rw [h0', Finset.card_empty] at hA5; omega
    have hNflt_eq : N.filter (fun Z => Z ⊆ U) = {A, B, C} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hA, Finset.subset_union_left⟩
        · exact Finset.mem_filter.mpr ⟨hB, Finset.subset_union_right⟩
        · exact Finset.mem_filter.mpr ⟨hCN, hCsub⟩
      · rw [Finset.card_insert_of_notMem (by simp [hABne, hCA.symm]),
            Finset.card_insert_of_notMem (by simp [hCB.symm]), Finset.card_singleton]
        exact le_of_eq hm3
    have hcheck : ∀ Z W : Finset (Fin 14), Z ∈ Finset.powersetCard 5 U → W = U \ Z →
        zCoeff f Z = -1 → zCoeff f W = 1 → zCoeff f (U \ C) = 1 := by
      intro Z W hZ5U hWeq hzZ hzW
      have hZN : Z ∈ N.filter (fun T => T ⊆ U) := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hZ5U).2⟩, hzZ⟩,
         (Finset.mem_powersetCard.mp hZ5U).1⟩
      rw [hNflt_eq] at hZN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZN
      rcases hZN with rfl | rfl | rfl
      · have hW_eq_B : W = B := by rw [hWeq]; exact Finset.union_sdiff_cancel_left hdj
        have hzB := (Finset.mem_filter.mp hB).2; rw [hW_eq_B] at hzW; omega
      · have hW_eq_A : W = A := by rw [hWeq]; exact Finset.union_sdiff_cancel_right hdj
        have hzA := (Finset.mem_filter.mp hA).2; rw [hW_eq_A] at hzW; omega
      · rw [← hWeq]; exact hzW
    rcases hXYz with ⟨hzX1, hzYm1⟩ | ⟨hzXm1, hzY1⟩
    · exact hcheck Y X hYS5U hXeq hzYm1 hzX1
    · exact hcheck X Y hXS5U hYeq hzXm1 hzY1

  exact ⟨hmU_le4, hmU_le3_of_D, hsum_mU, hsum_rv2_ge38, hsum_mU2_ge240, hzero_ge117,
         hcap, hdisj_3rd, hdisj_D_lock, hdisj_forced_pos⟩

/-! ### Part 3: Full Unconditional `S_2 = 91` (`N_0 = 0`) Anomaly-Budget Bounds (`M4`) -/

/-- For any self-dual `(14, 5)` Boolean function on `S_2 = 91` with no clean pair (`N_0 = 0`),
weighting `P_{+2}` by `1` and all other anomalous supports by `2` yields the full unconditional
linear inequality:
  `5 * p + 7 * n_3 + 10 * n_1 + 20 * h_5 + 27 * h_3 + 30 * h_1 ≤ 49`,
where `h_r` counts higher-slack anomalies (`r_T ≥ 6`) of odd degree `r ∈ {1, 3, 5}`.
In particular: `p ≤ 9`, `n_3 ≤ 7`, `n_1 ≤ 4`, and `h_1 + h_3 + h_5 ≤ 2` unconditionally! -/
theorem s2_eq_91_no_clean_pair_full_anomaly_bounds_raw
    (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : layerTrueCard f 2 = 91)
    (hno_clean : ∀ i j : Fin 14, i ≠ j → pairSlack f i j ≠ 0) :
    let p : ℕ := (subsetsLe5.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card
    let n3 : ℕ := (subsetsLe5.filter (fun T => T.card = 3 ∧ coeffSlack f T = 2)).card
    let n1 : ℕ := (subsetsLe5.filter (fun T => T.card = 1 ∧ coeffSlack f T = 2)).card
    let h5 : ℕ := (subsetsLe5.filter (fun T => T.card = 5 ∧ 6 ≤ coeffSlack f T)).card
    let h3 : ℕ := (subsetsLe5.filter (fun T => T.card = 3 ∧ 6 ≤ coeffSlack f T)).card
    let h1c : ℕ := (subsetsLe5.filter (fun T => T.card = 1 ∧ 6 ≤ coeffSlack f T)).card
    5 * p + 7 * n3 + 10 * n1 + 20 * h5 + 27 * h3 + 30 * h1c ≤ 49 ∧
    p ≤ 9 ∧ n3 ≤ 7 ∧ n1 ≤ 4 ∧ h1c + h3 + h5 ≤ 2 := by
  classical
  dsimp only
  have hR28 : ∑ T ∈ subsetsLe5, coeffSlack f T = 28 := by
    rw [sum_coeffSlack_eq_spectralSlack f]
    have hR := self_dual_slack_eq f hdeg h0 h1 hsd
    rw [hs2] at hR; norm_num at hR; exact hR
  have hall_iso : ∀ i : Fin 14, defectDeg f i = 0 := by
    intro a; by_contra hne
    have hex_b : ∃ b ∈ Finset.univ.erase a, f (fun r => decide (r = a ∨ r = b)) = false := by
      by_contra hnb; push_neg at hnb
      apply hne; unfold defectDeg
      apply Finset.sum_eq_zero; intro b hb; rw [if_neg (hnb b hb)]
    obtain ⟨b, hb_er, hfab⟩ := hex_b
    have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
    let x₀ : Fin 14 → Bool := fun r => decide (r = a ∨ r = b)
    let L2all := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)
    let L2true := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)
    have hcard91 : L2all.card = 91 := by
      have hbij : L2all.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))).card := by
        refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
        · intro S hS; refine ⟨indicator S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, supportOf_indicator S⟩
          change (supportOf (indicator S)).card = 2; rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    have hx₀_all : x₀ ∈ L2all := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hs : Finset.univ.filter (fun i : Fin 14 => x₀ i = true) = {a, b} := by ext i; simp [x₀]
      rw [hs, Finset.card_pair hba.symm]
    have hx₀_not : x₀ ∉ L2true := fun hm => by
      have ht := (Finset.mem_filter.mp hm).2.2; rw [hfab] at ht; exact Bool.false_ne_true ht
    have hsub : L2true ⊆ L2all.erase x₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hx₀_not (h ▸ hx), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx₀_all, hcard91] at hle
    change L2true.card = 91 at hs2; omega
  -- Self-duality forces every even-size `T ∈ subsetsLe5` to have `zCoeff f T = 0` and `coeffSlack f T = 0`!
  have heven_cs0 : ∀ T ∈ subsetsLe5, Even T.card → coeffSlack f T = 0 := by
    intro T hT hev
    have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hT).2
    have hz0 : zCoeff f T = 0 := zCoeff_eq_zero_of_self_dual_even f hdeg hsd hT5 hev
    unfold coeffSlack
    rcases hev with ⟨m, hm⟩
    have hm_le : m ≤ 2 := by omega
    interval_cases m <;> simp [hm, hz0]
  -- Nonzero `coeffSlack` is either `= 2` or `≥ 6`!
  have hcs_2_or_6 : ∀ T ∈ subsetsLe5, coeffSlack f T ≠ 0 → coeffSlack f T = 2 ∨ 6 ≤ coeffSlack f T := by
    intro T hT hne
    unfold coeffSlack at hne ⊢
    by_cases h1' : T.card = 1
    · simp only [h1', ↓reduceIte] at hne ⊢
      have hne1 : zCoeff f T ≠ 1 := fun h => hne (by rw [h]; norm_num)
      have hne2 : zCoeff f T ≠ 2 := fun h => hne (by rw [h]; norm_num)
      by_cases h0' : zCoeff f T = 0; · left; rw [h0']; norm_num
      by_cases h3' : zCoeff f T = 3; · left; rw [h3']; norm_num
      right
      have hbd : zCoeff f T ≤ -1 ∨ 4 ≤ zCoeff f T := by omega
      rcases hbd with hlt | hgt <;> nlinarith
    · by_cases h23 : T.card = 2 ∨ T.card = 3
      · simp only [h1', h23, ↓reduceIte] at hne ⊢
        have hne0 : zCoeff f T ≠ 0 := fun h => hne (by rw [h]; norm_num)
        have hnem1 : zCoeff f T ≠ -1 := fun h => hne (by rw [h]; norm_num)
        by_cases h1v : zCoeff f T = 1; · left; rw [h1v]; norm_num
        by_cases hm2 : zCoeff f T = -2; · left; rw [hm2]; norm_num
        right
        have hbd : zCoeff f T ≤ -3 ∨ 2 ≤ zCoeff f T := by omega
        rcases hbd with hlt | hgt <;> nlinarith
      · by_cases h45 : T.card = 4 ∨ T.card = 5
        · simp only [h1', h23, h45, ↓reduceIte] at hne ⊢
          have hne0 : zCoeff f T ≠ 0 := fun h => hne (by rw [h]; norm_num)
          have hne1 : zCoeff f T ≠ 1 := fun h => hne (by rw [h]; norm_num)
          by_cases hm1 : zCoeff f T = -1; · left; rw [hm1]; norm_num
          by_cases h2v : zCoeff f T = 2; · left; rw [h2v]; norm_num
          right
          have hbd : zCoeff f T ≤ -2 ∨ 3 ≤ zCoeff f T := by omega
          rcases hbd with hlt | hgt <;> nlinarith
        · simp only [h1', h23, h45, ↓reduceIte] at hne; exact absurd rfl hne
  let w : Finset (Fin 14) → ℤ := fun T =>
    if coeffSlack f T = 0 then 0 else if T.card = 5 ∧ zCoeff f T = 2 then 1 else 2
  let Pairs : Finset (Finset (Fin 14)) := Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))
  have hpair_ge2 : ∀ e ∈ Pairs, (2 : ℤ) ≤ ∑ T ∈ subsetsLe5.filter (fun T => e ⊆ T), w T := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    have hflt_ab : subsetsLe5.filter (fun T => ({a, b} : Finset (Fin 14)) ⊆ T) =
        subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T) := by
      ext T; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hT, hs⟩; exact ⟨hT, hs (Finset.mem_insert_self a {b}), hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
      · rintro ⟨hT, ha, hb⟩; exact ⟨hT, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
    rw [hflt_ab]
    let Aab := (subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T)).filter (fun T => coeffSlack f T ≠ 0)
    have hAab_ne : Aab.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply hno_clean a b hab; unfold pairSlack
      apply Finset.sum_eq_zero; intro T hT; by_contra hcs
      have : T ∈ Aab := Finset.mem_filter.mpr ⟨hT, hcs⟩
      rw [hem] at this; exact Finset.notMem_empty T this
    have hsum_Aab : ∑ T ∈ subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T), w T = ∑ T ∈ Aab, w T := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro T hT hnot; simp only [Aab, Finset.mem_filter, not_and, not_not] at hnot
      have h0' : coeffSlack f T = 0 := hnot (Finset.mem_filter.mp hT)
      simp [w, h0']
    rw [hsum_Aab]
    by_cases hge2 : 2 ≤ Aab.card
    · calc (2 : ℤ) ≤ (Aab.card : ℤ) := by exact_mod_cast hge2
        _ = ∑ _T ∈ Aab, (1 : ℤ) := by simp
        _ ≤ ∑ T ∈ Aab, w T := Finset.sum_le_sum (fun T hT => by
              have hcs := (Finset.mem_filter.mp hT).2
              dsimp only [w]; rw [if_neg hcs]; split_ifs <;> omega)
    · have h1c : Aab.card = 1 := by have := Finset.card_pos.mpr hAab_ne; omega
      obtain ⟨Tstar, hTsEq⟩ := Finset.card_eq_one.mp h1c
      rw [hTsEq, Finset.sum_singleton]
      have hTsA : Tstar ∈ Aab := hTsEq ▸ Finset.mem_singleton_self Tstar
      have hTscs : coeffSlack f Tstar ≠ 0 := (Finset.mem_filter.mp hTsA).2
      have hTsm : Tstar ∈ subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T) := (Finset.mem_filter.mp hTsA).1
      dsimp only [w]; rw [if_neg hTscs]
      by_cases hpos2 : Tstar.card = 5 ∧ zCoeff f Tstar = 2
      · exfalso
        have hps2 : pairSlack f a b = 2 := by
          unfold pairSlack
          rw [Finset.sum_eq_single Tstar]
          · unfold coeffSlack; simp only [hpos2.1, hpos2.2]; norm_num
          · intro T hT hne; by_contra hcs
            have : T ∈ Aab := Finset.mem_filter.mpr ⟨hT, hcs⟩
            rw [hTsEq, Finset.mem_singleton] at this; exact hne this
          · intro hn; exact absurd hTsm hn
        exact isolated_r2_pair_no_deg5_pos2_anomaly_proof f hdeg h0 h1 hsd hab
          (hall_iso a) (hall_iso b) hps2 Tstar hpos2.1
          (Finset.mem_filter.mp hTsm).2.1 (Finset.mem_filter.mp hTsm).2.2 hpos2.2
      · rw [if_neg hpos2]
  have h182 : (182 : ℤ) ≤ ∑ T ∈ subsetsLe5, w T * ((Nat.choose T.card 2 : ℕ) : ℤ) := by
    have hPairs91 : (Pairs.card : ℤ) = 91 := by
      have : Pairs.card = 91 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
      exact_mod_cast this
    calc (182 : ℤ) = ∑ _e ∈ Pairs, (2 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, hPairs91]; norm_num
      _ ≤ ∑ e ∈ Pairs, ∑ T ∈ subsetsLe5.filter (fun T => e ⊆ T), w T := Finset.sum_le_sum hpair_ge2
      _ = ∑ T ∈ subsetsLe5, ∑ e ∈ Pairs, if e ⊆ T then w T else 0 := by
            simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      _ = ∑ T ∈ subsetsLe5, w T * ((Nat.choose T.card 2 : ℕ) : ℤ) := by
            apply Finset.sum_congr rfl; intro T _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hflt : Pairs.filter (fun e => e ⊆ T) = Finset.powersetCard 2 T := by
              ext e; simp [Pairs, Finset.mem_powersetCard, and_comm]
            rw [hflt, Finset.card_powersetCard]; ring
  -- Termwise sharpened upper bound:
  --   `w(T) * C(|T|, 2) ≤ 10 * r_T - pen(T)`
  -- where `pen(T) = 10*(p) + 14*(n3) + 20*(n1) + 40*(h5) + 54*(h3) + 60*(h1c)`!
  let pen : Finset (Fin 14) → ℤ := fun T =>
    (if T.card = 5 ∧ zCoeff f T = 2 then 10 else 0) +
    (if T.card = 3 ∧ coeffSlack f T = 2 then 14 else 0) +
    (if T.card = 1 ∧ coeffSlack f T = 2 then 20 else 0) +
    (if T.card = 5 ∧ 6 ≤ coeffSlack f T then 40 else 0) +
    (if T.card = 3 ∧ 6 ≤ coeffSlack f T then 54 else 0) +
    (if T.card = 1 ∧ 6 ≤ coeffSlack f T then 60 else 0)
  have hterm_ub : ∀ T ∈ subsetsLe5, w T * ((Nat.choose T.card 2 : ℕ) : ℤ) + pen T ≤ 10 * coeffSlack f T := by
    intro T hT
    have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hT).2
    by_cases hcs : coeffSlack f T = 0
    · have hp_no : ¬ (T.card = 5 ∧ zCoeff f T = 2) := fun ⟨h5, hz2⟩ => by
        unfold coeffSlack at hcs; simp only [h5, hz2] at hcs; norm_num at hcs
      dsimp only [w, pen]; simp only [hcs, ↓reduceIte, hp_no]; norm_num
    · have hodd : T.card = 1 ∨ T.card = 3 ∨ T.card = 5 := by
        rcases Nat.even_or_odd T.card with he | ho
        · exact absurd (heven_cs0 T hT he) hcs
        · rcases ho with ⟨k, hk⟩; have : k ≤ 2 := by omega
          interval_cases k <;> omega
      rcases hcs_2_or_6 T hT hcs with hcs2 | hcs6
      · rcases hodd with hc1 | hc3 | hc5
        · dsimp only [w, pen]; rw [if_neg hcs]; simp [hc1, hcs2]
        · dsimp only [w, pen]; rw [if_neg hcs]; simp [hc3, hcs2]
        · dsimp only [w, pen]; rw [if_neg hcs]
          have h52 : ((Nat.choose 5 2 : ℕ) : ℤ) = 10 := by decide
          by_cases hz2 : zCoeff f T = 2
          · simp [hc5, hz2, hcs2, h52]
          · simp [hc5, hz2, hcs2, h52]
      · rcases hodd with hc1 | hc3 | hc5
        · dsimp only [w, pen]; rw [if_neg hcs]; simp [hc1, hcs6]; omega
        · dsimp only [w, pen]; rw [if_neg hcs]; have h32 : ((Nat.choose 3 2 : ℕ) : ℤ) = 3 := (by decide); simp [hc3, hcs6, h32]; omega
        · have hz2_no : zCoeff f T ≠ 2 := fun hz2 => by
            unfold coeffSlack at hcs6; simp only [hc5, hz2] at hcs6; norm_num at hcs6
          have h52 : ((Nat.choose 5 2 : ℕ) : ℤ) = 10 := by decide
          dsimp only [w, pen]; rw [if_neg hcs]; simp [hc5, hz2_no, hcs6, h52]; omega
  have hsum_ub := Finset.sum_le_sum hterm_ub
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hR28] at hsum_ub
  have hpen_sum : ∑ T ∈ subsetsLe5, pen T =
      10 * ((subsetsLe5.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card : ℤ) +
      14 * ((subsetsLe5.filter (fun T => T.card = 3 ∧ coeffSlack f T = 2)).card : ℤ) +
      20 * ((subsetsLe5.filter (fun T => T.card = 1 ∧ coeffSlack f T = 2)).card : ℤ) +
      40 * ((subsetsLe5.filter (fun T => T.card = 5 ∧ 6 ≤ coeffSlack f T)).card : ℤ) +
      54 * ((subsetsLe5.filter (fun T => T.card = 3 ∧ 6 ≤ coeffSlack f T)).card : ℤ) +
      60 * ((subsetsLe5.filter (fun T => T.card = 1 ∧ 6 ≤ coeffSlack f T)).card : ℤ) := by
    dsimp only [pen]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hpen_sum] at hsum_ub
  omega

end DegreeSensitivity
