module

public import DegreeSensitivity.CleanPairRigidity

@[expose] public section

/-!
# Multi-Pair Clean Rigidity & Intersecting Manifold Link Compatibility (Tier-9 Track A)

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of three structural
multi-pair theorems for pointwise self-dual normalized `(14, 5)` Boolean functions:

1. **`s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies_raw`**:
   When `S_2(f) = 90` (`e = 1`, `R = 16`, `12` isolated vertices `I`), EITHER:
   - *(Branch A)* there exist three pairwise distinct isolated coordinates `i, j, k ∈ I`
     sharing two intersecting clean pairs `R_{ij} = 0` and `R_{ik} = 0`; OR
   - *(Branch B, unconditional)* there are **exact 8 anomalous Fourier coefficients**,
     every anomalous coefficient has minimal slack `r_T = 2`, their total incidence on `I`
     satisfies `∑_{T ∈ anom} |T ∩ I| ≥ 36`, and the odd-degree counts satisfy
     `2 * n_1 + n_3 ≤ 2` (`n_1 ≤ 1`, `n_3 ≤ 2`, `n_5 ≥ 6`);
     AND *(Branch B, conditional corollary under Full Anomaly Coverage `∀ v, ∃ T ∈ anom, v ∈ T`)*
     we further get `n_1 = 0 ∧ n_3 ≤ 1 ∧ 7 ≤ n_5`.

2. **`intersecting_clean_pair_link_compatibility_raw`**:
   Whenever three pairwise distinct isolated coordinates `i, j, k` satisfy `R_{ij} = 0` and
   `R_{ik} = 0`, the link graph `link_{K_{ij}}(k)` of `k` in the 2-manifold `K_{ij}` is
   **identically equal** to the link graph `link_{K_{ik}}(j)` of `j` in the 2-manifold `K_{ik}`:
   the common link has edge count in `{0, 4, 5}`, and every vertex has degree `0` or `2`
   (empty, `C_4`, or `C_5`).

3. **`s2_eq_91_low_anomaly_pair_count_raw`**:
   When `S_2(f) = 91` (`e = 0`, `R = 28`), let `N_0` and `N_2` denote the numbers of unordered
   pairs `{i, j}` with `R_{ij} = 0` and `R_{ij} = 2` respectively. Then unconditionally:
   - `2 * N_0 + N_2 ≥ 42`,
   - `N_0 + N_2 ≥ 21`,
   - there exists a coordinate `i : Fin 14` incident to at least `3` low-anomaly pairs (`R_{ij} ≤ 2`),
   - and if `N_0 = 0`, there exists a coordinate `i : Fin 14` incident to at least `6` pairs with `R_{ij} = 2`.
-/

namespace DegreeSensitivity

open scoped BigOperators

private lemma card_filter_add_card_filter_not_mp {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hun : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hun]

/-! ### Helper: `S_2(f) = 90` Isolated Vertex Count & Self-Dual Odd Support -/

private lemma s2_eq_90_isolated_card (f : BooleanFun 14)
    (hs2 : layerTrueCard f 2 = 90) :
    (Finset.univ.filter (fun k : Fin 14 => defectDeg f k = 0)).card = 12 ∧
    (Finset.univ.filter (fun k : Fin 14 => defectDeg f k ≠ 0)).card = 2 := by
  classical
  have hord :
      (∑ i : Fin 14, ∑ k : Fin 14,
        if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) =
      2 * (layerTrueCard f 2 : ℤ) := by
    let P := Finset.univ.filter (fun p : Fin 14 × Fin 14 =>
      p.1 ≠ p.2 ∧ f (fun j => decide (j = p.1 ∨ j = p.2)) = true)
    let L2 := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)
    have hcard_eq : P.card = 2 * L2.card := by
      rw [Finset.card_eq_sum_ones]
      have hbij :
          ∑ _ ∈ P, 1 =
          ∑ x ∈ L2, ∑ _ ∈ P.filter (fun p => (fun j => decide (j = p.1 ∨ j = p.2)) = x), 1 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 14 × Fin 14 => fun j => decide (j = p.1 ∨ j = p.2))
          (t := L2)]
        intro p hp
        simp only [P, L2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hsupp : Finset.univ.filter (fun j : Fin 14 => decide (j = p.1 ∨ j = p.2) = true) = {p.1, p.2} := by
          ext j; simp
        rw [hsupp, Finset.card_pair hp.1]
        exact ⟨rfl, hp.2⟩
      rw [hbij]
      have h2 : ∀ x ∈ L2,
          ∑ _ ∈ P.filter (fun p => (fun j => decide (j = p.1 ∨ j = p.2)) = x), 1 = 2 := by
        intro x hx
        simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hx.1
        have hfib : P.filter (fun p => (fun j => decide (j = p.1 ∨ j = p.2)) = x) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hne, _⟩, hfun⟩
            have hu : u = a ∨ u = b := by
              have : u ∈ ({a, b} : Finset (Fin 14)) := by
                rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ u, by rw [← hfun]; simp⟩
              simpa using this
            have hv : v = a ∨ v = b := by
              have : v ∈ ({a, b} : Finset (Fin 14)) := by
                rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ v, by rw [← hfun]; simp⟩
              simpa using this
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl hne
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hne
          · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
            · rw [hu, hv]
              have hfun : (fun j : Fin 14 => decide (j = a ∨ j = b)) = x := by
                funext j
                have : j ∈ ({a, b} : Finset (Fin 14)) ↔ x j = true := by rw [← hset]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                cases hxj : x j <;> simp_all
              exact ⟨⟨hab, hfun.symm ▸ hx.2⟩, hfun⟩
            · rw [hu, hv]
              have hfun : (fun j : Fin 14 => decide (j = b ∨ j = a)) = x := by
                funext j
                have : j ∈ ({a, b} : Finset (Fin 14)) ↔ x j = true := by rw [← hset]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                cases hxj : x j <;> simp_all [or_comm]
              exact ⟨⟨hab.symm, hfun.symm ▸ hx.2⟩, hfun⟩
        rw [hfib, Finset.sum_const, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
        norm_num
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcast :
        (∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) =
        (P.card : ℤ) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcast, hcard_eq]; push_cast; rfl
  have hsum_ddeg : ∑ k : Fin 14, defectDeg f k = 2 := by
    have hdef : ∑ i : Fin 14, defectDeg f i =
        ∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      unfold defectDeg
      rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, trivial⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1.symm, h2⟩⟩
    have htot :
        (∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) +
        (∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) = 182 := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin 14,
          (∑ k : Fin 14, if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) +
          (∑ k : Fin 14, if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) = 13 := by
        intro i; rw [← Finset.sum_add_distrib]
        calc ∑ k : Fin 14, ((if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) +
                (if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0))
            = ∑ k : Fin 14, if i ≠ k then (1 : ℤ) else 0 := by
              apply Finset.sum_congr rfl; intro k _
              by_cases hik : i ≠ k
              · cases f (fun j => decide (j = i ∨ j = k)) <;> simp [hik]
              · simp [hik]
          _ = 13 := by
              rw [← Finset.sum_filter]
              have hfilt : Finset.univ.filter (fun k : Fin 14 => i ≠ k) = Finset.univ.erase i := by
                ext k; simp [ne_comm]
              rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]; norm_num
      simp_rw [hinner]; norm_num
    have h90 : (2 : ℤ) * (90 : ℕ) = 180 := by norm_num
    rw [hord, hs2, h90] at htot
    rw [hdef]; linarith
  let Iso := Finset.univ.filter (fun k : Fin 14 => defectDeg f k = 0)
  let D := Finset.univ.filter (fun k : Fin 14 => defectDeg f k ≠ 0)
  have hD_le2 : D.card ≤ 2 := by
    have h1 : (D.card : ℤ) ≤ ∑ k ∈ D, defectDeg f k := by
      calc (D.card : ℤ) = ∑ _ ∈ D, (1 : ℤ) := by simp
        _ ≤ ∑ k ∈ D, defectDeg f k := Finset.sum_le_sum (fun k hk => by
            have hne := (Finset.mem_filter.mp hk).2
            have hnn : 0 ≤ defectDeg f k := Finset.sum_nonneg (fun _ _ => by split_ifs <;> omega)
            omega)
    have h2 : ∑ k ∈ D, defectDeg f k ≤ 2 := by
      rw [← hsum_ddeg]
      exact Finset.sum_le_univ_sum_of_nonneg (fun k =>
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> omega))
    omega
  have hD_ge2 : 2 ≤ D.card := by
    have hex_u : ∃ u : Fin 14, 0 < defectDeg f u := by
      by_contra hno; push Not at hno
      have hle0 : ∑ k : Fin 14, defectDeg f k ≤ 0 := Finset.sum_nonpos (fun k _ => hno k)
      omega
    obtain ⟨u, hu⟩ := hex_u
    have hex_v : ∃ v ∈ Finset.univ.erase u, f (fun j => decide (j = u ∨ j = v)) = false := by
      by_contra hno; push Not at hno
      have h0 : defectDeg f u = 0 := by
        unfold defectDeg; apply Finset.sum_eq_zero; intro v hv
        have htrue := hno v hv
        cases hfv : f (fun j => decide (j = u ∨ j = v))
        · exact absurd hfv htrue
        · rfl
      omega
    obtain ⟨v, hv_er, hv_false⟩ := hex_v
    have hvu : v ≠ u := Finset.ne_of_mem_erase hv_er
    have hv_pos : 1 ≤ defectDeg f v := by
      unfold defectDeg
      have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩
      have hterm : (if f (fun j => decide (j = v ∨ j = u)) = false then (1 : ℤ) else 0) = 1 := by
        have hfun : (fun j : Fin 14 => decide (j = v ∨ j = u)) = (fun j => decide (j = u ∨ j = v)) := by
          funext j; simp [or_comm]
        rw [hfun, hv_false]; rfl
      calc (1 : ℤ) = (if f (fun j => decide (j = v ∨ j = u)) = false then (1 : ℤ) else 0) := hterm.symm
        _ ≤ ∑ k ∈ Finset.univ.erase v, if f (fun j => decide (j = v ∨ j = k)) = false then (1 : ℤ) else 0 :=
            Finset.single_le_sum (f := fun k => if f (fun j => decide (j = v ∨ j = k)) = false then (1 : ℤ) else 0)
              (fun _ _ => by split_ifs <;> omega) hu_mem
    have hsub : ({u, v} : Finset (Fin 14)) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
      · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hvu.symm] at h2
    exact h2
  have hD_eq2 : D.card = 2 := by omega
  have hpart : Iso.card + D.card = 14 := by
    have := card_filter_add_card_filter_not_mp (Finset.univ : Finset (Fin 14)) (fun k : Fin 14 => defectDeg f k = 0)
    simpa [Iso, D] using this
  exact ⟨show Iso.card = 12 by omega, hD_eq2⟩

private lemma self_dual_anom_odd_card (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    {T : Finset (Fin 14)} (hT5 : T ∈ subsetsLe5) (hcs : coeffSlack f T ≠ 0) :
    T.card = 1 ∨ T.card = 3 ∨ T.card = 5 := by
  have hle5 : T.card ≤ 5 := (Finset.mem_filter.mp hT5).2
  by_cases hev : Even T.card
  · exfalso
    have hz0 : zCoeff f T = 0 := zCoeff_eq_zero_of_self_dual_even f hdeg hsd hle5 hev
    apply hcs
    unfold coeffSlack
    rw [hz0]
    have hne1 : T.card ≠ 1 := by obtain ⟨k, hk⟩ := hev; omega
    rw [if_neg hne1]
    split_ifs <;> ring
  · have hodd : T.card % 2 = 1 := by
      rcases Nat.even_or_odd T.card with h | ⟨k, hk⟩
      · exact absurd h hev
      · omega
    omega

/-! ### Part 1: `S_2 = 90` Intersecting Clean-Pair Dichotomy -/

theorem s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies_proof (f : BooleanFun 14)
    (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : layerTrueCard f 2 = 90) :
    let Iso := Finset.univ.filter (fun k : Fin 14 => defectDeg f k = 0)
    let anom := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
    (∃ i j k : Fin 14, i ∈ Iso ∧ j ∈ Iso ∧ k ∈ Iso ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ pairSlack f i j = 0 ∧ pairSlack f i k = 0) ∨
    (anom.card = 8 ∧
     (∀ T ∈ anom, coeffSlack f T = 2) ∧
     36 ≤ (∑ T ∈ anom, (T ∩ Iso).card) ∧
     2 * (anom.filter (fun T => T.card = 1)).card + (anom.filter (fun T => T.card = 3)).card ≤ 2 ∧
     ((∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
       (anom.filter (fun T => T.card = 1)).card = 0 ∧
       (anom.filter (fun T => T.card = 3)).card ≤ 1 ∧
       7 ≤ (anom.filter (fun T => T.card = 5)).card)) := by
  classical
  dsimp only
  set Iso := Finset.univ.filter (fun k : Fin 14 => defectDeg f k = 0)
  set anom := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
  by_cases hA : ∃ i j k : Fin 14, i ∈ Iso ∧ j ∈ Iso ∧ k ∈ Iso ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ pairSlack f i j = 0 ∧ pairSlack f i k = 0
  · exact Or.inl hA
  · right
    push Not at hA
    have hslack : spectralSlack f = 16 := by
      have h := self_dual_slack_eq f hdeg h0 h1 hsd
      rw [hs2] at h; omega
    obtain ⟨hIso12, hD2⟩ := s2_eq_90_isolated_card f hs2
    have hdeg_ge3 : ∀ i ∈ Iso, 3 ≤ (anom.filter (fun T => i ∈ T)).card := by
      intro i hi
      let cleanI := (Iso.erase i).filter (fun j => pairSlack f i j = 0)
      have hclean_le1 : cleanI.card ≤ 1 := by
        by_contra hgt1
        have hge2 : 1 < cleanI.card := by omega
        obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hge2
        have hj_er := (Finset.mem_filter.mp hj).1
        have hk_er := (Finset.mem_filter.mp hk).1
        exact hA i j k hi (Finset.mem_of_mem_erase hj_er) (Finset.mem_of_mem_erase hk_er)
          (Finset.ne_of_mem_erase hj_er).symm (Finset.ne_of_mem_erase hk_er).symm hjk
          (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
      let covI := (Iso.erase i).filter (fun j => pairSlack f i j ≠ 0)
      have hcov_ge10 : 10 ≤ covI.card := by
        have hpart := card_filter_add_card_filter_not_mp (Iso.erase i) (fun j => pairSlack f i j = 0)
        have her11 : (Iso.erase i).card = 11 := by rw [Finset.card_erase_of_mem hi, hIso12]
        change cleanI.card + covI.card = (Iso.erase i).card at hpart
        omega
      let Si := anom.filter (fun T => i ∈ T)
      have hsub : covI ⊆ Si.biUnion (fun T => T.erase i) := by
        intro j hj
        have hj_er := (Finset.mem_filter.mp hj).1
        have hij : j ≠ i := Finset.ne_of_mem_erase hj_er
        have hps_ne : pairSlack f i j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hexT : ∃ T ∈ anom, i ∈ T ∧ j ∈ T := by
          by_contra hnone; push Not at hnone
          apply hps_ne; unfold pairSlack; apply Finset.sum_eq_zero; intro T hT
          have hT5 := (Finset.mem_filter.mp hT).1
          have hTij := (Finset.mem_filter.mp hT).2
          by_contra hcs
          exact hnone T (Finset.mem_filter.mpr ⟨hT5, hcs⟩) hTij.1 hTij.2
        obtain ⟨T, hTan, hiT, hjT⟩ := hexT
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hTan, hiT⟩,
          Finset.mem_erase.mpr ⟨hij, hjT⟩⟩
      have hcard_le : covI.card ≤ 4 * Si.card := by
        calc covI.card
            ≤ (Si.biUnion (fun T => T.erase i)).card := Finset.card_le_card hsub
          _ ≤ ∑ T ∈ Si, (T.erase i).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ Si, 4 := Finset.sum_le_sum (fun T hT => by
                have hTan := (Finset.mem_filter.mp hT).1
                have hiT := (Finset.mem_filter.mp hT).2
                have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hTan).1).2
                rw [Finset.card_erase_of_mem hiT]; omega)
          _ = 4 * Si.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      change 3 ≤ Si.card; omega
    have hsum_inter : 36 ≤ ∑ T ∈ anom, (T ∩ Iso).card := by
      have hcomm : ∑ T ∈ anom, (T ∩ Iso).card = ∑ i ∈ Iso, (anom.filter (fun T => i ∈ T)).card := by
        calc ∑ T ∈ anom, (T ∩ Iso).card
            = ∑ T ∈ anom, ∑ i ∈ Iso, if i ∈ T then 1 else 0 := by
              apply Finset.sum_congr rfl; intro T _
              rw [← Finset.card_filter]; apply congrArg Finset.card; ext i
              simp only [Finset.mem_inter, Finset.mem_filter]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
          _ = ∑ i ∈ Iso, ∑ T ∈ anom, if i ∈ T then 1 else 0 := Finset.sum_comm
          _ = ∑ i ∈ Iso, (anom.filter (fun T => i ∈ T)).card := by
              apply Finset.sum_congr rfl; intro i _; rw [← Finset.card_filter]
      rw [hcomm]
      calc 36 = ∑ _ ∈ Iso, 3 := by rw [Finset.sum_const, smul_eq_mul, hIso12]
        _ ≤ ∑ i ∈ Iso, (anom.filter (fun T => i ∈ T)).card := Finset.sum_le_sum hdeg_ge3
    have hsum_le_5card : ∑ T ∈ anom, T.card ≤ 5 * anom.card := by
      calc ∑ T ∈ anom, T.card
          ≤ ∑ _ ∈ anom, 5 := Finset.sum_le_sum (fun T hT =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2)
        _ = 5 * anom.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hinter_le_card : ∑ T ∈ anom, (T ∩ Iso).card ≤ ∑ T ∈ anom, T.card :=
      Finset.sum_le_sum (fun T _ => Finset.card_le_card Finset.inter_subset_left)
    have hsum_anom_eq16 : ∑ T ∈ anom, coeffSlack f T = 16 := by
      have h1 : ∑ T ∈ anom, coeffSlack f T = ∑ T ∈ subsetsLe5, coeffSlack f T := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro T hT hnot
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hT, hne⟩)
      rw [h1, sum_coeffSlack_eq_spectralSlack, hslack]
    have hanom_le8 : anom.card ≤ 8 := by
      have h2c : (2 : ℤ) * anom.card ≤ 16 := by
        calc (2 : ℤ) * anom.card = ∑ _ ∈ anom, (2 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ T ∈ anom, coeffSlack f T := Finset.sum_le_sum (fun T hT =>
              coeffSlack_ge_two_of_ne_zero f T (Finset.mem_filter.mp hT).2)
          _ = 16 := hsum_anom_eq16
      omega
    have hanom_eq8 : anom.card = 8 := by omega
    have hall_eq2 : ∀ T ∈ anom, coeffSlack f T = 2 := by
      intro T hT
      have hge2 := coeffSlack_ge_two_of_ne_zero f T (Finset.mem_filter.mp hT).2
      have hrest : 2 * ((anom.erase T).card : ℤ) ≤ ∑ U ∈ anom.erase T, coeffSlack f U := by
        calc 2 * ((anom.erase T).card : ℤ) = ∑ _ ∈ anom.erase T, (2 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ U ∈ anom.erase T, coeffSlack f U := Finset.sum_le_sum (fun U hU =>
              coeffSlack_ge_two_of_ne_zero f U (Finset.mem_filter.mp (Finset.mem_of_mem_erase hU)).2)
      have hsplit := Finset.add_sum_erase anom (fun U => coeffSlack f U) hT
      have her7 : (anom.erase T).card = 7 := by rw [Finset.card_erase_of_mem hT, hanom_eq8]
      rw [hsum_anom_eq16] at hsplit; rw [her7] at hrest; omega
    set A1 := anom.filter (fun T => T.card = 1)
    set A3 := anom.filter (fun T => T.card = 3)
    set A5 := anom.filter (fun T => T.card = 5)
    have hU : anom = A1 ∪ A3 ∪ A5 := by
      ext T; simp only [Finset.mem_union, A1, A3, A5, Finset.mem_filter]
      constructor
      · intro hT
        have hodd := self_dual_anom_odd_card f hdeg hsd
          (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2
        rcases hodd with h | h | h
        · exact Or.inl (Or.inl ⟨hT, h⟩)
        · exact Or.inl (Or.inr ⟨hT, h⟩)
        · exact Or.inr ⟨hT, h⟩
      · rintro ((h | h) | h) <;> exact h.1
    have hd13 : Disjoint A1 A3 := by
      rw [Finset.disjoint_left]; intro T h1 h3; simp only [A1, A3, Finset.mem_filter] at h1 h3; omega
    have hd135 : Disjoint (A1 ∪ A3) A5 := by
      rw [Finset.disjoint_left]; intro T h13 h5
      simp only [Finset.mem_union, A1, A3, A5, Finset.mem_filter] at h13 h5; rcases h13 with h | h <;> omega
    have hcnt : A1.card + A3.card + A5.card = 8 := by
      have := congrArg Finset.card hU
      rw [hanom_eq8, Finset.card_union_of_disjoint hd135, Finset.card_union_of_disjoint hd13] at this
      omega
    have hsum_card_eq : ∑ T ∈ anom, T.card = A1.card + 3 * A3.card + 5 * A5.card := by
      rw [hU, Finset.sum_union hd135, Finset.sum_union hd13]
      have s1 : ∑ T ∈ A1, T.card = A1.card := by
        rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2), Finset.sum_const, smul_eq_mul, mul_one]
      have s3 : ∑ T ∈ A3, T.card = 3 * A3.card := by
        rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2), Finset.sum_const, smul_eq_mul, mul_comm]
      have s5 : ∑ T ∈ A5, T.card = 5 * A5.card := by
        rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2), Finset.sum_const, smul_eq_mul, mul_comm]
      rw [s1, s3, s5]
    refine ⟨hanom_eq8, hall_eq2, hsum_inter, by omega, ?_⟩
    intro hfull
    let D := Finset.univ.filter (fun k : Fin 14 => defectDeg f k ≠ 0)
    have hsum_D : 2 ≤ ∑ T ∈ anom, (T ∩ D).card := by
      have hcomm : ∑ T ∈ anom, (T ∩ D).card = ∑ v ∈ D, (anom.filter (fun T => v ∈ T)).card := by
        calc ∑ T ∈ anom, (T ∩ D).card
            = ∑ T ∈ anom, ∑ v ∈ D, if v ∈ T then 1 else 0 := by
              apply Finset.sum_congr rfl; intro T _
              rw [← Finset.card_filter]; apply congrArg Finset.card; ext v
              simp only [Finset.mem_inter, Finset.mem_filter]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
          _ = ∑ v ∈ D, ∑ T ∈ anom, if v ∈ T then 1 else 0 := Finset.sum_comm
          _ = ∑ v ∈ D, (anom.filter (fun T => v ∈ T)).card := by
              apply Finset.sum_congr rfl; intro v _; rw [← Finset.card_filter]
      rw [hcomm]
      calc 2 = ∑ _ ∈ D, 1 := by rw [Finset.sum_const, smul_eq_mul, hD2, mul_one]
        _ ≤ ∑ v ∈ D, (anom.filter (fun T => v ∈ T)).card := Finset.sum_le_sum (fun v _ => by
            obtain ⟨T, hTan, hvT⟩ := hfull v
            exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTan, hvT⟩⟩)
    have hsplit_ID : ∀ T ∈ anom, (T ∩ Iso).card + (T ∩ D).card = T.card := by
      intro T _
      have hdisj : Disjoint (T ∩ Iso) (T ∩ D) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
      have hun : (T ∩ Iso) ∪ (T ∩ D) = T := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Iso, D, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; by_cases h0' : defectDeg f x = 0 <;> [left; right] <;> exact ⟨hx, h0'⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    have hsum_eq_split : (∑ T ∈ anom, (T ∩ Iso).card) + (∑ T ∈ anom, (T ∩ D).card) = ∑ T ∈ anom, T.card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit_ID
    have hsum_38 : 38 ≤ ∑ T ∈ anom, T.card := by omega
    exact ⟨by omega, by omega, by omega⟩

/-! ### Part 2: Intersecting Clean-Pair Link Compatibility -/

private lemma walshSign_indVec14_mp (T S : Finset (Fin 14)) :
    walshSign T (indVec14 S) = (-1 : ℤ) ^ (T ∩ S).card := by
  unfold walshSign indVec14
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  apply congrArg (fun A : Finset (Fin 14) => (-1 : ℤ) ^ A.card)
  ext i; simp only [Finset.mem_filter, Finset.mem_inter, decide_eq_true_eq]

private lemma four_second_deriv_at_k_mp (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (hsd : ∀ x : Fin 14 → Bool, f (fun m => !x m) = !(f x))
    {i j : Fin 14} (hij : i ≠ j) {S : Finset (Fin 14)} (hiS : i ∉ S) (hjS : j ∉ S) :
    4 * (hInt f (indVec14 S) - hInt f (indVec14 (insert i S)) -
         hInt f (indVec14 (insert j S)) + hInt f (indVec14 (insert i (insert j S)))) =
      ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T),
        zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card := by
  have h4 := fun x => walsh_expansion_deg5_dim14 f hdeg x
  have hcomb :
      4 * (16 * hInt f (indVec14 S) - 16 * hInt f (indVec14 (insert i S)) -
           16 * hInt f (indVec14 (insert j S)) + 16 * hInt f (indVec14 (insert i (insert j S)))) =
      ∑ T ∈ subsetsLe5,
        zCoeff f T * (4 * (walshSign T (indVec14 S) - walshSign T (indVec14 (insert i S)) -
          walshSign T (indVec14 (insert j S)) + walshSign T (indVec14 (insert i (insert j S))))) := by
    rw [h4, h4, h4, h4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T _; ring
  have hwalsh4 : ∀ T : Finset (Fin 14),
      walshSign T (indVec14 S) - walshSign T (indVec14 (insert i S)) -
        walshSign T (indVec14 (insert j S)) + walshSign T (indVec14 (insert i (insert j S))) =
      if i ∈ T ∧ j ∈ T then 4 * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card else 0 := by
    intro T
    rw [walshSign_indVec14_mp, walshSign_indVec14_mp, walshSign_indVec14_mp, walshSign_indVec14_mp]
    have hbase : T ∩ S = (T \ {i, j}) ∩ S := by
      ext m; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hmT, hmS⟩; refine ⟨⟨hmT, ?_⟩, hmS⟩; rintro (rfl | rfl) <;> [exact hiS hmS; exact hjS hmS]
      · rintro ⟨⟨hmT, _⟩, hmS⟩; exact ⟨hmT, hmS⟩
    have hTi : (T ∩ insert i S).card = (T ∩ S).card + (if i ∈ T then 1 else 0) := by
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        have hEq : T ∩ insert i S = insert i (T ∩ S) := by
          ext m; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h2.elim Or.inl (fun h => Or.inr ⟨h1, h⟩),
                 fun h => h.elim (fun hm => ⟨hm ▸ hi, Or.inl hm⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h => hiS (Finset.mem_inter.mp h).2)]
      · rw [if_neg hi, add_zero]; congr 1; ext m; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun h => absurd (h ▸ h1) hi) (fun h => ⟨h1, h⟩), fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
    have hTj : (T ∩ insert j S).card = (T ∩ S).card + (if j ∈ T then 1 else 0) := by
      by_cases hj : j ∈ T
      · rw [if_pos hj]
        have hEq : T ∩ insert j S = insert j (T ∩ S) := by
          ext m; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h2.elim Or.inl (fun h => Or.inr ⟨h1, h⟩),
                 fun h => h.elim (fun hm => ⟨hm ▸ hj, Or.inl hm⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h => hjS (Finset.mem_inter.mp h).2)]
      · rw [if_neg hj, add_zero]; congr 1; ext m; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun h => absurd (h ▸ h1) hj) (fun h => ⟨h1, h⟩), fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
    have hTij : (T ∩ insert i (insert j S)).card = (T ∩ insert j S).card + (if i ∈ T then 1 else 0) := by
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        have hEq : T ∩ insert i (insert j S) = insert i (T ∩ insert j S) := by
          ext m; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h2.elim Or.inl (fun h => Or.inr ⟨h1, h⟩),
                 fun h => h.elim (fun hm => ⟨hm ▸ hi, Or.inl hm⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h => by
          have hm := (Finset.mem_inter.mp h).2; simp only [Finset.mem_insert] at hm
          exact hm.elim hij hiS)]
      · rw [if_neg hi, add_zero]; congr 1; ext m; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun h => absurd (h ▸ h1) hi) (fun h => ⟨h1, h⟩), fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
    rw [hTij, hTi, hTj, hbase]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj, pow_add] <;> ring
  simp_rw [hwalsh4] at hcomb
  have h16 : ∑ T ∈ subsetsLe5,
      zCoeff f T * (4 * (if i ∈ T ∧ j ∈ T then 4 * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card else 0)) =
      16 * ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T _; split_ifs <;> ring
  rw [h16] at hcomb; linarith

theorem intersecting_clean_pair_link_compatibility_proof (f : BooleanFun 14)
    (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ m : Fin 14, f (fun r => decide (r = m)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun m => !x m) = !(f x))
    {i j k : Fin 14} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : defectDeg f i = 0) (hdj : defectDeg f j = 0) (hdk : defectDeg f k = 0)
    (hRij : pairSlack f i j = 0) (hRik : pairSlack f i k = 0) :
    let Lij := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
      (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ insert k e ∈ cleanPairTris f i j)
    let Lik := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
      (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ insert j e ∈ cleanPairTris f i k)
    Lij = Lik ∧
    (Lij.card = 0 ∨ Lij.card = 4 ∨ Lij.card = 5) ∧
    (∀ a : Fin 14, (Lij.filter (fun e => a ∈ e)).card = 0 ∨ (Lij.filter (fun e => a ∈ e)).card = 2) := by
  classical
  dsimp only
  set Lij := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
    (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ insert k e ∈ cleanPairTris f i j)
  set Lik := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
    (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ insert j e ∈ cleanPairTris f i k)
  -- 1. Exact link equality `Lij = Lik`
  have hLeq : Lij = Lik := by
    ext e
    simp only [Lij, Lik, cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨he2, hi, hj, hk, hcard3, hi', hj', hz⟩
      refine ⟨he2, hi, hj, hk, by rw [Finset.card_insert_of_notMem hj, he2],
        by simp [hij, hi], by simp [hjk.symm, hk], ?_⟩
      have hset : insert i (insert k (insert j e)) = insert i (insert j (insert k e)) := by
        ext x; simp only [Finset.mem_insert]; tauto
      rw [hset]; exact hz
    · rintro ⟨he2, hi, hj, hk, hcard3, hi', hk', hz⟩
      refine ⟨he2, hi, hj, hk, by rw [Finset.card_insert_of_notMem hk, he2],
        by simp [hik, hi], by simp [hjk, hj], ?_⟩
      have hset : insert i (insert j (insert k e)) = insert i (insert k (insert j e)) := by
        ext x; simp only [Finset.mem_insert]; tauto
      rw [hset]; exact hz
  -- 2. Apply `clean_pair_euler_derivative_identity_proof` to `(i, j)`!
  obtain ⟨hF_card, hedge_2, _, _⟩ :=
    clean_pair_euler_derivative_identity_proof f hdeg h0 h1 hsd hij hdi hdj hRij
  -- 3. Every vertex `a` has degree `0` or `2` in `Lij`
  have hLdeg_02 : ∀ a : Fin 14,
      (Lij.filter (fun e => a ∈ e)).card = 0 ∨ (Lij.filter (fun e => a ∈ e)).card = 2 := by
    intro a
    by_cases hak : a = k
    · left; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he hae
      exact (Finset.mem_filter.mp he).2.2.2.1 (hak ▸ hae)
    · by_cases hka_edge : ({k, a} : Finset (Fin 14)) ∈ cleanPairEdges f i j
      · right
        rw [← hedge_2 {k, a} hka_edge]
        refine Finset.card_bij (fun e _ => insert k e) ?_ ?_ ?_
        · intro e he
          have heL := (Finset.mem_filter.mp he).1; have hae := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heL).2.2.2.2, ?_⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact Finset.mem_insert_self k e
          · rw [hx]; exact Finset.mem_insert_of_mem hae
        · intro e₁ he₁ e₂ he₂ hEq
          have hk1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.2.2.1
          have hk2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.2.2.1
          simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using congrArg (fun s => s.erase k) hEq
        · intro t ht
          have htri := (Finset.mem_filter.mp ht).1; have hsub := (Finset.mem_filter.mp ht).2
          have hkt : k ∈ t := hsub (by simp); have hat : a ∈ t := hsub (by simp)
          have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htri).1).2
          have hit : i ∉ t := (Finset.mem_filter.mp htri).2.1
          have hjt : j ∉ t := (Finset.mem_filter.mp htri).2.2.1
          refine ⟨t.erase k, ?_, Finset.insert_erase hkt⟩
          refine Finset.mem_filter.mpr ⟨?_, Finset.mem_erase.mpr ⟨hak, hat⟩⟩
          simp only [Lij, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          refine ⟨by rw [Finset.card_erase_of_mem hkt, ht3],
            fun h => hit (Finset.mem_of_mem_erase h), fun h => hjt (Finset.mem_of_mem_erase h),
            Finset.notMem_erase k t, ?_⟩
          rwa [Finset.insert_erase hkt]
      · left; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he hae
        apply hka_edge
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Ne.symm hak)⟩,
          insert k e, (Finset.mem_filter.mp he).2.2.2.2, ?_⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_insert_self k e
        · rw [hx]; exact Finset.mem_insert_of_mem hae
  -- 4. Prove `Lij.card ∈ {0, 4, 5}` via `four_second_deriv_at_k_mp` at `S = {k}` + `Lij.card ≠ 1`!
  have hLcard_eq : Lij.card = ((cleanPairTris f i j).filter (fun t => k ∈ t)).card := by
    refine Finset.card_bij (fun e _ => insert k e) ?_ ?_ ?_
    · intro e he; simp only [Lij, Finset.mem_filter] at he ⊢; exact ⟨he.2.2.2.2, Finset.mem_insert_self k e⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have hk1 := (Finset.mem_filter.mp he₁).2.2.2.1; have hk2 := (Finset.mem_filter.mp he₂).2.2.2.1
      simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using congrArg (fun s => s.erase k) hEq
    · intro t ht
      have htri := (Finset.mem_filter.mp ht).1; have hkt := (Finset.mem_filter.mp ht).2
      have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htri).1).2
      have hit : i ∉ t := (Finset.mem_filter.mp htri).2.1; have hjt : j ∉ t := (Finset.mem_filter.mp htri).2.2.1
      refine ⟨t.erase k, ?_, Finset.insert_erase hkt⟩
      simp only [Lij, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨by rw [Finset.card_erase_of_mem hkt, ht3], fun h => hit (Finset.mem_of_mem_erase h),
        fun h => hjt (Finset.mem_of_mem_erase h), Finset.notMem_erase k t, ?_⟩
      rwa [Finset.insert_erase hkt]
  have hLcard_ne1 : Lij.card ≠ 1 := by
    intro h1'
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1'
    have heL : e ∈ Lij := by rw [he_eq]; simp
    have he2 : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heL).1).2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hflt : Lij.filter (fun e' => a ∈ e') = {e} := by
      rw [he_eq]; ext e'; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ha⟩⟩
    rcases hLdeg_02 a with h0' | h2' <;> rw [hflt, Finset.card_singleton] at * <;> omega
  have hno_def_i : ∀ m : Fin 14, m ≠ i → f (fun r => decide (r = i ∨ r = m)) = true := by
    intro m hmi; by_contra hnt
    have hfls : f (fun r => decide (r = i ∨ r = m)) = false := by cases hf : f (fun r => decide (r = i ∨ r = m)) <;> simp_all
    have hle : (1 : ℤ) ≤ defectDeg f i := by
      unfold defectDeg
      calc (1 : ℤ) = (if f (fun r => decide (r = i ∨ r = m)) = false then (1 : ℤ) else 0) := by rw [hfls]; rfl
        _ ≤ ∑ r ∈ Finset.univ.erase i, if f (fun s => decide (s = i ∨ s = r)) = false then (1 : ℤ) else 0 :=
            Finset.single_le_sum (f := fun r => if f (fun s => decide (s = i ∨ s = r)) = false then (1 : ℤ) else 0)
              (fun _ _ => by split_ifs <;> omega) (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩)
    omega
  have hno_def_j : ∀ m : Fin 14, m ≠ j → f (fun r => decide (r = j ∨ r = m)) = true := by
    intro m hmj; by_contra hnt
    have hfls : f (fun r => decide (r = j ∨ r = m)) = false := by cases hf : f (fun r => decide (r = j ∨ r = m)) <;> simp_all
    have hle : (1 : ℤ) ≤ defectDeg f j := by
      unfold defectDeg
      calc (1 : ℤ) = (if f (fun r => decide (r = j ∨ r = m)) = false then (1 : ℤ) else 0) := by rw [hfls]; rfl
        _ ≤ ∑ r ∈ Finset.univ.erase j, if f (fun s => decide (s = j ∨ s = r)) = false then (1 : ℤ) else 0 :=
            Finset.single_le_sum (f := fun r => if f (fun s => decide (s = j ∨ s = r)) = false then (1 : ℤ) else 0)
              (fun _ _ => by split_ifs <;> omega) (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩)
    omega
  have hcs0 : ∀ T ∈ subsetsLe5, i ∈ T → j ∈ T → coeffSlack f T = 0 := by
    intro T hT hiT hjT
    have hle := Finset.single_le_sum (s := subsetsLe5.filter (fun T' => i ∈ T' ∧ j ∈ T'))
      (f := fun T' => coeffSlack f T') (fun T' _ => coeffSlack_nonneg f T')
      (Finset.mem_filter.mpr ⟨hT, hiT, hjT⟩)
    have hnn := coeffSlack_nonneg f T; unfold pairSlack at hRij; omega
  -- Evaluate `four_second_deriv_at_k_mp` at `S = {k}`: gives `2 * d_K(k) - 2 * 1[k ∈ Q] = 8 * f(e_i + e_j + e_k)`!
  have hdk_eq :
      2 * (((cleanPairTris f i j).filter (fun t => k ∈ t)).card : ℤ) -
        2 * (if k ∈ cleanPairQ f i j then (1 : ℤ) else 0) =
      8 * (if f (indVec14 {i, j, k}) then (1 : ℤ) else 0) := by
    have hk_eq := four_second_deriv_at_k_mp f hdeg hsd hij (S := {k}) (by simp [hik]) (by simp [hjk])
    have hlhsk :
        4 * (hInt f (indVec14 {k}) - hInt f (indVec14 (insert i {k})) -
             hInt f (indVec14 (insert j {k})) + hInt f (indVec14 (insert i (insert j {k})))) =
        8 - 8 * (if f (indVec14 {i, j, k}) then (1 : ℤ) else 0) := by
      have ha : indVec14 ({k} : Finset (Fin 14)) = fun m => decide (m = k) := by funext m; simp [indVec14]
      have hb : indVec14 (insert i ({k} : Finset (Fin 14))) = fun m => decide (m = i ∨ m = k) := by funext m; simp [indVec14]
      have hc : indVec14 (insert j ({k} : Finset (Fin 14))) = fun m => decide (m = j ∨ m = k) := by funext m; simp [indVec14]
      rw [ha, hb, hc]; unfold hInt boolToInt
      rw [h1 k, hno_def_i k hik.symm, hno_def_j k hjk.symm]
      cases f (indVec14 {i, j, k}) <;> norm_num
    rw [hlhsk] at hk_eq
    -- Split `subsetsLe5.filter (i ∈ · ∧ j ∈ ·)` into `|T| = 3` (all in `{-1, 0}`) and `|T| = 5` (all in `{0, 1}`)
    have hsplit_sum :
        ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ {k}).card =
        (∑ T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 3),
          zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ {k}).card) +
        (∑ T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 5),
          zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ {k}).card) := by
      have hdisj : Disjoint ((subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 3))
          ((subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 5)) := by
        rw [Finset.disjoint_left]; intro T h3 h5; simp only [Finset.mem_filter] at h3 h5; omega
      rw [← Finset.sum_union hdisj]; symm
      apply Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      intro T hT hnot
      have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hge2 : 2 ≤ T.card := by
        have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by
          intro x hx; simp at hx; rcases hx with rfl | rfl; exact (Finset.mem_filter.mp hT).2.1; exact (Finset.mem_filter.mp hT).2.2
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hij] at this
      have hne3 : T.card ≠ 3 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h⟩))
      have hne5 : T.card ≠ 5 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h⟩))
      have hev : Even T.card := by
        have : T.card = 2 ∨ T.card = 4 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd hT5 hev, zero_mul]
    rw [hsplit_sum] at hk_eq
    -- Sum over `|T| = 3`: equals `-|Q| + 2 * 1[k ∈ Q]`!
    have hsum3 :
        ∑ T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 3),
          zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ {k}).card =
        -((cleanPairQ f i j).card : ℤ) + 2 * (if k ∈ cleanPairQ f i j then (1 : ℤ) else 0) := by
      have hbij3 :
          ∑ T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 3),
            zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ {k}).card =
          ∑ m ∈ cleanPairQ f i j, (-1 : ℤ) * (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card := by
        symm
        refine Finset.sum_bij_ne_zero (fun m _ _ => {i, j, m}) ?_ ?_ ?_ ?_
        · intro m hm _
          have hm' := (Finset.mem_filter.mp hm).2
          simp only [Finset.mem_filter, subsetsLe5, Finset.mem_univ, true_and]
          have hc3 : ({i, j, m} : Finset (Fin 14)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hij, hm'.1.symm]),
                Finset.card_insert_of_notMem (by simp [hm'.2.1.symm]), Finset.card_singleton]
          exact ⟨⟨by omega, by simp, by simp⟩, hc3⟩
        · intro m₁ hm₁ _ m₂ hm₂ _ hEq
          have h1' := (Finset.mem_filter.mp hm₁).2; have h2' := (Finset.mem_filter.mp hm₂).2
          have hmem : m₁ ∈ ({i, j, m₂} : Finset (Fin 14)) := hEq ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h
          · exact absurd h1 h1'.1
          · exact absurd h2 h1'.2.1
          · exact h
        · intro T hT hne
          have hT5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
          have hTij := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
          have hT3 : T.card = 3 := (Finset.mem_filter.mp hT).2
          have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
          have hc1 : (T \ {i, j}).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hT3, Finset.card_pair hij]
          obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hc1
          have hm_mem : m ∈ T \ {i, j} := by rw [hm_eq]; simp
          have hmi : m ≠ i := fun h => (Finset.mem_sdiff.mp hm_mem).2 (by simp [h])
          have hmj : m ≠ j := fun h => (Finset.mem_sdiff.mp hm_mem).2 (by simp [h])
          have hTeq : ({i, j, m} : Finset (Fin 14)) = T := by
            have hu := Finset.union_sdiff_of_subset hsub
            rw [hm_eq] at hu; rw [← hu]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hz_std : zCoeff f T = -1 ∨ zCoeff f T = 0 := by
            have hc0 := hcs0 T hT5 hTij.1 hTij.2; unfold coeffSlack at hc0; rw [hT3] at hc0; simp at hc0; omega
          have hzm1 : zCoeff f {i, j, m} = -1 := by
            rcases hz_std with h | h
            · rwa [hTeq]
            · exfalso; apply hne; rw [h, zero_mul]
          refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmi, hmj, hzm1⟩, ?_, hTeq⟩
          intro h0'; have : (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card = 1 ∨ (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card = -1 :=
            neg_one_pow_eq_or _ _; rcases this with h | h <;> rw [h] at h0' <;> omega
        · intro m hm _
          have hm' := (Finset.mem_filter.mp hm).2
          have hs : ({i, j, m} : Finset (Fin 14)) \ {i, j} = {m} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact absurd (Or.inr rfl) hnot
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by rintro (h | h); exact hm'.1 h; exact hm'.2.1 h⟩
          rw [hm'.2.2, hs]
      rw [hbij3]
      have hterm : ∀ m ∈ cleanPairQ f i j,
          (-1 : ℤ) * (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card = -1 + 2 * (if m = k then (1 : ℤ) else 0) := by
        intro m _; by_cases hmk : m = k
        · subst hmk; simp
        · have : ({m} : Finset (Fin 14)) ∩ {k} = ∅ := by ext x; simp [hmk]
          rw [this, if_neg hmk]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
      by_cases hkQ : k ∈ cleanPairQ f i j
      · have hs : (cleanPairQ f i j).filter (fun m => m = k) = {k} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hkQ, h⟩⟩
        rw [if_pos hkQ, hs]; simp
      · have he : (cleanPairQ f i j).filter (fun m => m = k) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro hm h; exact hkQ (h ▸ hm)
        rw [if_neg hkQ, he]; simp
    -- Sum over `|T| = 5`: equals `|F(K)| - 2 * d_K(k)`!
    have hsum5 :
        ∑ T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 5),
          zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ {k}).card =
        ((cleanPairTris f i j).card : ℤ) - 2 * (((cleanPairTris f i j).filter (fun t => k ∈ t)).card : ℤ) := by
      have hbij5 :
          ∑ T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).filter (fun T => T.card = 5),
            zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ {k}).card =
          ∑ t ∈ cleanPairTris f i j, (-1 : ℤ) ^ (t ∩ {k}).card := by
        symm
        refine Finset.sum_bij_ne_zero (fun t _ _ => insert i (insert j t)) ?_ ?_ ?_ ?_
        · intro t ht _
          have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
          have hit : i ∉ t := (Finset.mem_filter.mp ht).2.1; have hjt : j ∉ t := (Finset.mem_filter.mp ht).2.2.1
          have hc5 : (insert i (insert j t)).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, ht3]
          simp only [Finset.mem_filter, subsetsLe5, Finset.mem_univ, true_and]
          exact ⟨⟨by omega, by simp, by simp⟩, hc5⟩
        · intro t₁ ht₁ _ t₂ ht₂ _ hEq
          have hit1 := (Finset.mem_filter.mp ht₁).2.1; have hjt1 := (Finset.mem_filter.mp ht₁).2.2.1
          have hit2 := (Finset.mem_filter.mp ht₂).2.1; have hjt2 := (Finset.mem_filter.mp ht₂).2.2.1
          have hs1 : insert i (insert j t₁) \ {i, j} = t₁ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hx, hn⟩ => by rcases hx with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
              fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact hit1 hx; exact hjt1 hx⟩⟩
          have hs2 : insert i (insert j t₂) \ {i, j} = t₂ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hx, hn⟩ => by rcases hx with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
              fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact hit2 hx; exact hjt2 hx⟩⟩
          rw [← hs1, ← hs2, hEq]
        · intro T hT hne
          have hT5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
          have hTij := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
          have hTc5 : T.card = 5 := (Finset.mem_filter.mp hT).2
          have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
          let t := T \ {i, j}
          have ht3 : t.card = 3 := by rw [Finset.card_sdiff_of_subset hsub, hTc5, Finset.card_pair hij]
          have hit : i ∉ t := by simp [t]
          have hjt : j ∉ t := by simp [t]
          have hTeq : insert i (insert j t) = T := by
            have hu := Finset.union_sdiff_of_subset hsub; rw [← hu]; ext x; simp [t]; tauto
          have hz_std : zCoeff f T = 0 ∨ zCoeff f T = 1 := by
            have hc0 := hcs0 T hT5 hTij.1 hTij.2; unfold coeffSlack at hc0; rw [hTc5] at hc0; simp at hc0; omega
          have hz1 : zCoeff f (insert i (insert j t)) = 1 := by
            rcases hz_std with h | h
            · exfalso; apply hne; rw [h, zero_mul]
            · rwa [hTeq]
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩, hit, hjt, hz1⟩, ?_, hTeq⟩
          intro h0'; rcases neg_one_pow_eq_or ℤ (t ∩ {k}).card with h | h <;> rw [h] at h0' <;> omega
        · intro t ht _
          have hit := (Finset.mem_filter.mp ht).2.1; have hjt := (Finset.mem_filter.mp ht).2.2.1
          have hs : insert i (insert j t) \ {i, j} = t := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hx, hn⟩ => by rcases hx with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
              fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact hit hx; exact hjt hx⟩⟩
          rw [(Finset.mem_filter.mp ht).2.2.2, one_mul, hs]
      rw [hbij5]
      have hterm : ∀ t ∈ cleanPairTris f i j, (-1 : ℤ) ^ (t ∩ {k}).card = 1 - 2 * (if k ∈ t then (1 : ℤ) else 0) := by
        intro t _; by_cases hkt : k ∈ t
        · have : t ∩ {k} = {k} := by ext m; simp [hkt]
          rw [this, if_pos hkt]; norm_num
        · have : t ∩ {k} = ∅ := by ext m; simp [hkt]
          rw [this, if_neg hkt]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum3, hsum5, hF_card] at hk_eq
    linarith
  have hLcard_045 : Lij.card = 0 ∨ Lij.card = 4 ∨ Lij.card = 5 := by
    rw [hLcard_eq] at hLcard_ne1 ⊢
    by_cases hkQ : k ∈ cleanPairQ f i j <;> cases hf : f (indVec14 {i, j, k})
    · simp only [hkQ, hf, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero] at hdk_eq; omega
    · simp only [hkQ, hf, ↓reduceIte, mul_one, mul_zero] at hdk_eq; omega
    · simp only [hkQ, hf, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero] at hdk_eq; omega
    · simp only [hkQ, hf, ↓reduceIte, mul_one, mul_zero] at hdk_eq; omega
  exact ⟨hLeq, hLcard_045, hLdeg_02⟩

/-! ### Part 3: `S_2 = 91` Low-Anomaly Pair Count Bounds (`2 N_0 + N_2 ≥ 42`) -/

theorem s2_eq_91_low_anomaly_pair_count_proof (f : BooleanFun 14)
    (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : layerTrueCard f 2 = 91) :
    let allPairs := (Finset.univ : Finset (Fin 14)).powersetCard 2
    let N0 := (allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = 0)).card
    let N2 := (allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = 2)).card
    42 ≤ 2 * N0 + N2 ∧
    21 ≤ N0 + N2 ∧
    (∃ i : Fin 14, 3 ≤ ((Finset.univ.erase i).filter (fun j => pairSlack f i j ≤ 2)).card) ∧
    (N0 = 0 → ∃ i : Fin 14, 6 ≤ ((Finset.univ.erase i).filter (fun j => pairSlack f i j = 2)).card) := by
  classical
  dsimp only
  set allPairs := (Finset.univ : Finset (Fin 14)).powersetCard 2
  set P0 := allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = 0)
  set P2 := allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = 2)
  have hslack : spectralSlack f = 28 := by
    have h := self_dual_slack_eq f hdeg h0 h1 hsd; rw [hs2] at h; omega
  have hpair_symm : ∀ i j : Fin 14, pairSlack f i j = pairSlack f j i := by
    intro i j; unfold pairSlack; apply Finset.sum_congr _ (fun _ _ => rfl); ext T
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
  have hord_sum : ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j ≤ 560 := by
    have hstep1 :
        ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j =
        ∑ T ∈ subsetsLe5, ((T.card : ℤ) * ((T.card : ℤ) - 1)) * coeffSlack f T := by
      calc ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j
          = ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i,
              ∑ T ∈ subsetsLe5, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0 := by
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; unfold pairSlack; rw [Finset.sum_filter]
        _ = ∑ i : Fin 14, ∑ T ∈ subsetsLe5,
              ∑ j ∈ Finset.univ.erase i, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0 := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = ∑ T ∈ subsetsLe5, ∑ i : Fin 14,
              ∑ j ∈ Finset.univ.erase i, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0 := Finset.sum_comm
        _ = ∑ T ∈ subsetsLe5, ((T.card : ℤ) * ((T.card : ℤ) - 1)) * coeffSlack f T := by
            apply Finset.sum_congr rfl; intro T _
            have hinner : ∀ i : Fin 14,
                (∑ j ∈ Finset.univ.erase i, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0) =
                if i ∈ T then ((T.card : ℤ) - 1) * coeffSlack f T else 0 := by
              intro i; by_cases hi : i ∈ T
              · rw [if_pos hi]
                have hfilt : (Finset.univ.erase i).filter (fun j => j ∈ T) = T.erase i := by ext j; simp [Finset.mem_erase]
                calc ∑ j ∈ Finset.univ.erase i, (if i ∈ T ∧ j ∈ T then coeffSlack f T else 0)
                    = ∑ j ∈ (Finset.univ.erase i).filter (fun j => j ∈ T), coeffSlack f T := by
                      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; simp [hi]
                  _ = ((T.erase i).card : ℤ) * coeffSlack f T := by rw [hfilt, Finset.sum_const, nsmul_eq_mul]
                  _ = ((T.card : ℤ) - 1) * coeffSlack f T := by
                      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩)]; simp
              · rw [if_neg hi]; apply Finset.sum_eq_zero; intro j _; simp [hi]
            simp_rw [hinner, ← Finset.sum_filter]
            have hfiltT : Finset.univ.filter (fun i : Fin 14 => i ∈ T) = T := by ext i; simp
            rw [hfiltT, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hstep1]
    calc ∑ T ∈ subsetsLe5, ((T.card : ℤ) * ((T.card : ℤ) - 1)) * coeffSlack f T
        ≤ ∑ T ∈ subsetsLe5, 20 * coeffSlack f T := by
          apply Finset.sum_le_sum; intro T hT
          have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hT).2
          have hnn := coeffSlack_nonneg f T
          have h20 : (T.card : ℤ) * ((T.card : ℤ) - 1) ≤ 20 := by nlinarith
          nlinarith
      _ = 20 * ∑ T ∈ subsetsLe5, coeffSlack f T := by rw [← Finset.mul_sum]
      _ = 560 := by rw [sum_coeffSlack_eq_spectralSlack, hslack]; norm_num
  have hord_to_unord : ∀ (c : ℤ),
      (Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2 ∧ pairSlack f p.1 p.2 = c)).card =
      2 * (allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = c)).card := by
    intro c
    let ordC := Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2 ∧ pairSlack f p.1 p.2 = c)
    let PC := allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = c)
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 14 × Fin 14 => ({p.1, p.2} : Finset (Fin 14))) (t := PC)]
    · have h2 : ∀ P ∈ PC, ∑ _ ∈ ordC.filter (fun p => ({p.1, p.2} : Finset (Fin 14)) = P), 1 = 2 := by
        intro P hP
        have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
        have hps : pairSlack f a b = c := (Finset.mem_filter.mp hP).2 a (by simp) b (by simp) hab
        have hfib : ordC.filter (fun p => ({p.1, p.2} : Finset (Fin 14)) = {a, b}) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [ordC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hne, _⟩, hset⟩
            have hx : x = a ∨ x = b := by
              have : x ∈ ({a, b} : Finset (Fin 14)) := hset ▸ Finset.mem_insert_self x {y}; simpa using this
            have hy : y = a ∨ y = b := by
              have : y ∈ ({a, b} : Finset (Fin 14)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y); simpa using this
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hne
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hne
          · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
            · rw [hx, hy]; exact ⟨⟨hab, hps⟩, rfl⟩
            · rw [hx, hy]; exact ⟨⟨hab.symm, (hpair_symm a b).symm.trans hps⟩, Finset.pair_comm b a⟩
        rw [hfib, Finset.sum_const, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]; norm_num
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [PC, allPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨Finset.card_pair hp.1, ?_⟩
      intro i hi j hj hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact hp.2
      · exact (hpair_symm p.1 p.2).symm.trans hp.2
      · exact absurd rfl hij
  let allOrd := Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2)
  let ord0 := Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2 ∧ pairSlack f p.1 p.2 = 0)
  let ord2 := Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2 ∧ pairSlack f p.1 p.2 = 2)
  have hord0 : ord0.card = 2 * P0.card := hord_to_unord 0
  have hord2 : ord2.card = 2 * P2.card := hord_to_unord 2
  have hall182 : allOrd.card = 182 := by
    have : allOrd.card = ∑ i : Fin 14, (Finset.univ.erase i : Finset (Fin 14)).card := by
      rw [Finset.card_eq_sum_ones]; dsimp only [allOrd]; rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : Finset.univ.filter (fun j : Fin 14 => i ≠ j) = Finset.univ.erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact ne_comm
      rw [hfilt]
    rw [this]
    have h13 : ∀ i : Fin 14, (Finset.univ.erase i : Finset (Fin 14)).card = 13 := by
      intro i; rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp [h13]
  have hlb_sum :
      4 * (182 : ℤ) - 4 * (ord0.card : ℤ) - 2 * (ord2.card : ℤ) ≤
      ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j := by
    have hrew : ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j = ∑ p ∈ allOrd, pairSlack f p.1 p.2 := by
      symm; rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_filter]; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h => ⟨h.symm, trivial⟩, fun h => h.1.symm⟩
    rw [hrew]
    have hdisj02 : Disjoint ord0 ord2 := by
      rw [Finset.disjoint_left]; intro p h0' h2'; simp only [ord0, ord2, Finset.mem_filter] at h0' h2'; omega
    have hsub02 : ord0 ∪ ord2 ⊆ allOrd := by
      intro p hp; simp only [Finset.mem_union, ord0, ord2, allOrd, Finset.mem_filter] at hp ⊢
      rcases hp with h | h <;> exact ⟨Finset.mem_univ p, h.2.1⟩
    have hpart := Finset.sum_sdiff hsub02 (f := fun p : Fin 14 × Fin 14 => pairSlack f p.1 p.2)
    have hs02 : ∑ p ∈ ord0 ∪ ord2, pairSlack f p.1 p.2 = 2 * (ord2.card : ℤ) := by
      rw [Finset.sum_union hdisj02]
      have s0 : ∑ p ∈ ord0, pairSlack f p.1 p.2 = 0 := Finset.sum_eq_zero (fun p hp => (Finset.mem_filter.mp hp).2.2)
      have s2 : ∑ p ∈ ord2, pairSlack f p.1 p.2 = 2 * (ord2.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2.2), Finset.sum_const, nsmul_eq_mul]; ring
      rw [s0, s2, zero_add]
    have hs4 : 4 * ((allOrd \ (ord0 ∪ ord2)).card : ℤ) ≤ ∑ p ∈ allOrd \ (ord0 ∪ ord2), pairSlack f p.1 p.2 := by
      calc 4 * ((allOrd \ (ord0 ∪ ord2)).card : ℤ) = ∑ _ ∈ allOrd \ (ord0 ∪ ord2), (4 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ allOrd \ (ord0 ∪ ord2), pairSlack f p.1 p.2 := by
            apply Finset.sum_le_sum; intro p hp
            have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
            have hnot := (Finset.mem_sdiff.mp hp).2
            have hne0 : pairSlack f p.1 p.2 ≠ 0 := fun h =>
              hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne, h⟩))
            have hne2 : pairSlack f p.1 p.2 ≠ 2 := fun h =>
              hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne, h⟩))
            have hnn := pairSlack_nonneg f p.1 p.2
            obtain ⟨k, hk⟩ := pairSlack_even f p.1 p.2; omega
    have hcard_sd : ((allOrd \ (ord0 ∪ ord2)).card : ℤ) = 182 - (ord0.card : ℤ) - (ord2.card : ℤ) := by
      have h1' := Finset.card_sdiff_of_subset hsub02
      have h2' := Finset.card_union_of_disjoint hdisj02
      have hle := Finset.card_le_card hsub02; omega
    linarith
  have h42 : 42 ≤ 2 * P0.card + P2.card := by omega
  have h21 : 21 ≤ P0.card + P2.card := by omega
  have hsum_deg_le2 :
      ∑ i : Fin 14, ((Finset.univ.erase i).filter (fun j => pairSlack f i j ≤ 2)).card = ord0.card + ord2.card := by
    have hdisj02 : Disjoint ord0 ord2 := by
      rw [Finset.disjoint_left]; intro p h0' h2'; simp only [ord0, ord2, Finset.mem_filter] at h0' h2'; omega
    rw [← Finset.card_union_of_disjoint hdisj02]
    have hUeq : ord0 ∪ ord2 = Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2 ∧ pairSlack f p.1 p.2 ≤ 2) := by
      ext p; simp only [Finset.mem_union, ord0, ord2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hne, h⟩ | ⟨hne, h⟩) <;> exact ⟨hne, by omega⟩
      · rintro ⟨hne, hle2⟩
        have hnn := pairSlack_nonneg f p.1 p.2; obtain ⟨k, hk⟩ := pairSlack_even f p.1 p.2
        have : pairSlack f p.1 p.2 = 0 ∨ pairSlack f p.1 p.2 = 2 := by omega
        rcases this with h | h <;> [left; right] <;> exact ⟨hne, h⟩
    symm; rw [hUeq, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    apply congrArg Finset.card; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, trivial⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1.symm, h2⟩⟩
  have hex_deg3 : ∃ i : Fin 14, 3 ≤ ((Finset.univ.erase i).filter (fun j => pairSlack f i j ≤ 2)).card := by
    by_contra hno; push Not at hno
    have hlt : ∑ i : Fin 14, ((Finset.univ.erase i).filter (fun j => pairSlack f i j ≤ 2)).card ≤ 28 := by
      calc ∑ i : Fin 14, ((Finset.univ.erase i).filter (fun j => pairSlack f i j ≤ 2)).card
          ≤ ∑ _ : Fin 14, 2 := Finset.sum_le_sum (fun i _ => by have := hno i; omega)
        _ = 28 := by simp
    omega
  refine ⟨h42, h21, hex_deg3, ?_⟩
  intro hN0
  have hsum_deg_eq2 :
      ∑ i : Fin 14, ((Finset.univ.erase i).filter (fun j => pairSlack f i j = 2)).card = ord2.card := by
    symm; rw [Finset.card_eq_sum_ones]; dsimp only [ord2]; rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    apply congrArg Finset.card; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, trivial⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1.symm, h2⟩⟩
  by_contra hno; push Not at hno
  have hlt : ∑ i : Fin 14, ((Finset.univ.erase i).filter (fun j => pairSlack f i j = 2)).card ≤ 70 := by
    calc ∑ i : Fin 14, ((Finset.univ.erase i).filter (fun j => pairSlack f i j = 2)).card
        ≤ ∑ _ : Fin 14, 5 := Finset.sum_le_sum (fun i _ => by have := hno i; omega)
      _ = 70 := by simp
  omega

/-! ### Part 4: Self-Contained Raw-Signature Exports (Zero Internal Definitions) -/

private lemma rawPairSlack_eq_pairSlack (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) (i j : Fin 14) :
    (let rawZ : Finset (Fin 14) → ℤ := fun T =>
       (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
     ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T),
       if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
       else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
       else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
       else 0) = pairSlack f i j := by
  dsimp only
  unfold pairSlack coeffSlack subsetsLe5
  have hfilt : (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T) =
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => i ∈ T ∧ j ∈ T) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [hfilt]
  apply Finset.sum_congr rfl; intro T hT
  have hT5 : T ∈ subsetsLe5 := (Finset.mem_filter.mp hT).1
  have hz : (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 =
      zCoeff f T := by
    rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]; omega
  rw [hz]

theorem s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies_raw :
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
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  have hCS_eq : ∀ T ∈ subsetsLe5,
      (if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                          (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
       else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                          (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
       else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                          (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
       else 0) = coeffSlack f T := by
    intro T hT; unfold coeffSlack
    have hz : (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 =
        zCoeff f T := by rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT]; omega
    rw [hz]
  have hPS_eq : ∀ i j : Fin 14,
      (∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T),
        if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                            (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
        else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                            (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
        else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                            (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
        else 0) = pairSlack f i j := fun i j => rawPairSlack_eq_pairSlack f hdeg i j
  have hanom_eq :
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => (if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
                   else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
                   else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
                   else 0) ≠ 0) =
      subsetsLe5.filter (fun T => coeffSlack f T ≠ 0) := by
    ext T; simp only [Finset.mem_filter, subsetsLe5]
    constructor
    · rintro ⟨hT, hne⟩; exact ⟨hT, by rwa [← hCS_eq T (Finset.mem_filter.mpr hT)]⟩
    · rintro ⟨hT, hne⟩; exact ⟨hT, by rwa [hCS_eq T (Finset.mem_filter.mpr hT)]⟩
  simp_rw [hPS_eq, hanom_eq]
  have hmain := s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies_proof f hdeg h0 h1 hsd hs2
  dsimp only at hmain
  rcases hmain with hA | ⟨hc8, hall2, h36, h2n, hcond⟩
  · exact Or.inl hA
  · refine Or.inr ⟨hc8, ?_, h36, h2n, hcond⟩
    intro T hT
    rw [hCS_eq T (Finset.mem_filter.mp hT).1]
    exact hall2 T hT

theorem intersecting_clean_pair_link_compatibility_raw :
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
  intro f hdeg h0 h1 hsd i j k hij hik hjk hdi hdj hdk rawZ rawPS hRij hRik
  dsimp only [rawZ, rawPS] at hRij hRik ⊢
  rw [rawPairSlack_eq_pairSlack f hdeg i j] at hRij
  rw [rawPairSlack_eq_pairSlack f hdeg i k] at hRik
  have hmain := intersecting_clean_pair_link_compatibility_proof f hdeg h0 h1 hsd hij hik hjk hdi hdj hdk hRij hRik
  dsimp only at hmain
  have hLij_eq :
      ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
            (∏ a ∈ insert i (insert j (insert k e)), if x a then (-1 : ℤ) else 1)) / 1024 = 1) =
      ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ insert k e ∈ cleanPairTris f i j) := by
    ext e
    simp only [cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨he2, hi, hj, hk, hz⟩
      have hT5 : insert i (insert j (insert k e)) ∈ subsetsLe5 := by
        rw [subsetsLe5, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, hik, hi]),
            Finset.card_insert_of_notMem (by simp [hjk, hj]),
            Finset.card_insert_of_notMem hk, he2]
      have hzeq : (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ insert i (insert j (insert k e)), if x a then (-1 : ℤ) else 1)) / 1024 =
          zCoeff f (insert i (insert j (insert k e))) := by
        rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]; omega
      refine ⟨he2, hi, hj, hk, by rw [Finset.card_insert_of_notMem hk, he2],
        by simp [hik, hi], by simp [hjk, hj], hzeq ▸ hz⟩
    · rintro ⟨he2, hi, hj, hk, _, _, _, hz⟩
      have hT5 : insert i (insert j (insert k e)) ∈ subsetsLe5 := by
        rw [subsetsLe5, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, hik, hi]),
            Finset.card_insert_of_notMem (by simp [hjk, hj]),
            Finset.card_insert_of_notMem hk, he2]
      have hzeq : (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ insert i (insert j (insert k e)), if x a then (-1 : ℤ) else 1)) / 1024 =
          zCoeff f (insert i (insert j (insert k e))) := by
        rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]; omega
      exact ⟨he2, hi, hj, hk, hzeq.trans hz⟩
  have hLik_eq :
      ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
            (∏ a ∈ insert i (insert k (insert j e)), if x a then (-1 : ℤ) else 1)) / 1024 = 1) =
      ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ insert j e ∈ cleanPairTris f i k) := by
    ext e
    simp only [cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨he2, hi, hj, hk, hz⟩
      have hT5 : insert i (insert k (insert j e)) ∈ subsetsLe5 := by
        rw [subsetsLe5, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, hik, hi]),
            Finset.card_insert_of_notMem (by simp [hjk.symm, hk]),
            Finset.card_insert_of_notMem hj, he2]
      have hzeq : (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ insert i (insert k (insert j e)), if x a then (-1 : ℤ) else 1)) / 1024 =
          zCoeff f (insert i (insert k (insert j e))) := by
        rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]; omega
      refine ⟨he2, hi, hj, hk, by rw [Finset.card_insert_of_notMem hj, he2],
        by simp [hij, hi], by simp [hjk.symm, hk], hzeq ▸ hz⟩
    · rintro ⟨he2, hi, hj, hk, _, _, _, hz⟩
      have hT5 : insert i (insert k (insert j e)) ∈ subsetsLe5 := by
        rw [subsetsLe5, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, hik, hi]),
            Finset.card_insert_of_notMem (by simp [hjk.symm, hk]),
            Finset.card_insert_of_notMem hj, he2]
      have hzeq : (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ insert i (insert k (insert j e)), if x a then (-1 : ℤ) else 1)) / 1024 =
          zCoeff f (insert i (insert k (insert j e))) := by
        rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]; omega
      exact ⟨he2, hi, hj, hk, hzeq.trans hz⟩
  rw [hLij_eq, hLik_eq]
  exact hmain

theorem s2_eq_91_low_anomaly_pair_count_raw :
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
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  have hPS_eq : ∀ i j : Fin 14,
      (∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T),
        if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                            (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
        else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                            (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
        else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                            (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
        else 0) = pairSlack f i j := fun i j => rawPairSlack_eq_pairSlack f hdeg i j
  simp_rw [hPS_eq]
  exact s2_eq_91_low_anomaly_pair_count_proof f hdeg h0 h1 hsd hs2

end DegreeSensitivity
