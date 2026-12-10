module

public import DegreeSensitivity.SelfDualHomology

@[expose] public section

/-!
# Formal Coset-Rigidity Exclusion of `P19` and Elementary Graph Obstruction for `P21`

Pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) of the two remaining combinatorial
obstructions for the `S_13(f) = 2` branch (`P21` and `P19`):

1. **`p21_no_zero_even_slack_deg5_dim14`**:
   For `P21` (`S_13 = 2`, `A_0 = 0`), no normalized degree-`≤ 5` Boolean function on `14`
   variables can attain even spectral energy `E_even = 16` (`R_2 + R_4 = 0`):
   all `8` positive quartics must contain `{u, v}` and match the `8` negative pairs `H`,
   forcing every vertex of the `8`-edge simple graph `H` on `12` vertices to have degree
   in `{0, 4, 8}`, which is impossible.

2. **`p19_no_codim2_affine_support_deg5_dim14`** (independent Lean 4 formalization of the
   Tier-4 expert `P19` coset-rigidity proof):
   For `P19` (`S_13 = 2`, `A_0 = 1`, `E_even = 24`, `R_2 + R_4 = 4`), no normalized
   degree-`≤ 5` Boolean function on `14` variables can have `supp(evenPartInt f)` contained
   in any codimension-`2` affine subspace `H` (specified by two distinct nonzero subsets
   `l₁, l₂ : Finset (Fin 14)` and signs `s₁, s₂ ∈ {-1, 1}` with `χ_{l₁}(x) = s₁ ∧ χ_{l₂}(x) = s₂`
   for all `x` where `evenPartInt f x ≠ 0`).
   Covers both `0 ∈ H` (`k ∈ {0, 1, 2}`) and `0 ∉ H` (Type A explicit evaluation `E(y) = -8`,
   and Type B `10 ≤ 4` pair-counting contradiction).

Note: Linking `E_even ∈ {16, 18, 20}` (for `P21`) to `E_even = 16`, and `E_even ∈ {20, 22, 24, 26}`
(for `P19`) to `E_even = 24` with codimension-`2` affine support, is the Kasami–Tokura (1970)
low-weight classification of `RM(4, 14)`, kept explicitly separated as a clean modular interface.
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Shared Helper: Extracting the Two Distinct Coordinates with `f(1 ⊕ e_i) = true` -/

private lemma exists_two_layer13_coords (f : BooleanFun 14) (hS13 : layerTrueCard f 13 = 2) :
    ∃ u v : Fin 14, u ≠ v ∧
      f (fun j => decide (j ≠ u)) = true ∧
      f (fun j => decide (j ≠ v)) = true := by
  let S : Finset (Fin 14) := Finset.univ.filter (fun i => f (fun j => decide (j ≠ i)) = true)
  have hScard : S.card = 2 := by
    have hsum := layerTrueCard_thirteen_eq_sum f
    have hcardZ : (S.card : ℤ) = ∑ i : Fin 14, boolToInt (f (fun j => decide (j ≠ i))) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro i _
      cases f (fun j => decide (j ≠ i)) <;> simp [boolToInt]
    omega
  obtain ⟨u, v, huv, hSeq⟩ := Finset.card_eq_two.mp hScard
  have hu : u ∈ S := hSeq.symm ▸ Finset.mem_insert_self u {v}
  have hv : v ∈ S := hSeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  exact ⟨u, v, huv, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩

private lemma evenPartInt_unit_eq_neg16 (f : BooleanFun 14)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    {u : Fin 14} (hu : f (fun j => decide (j ≠ u)) = true) :
    evenPartInt f (fun j => decide (j = u)) = -16 := by
  have hcomp : (fun j : Fin 14 => !decide (j = u)) = (fun j => decide (j ≠ u)) := by
    funext j; by_cases h : j = u <;> simp [h]
  unfold evenPartInt hInt
  rw [hcomp, h1 u, hu]
  norm_num [boolToInt]

/-! ### Part 1: Elementary 8-Edge Simple Graph Obstruction for `P21` (`E_even = 16`) -/

private lemma card_symmDiff_eq_sub (A B : Finset (Fin 14)) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  rw [h1, Finset.card_union_of_disjoint hd]
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at hb
  omega

private lemma empty_symmDiff (A : Finset (Fin 14)) : symmDiff ∅ A = A := by
  ext x; simp [Finset.mem_symmDiff]

private lemma symmDiff_empty (A : Finset (Fin 14)) : symmDiff A ∅ = A := by
  ext x; simp [Finset.mem_symmDiff]

private lemma walshSign_singleton (i : Fin 14) (y : Fin 14 → Bool) :
    walshSign ({i} : Finset (Fin 14)) y = if y i then -1 else 1 := by
  simp [walshSign]

private lemma symmDiff_eq_union_of_disjoint {A B : Finset (Fin 14)} (h : Disjoint A B) :
    symmDiff A B = A ∪ B := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_union]
  have hdisj := Finset.disjoint_left.mp h
  tauto

private lemma disj_of_wt4 {A B : Finset (Fin 14)} (hA : A.card = 2) (hB : B.card = 2)
    (hAB : (symmDiff A B).card = 4) : Disjoint A B := by
  have := card_symmDiff_eq_sub A B
  have h0' : (A ∩ B).card = 0 := by omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0')

/-- **Elementary 8-Edge Simple Graph Obstruction for `P21`**:
No normalized `(14, 5)` Boolean function with `S_13(f) = 2` and `A_0 = 0` can have
even spectral energy `E_even = 16` (`R_2 + R_4 = 0`). -/
theorem p21_no_zero_even_slack_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hS13 : layerTrueCard f 13 = 2)
    (ha0 : layerA f 0 = 0)
    (hE16 : ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 = 16) :
    False := by
  have hS2 : layerTrueCard f 2 = 91 := (layer13_eq_2_forces_layerA0_zero_or_one f hdeg h0 h1 hS13).1
  obtain ⟨_, hA2, _, hA4, _⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
  rw [hS13, ha0] at hA2 hA4
  norm_num at hA2 hA4
  -- From `E_even = 16`, `A_0 = 0`, `A_2 = -8`, `A_4 = 8`: `R_2 = 0` and `R_4 = 0`.
  have hR24_zero :
      (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T + 1)) +
      (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T - 1)) = 0 := by
    rw [sum_evenSubsetsLe4_eq_layers] at hE16
    have hE0 : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2 = 0 := by
      have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
      rw [h0set, Finset.sum_singleton, ← layerA_zero, ha0]; norm_num
    have h2 : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T + 1) =
        (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) + layerA f 2 := by
      unfold layerA; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T _; ring
    have h4 : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T - 1) =
        (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) - layerA f 4 := by
      unfold layerA; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro T _; ring
    linarith
  have hR2_nonneg : 0 ≤ ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T + 1) :=
    Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ -1 <;> nlinarith)
  have hR4_nonneg : 0 ≤ ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T - 1) :=
    Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ 0 <;> nlinarith)
  have hR2_0 : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T + 1) = 0 := by linarith
  have hR4_0 : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
      zCoeff f T * (zCoeff f T - 1) = 0 := by linarith
  have hz2_std : ∀ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      zCoeff f P = -1 ∨ zCoeff f P = 0 := by
    intro P hP
    have hle : zCoeff f P * (zCoeff f P + 1) ≤ 0 := by
      have := Finset.single_le_sum (f := fun T => zCoeff f T * (zCoeff f T + 1))
        (fun T _ => by by_cases h : zCoeff f T ≤ -1 <;> nlinarith) hP
      linarith
    have hge : 0 ≤ zCoeff f P * (zCoeff f P + 1) := by by_cases h : zCoeff f P ≤ -1 <;> nlinarith
    have hmul0 : zCoeff f P * (zCoeff f P + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h0' | h1'
    · exact Or.inr h0'
    · exact Or.inl (by linarith)
  have hz4_std : ∀ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
      zCoeff f Q = 0 ∨ zCoeff f Q = 1 := by
    intro Q hQ
    have hle : zCoeff f Q * (zCoeff f Q - 1) ≤ 0 := by
      have := Finset.single_le_sum (f := fun T => zCoeff f T * (zCoeff f T - 1))
        (fun T _ => by by_cases h : zCoeff f T ≤ 0 <;> nlinarith) hQ
      linarith
    have hge : 0 ≤ zCoeff f Q * (zCoeff f Q - 1) := by by_cases h : zCoeff f Q ≤ 0 <;> nlinarith
    have hmul0 : zCoeff f Q * (zCoeff f Q - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h0' | h1'
    · exact Or.inl h0'
    · exact Or.inr (by linarith)
  -- Pick the two coordinates `u ≠ v` with `f(1 ⊕ e_u) = f(1 ⊕ e_v) = true`.
  obtain ⟨u, v, huv, hfu, hfv⟩ := exists_two_layer13_coords f hS13
  -- For any `c ∈ {u, v}`, `D_2(c) = 0` and `D_4(c) = 8`, so all `z_P = -1` avoid `c` and all `z_Q = 1` contain `c`.
  have hcoord_rigidity : ∀ c : Fin 14, f (fun j => decide (j ≠ c)) = true →
      (∀ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f P = -1 → c ∉ P) ∧
      (∀ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f Q = 1 → c ∈ Q) := by
    intro c hfc
    have heval := evenPartInt_eq_sum f hdeg (fun j => decide (j = c))
    rw [evenPartInt_unit_eq_neg16 f h1 hfc, sum_evenSubsetsLe4_eq_layers] at heval
    have h0t : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * walshSign T (fun j => decide (j = c)) = 0 := by
      have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
      rw [h0set, Finset.sum_singleton, walshSign_empty, mul_one, ← layerA_zero, ha0]
    let D2c : ℤ := ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      if c ∈ P then zCoeff f P else 0
    let D4c : ℤ := ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
      if c ∈ Q then zCoeff f Q else 0
    have h2t : ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
        zCoeff f P * walshSign P (fun j => decide (j = c)) = layerA f 2 - 2 * D2c := by
      unfold layerA D2c; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro P _
      rw [walshSign_unit]; by_cases hc : c ∈ P <;> simp [hc] <;> ring_nf
    have h4t : ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
        zCoeff f Q * walshSign Q (fun j => decide (j = c)) = layerA f 4 - 2 * D4c := by
      unfold layerA D4c; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro Q _
      rw [walshSign_unit]; by_cases hc : c ∈ Q <;> simp [hc] <;> ring_nf
    rw [h0t, h2t, h4t, hA2, hA4] at heval
    have hDsum : D2c + D4c = 8 := by linarith
    have hD2_le : D2c ≤ 0 := by
      apply Finset.sum_nonpos; intro P hP
      by_cases hc : c ∈ P
      · simp only [hc, ↓reduceIte]; rcases hz2_std P hP with h | h <;> omega
      · simp [hc]
    have hD4_le : D4c ≤ 8 := by
      have : D4c ≤ layerA f 4 := by
        unfold D4c layerA
        apply Finset.sum_le_sum; intro Q hQ
        by_cases hc : c ∈ Q
        · simp [hc]
        · simp only [hc, ↓reduceIte]; rcases hz4_std Q hQ with h | h <;> omega
      linarith
    have hD2_0 : D2c = 0 := by linarith
    have hD4_8 : D4c = 8 := by linarith
    constructor
    · intro P hP hzP hcP
      have hle : (if c ∈ P then zCoeff f P else 0) ≥ D2c :=
        Finset.single_le_sum (f := fun T => -(if c ∈ T then zCoeff f T else 0))
          (fun T hT => by
            by_cases hc : c ∈ T
            · simp only [hc, ↓reduceIte]; rcases hz2_std T hT with h | h <;> omega
            · simp [hc]) hP |> fun h => by
              rw [Finset.sum_neg_distrib] at h; linarith
      simp [hcP, hzP, hD2_0] at hle
    · intro Q hQ hzQ
      by_contra hnotc
      have hdiff : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
          (zCoeff f T - if c ∈ T then zCoeff f T else 0) = 0 := by
        rw [Finset.sum_sub_distrib]; change layerA f 4 - D4c = 0; linarith
      have hsingle : (zCoeff f Q - if c ∈ Q then zCoeff f Q else 0) ≤ 0 := by
        have := Finset.single_le_sum
          (f := fun T => zCoeff f T - if c ∈ T then zCoeff f T else 0)
          (fun T hT => by
            by_cases hc : c ∈ T
            · simp [hc]
            · simp only [hc, ↓reduceIte, sub_zero]; rcases hz4_std T hT with h | h <;> omega) hQ
        linarith
      simp [hnotc, hzQ] at hsingle
  obtain ⟨hP_no_u, hQ_has_u⟩ := hcoord_rigidity u hfu
  obtain ⟨hP_no_v, hQ_has_v⟩ := hcoord_rigidity v hfv
  -- Define the 8-edge simple graph `H` of pairs `P` outside `{u, v}` with `z_{P ∪ {u, v}} = 1`.
  let H : Finset (Finset (Fin 14)) :=
    (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))).filter
      (fun P => u ∉ P ∧ v ∉ P ∧ zCoeff f (insert u (insert v P)) = 1)
  let Qpos : Finset (Finset (Fin 14)) :=
    (Finset.powersetCard 4 (Finset.univ : Finset (Fin 14))).filter (fun Q => zCoeff f Q = 1)
  have hQpos_card : Qpos.card = 8 := by
    have hsum : layerA f 4 = (Qpos.card : ℤ) := by
      unfold layerA Qpos; rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro Q hQ
      rcases hz4_std Q hQ with h | h <;> simp [h]
    omega
  have hH_card : H.card = 8 := by
    rw [← hQpos_card]
    apply Finset.card_bij (fun P _ => insert u (insert v P))
    · intro P hP
      obtain ⟨hP2, hnu, hnv, hz1⟩ := Finset.mem_filter.mp hP
      have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP2).2
      have hcard4 : (insert u (insert v P)).card = 4 := by
        have hu' : u ∉ insert v P := by simp [huv, hnu]
        rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hnv, hPcard]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard4⟩, hz1⟩
    · intro P₁ hP₁ P₂ hP₂ hEq
      obtain ⟨_, hnu1, hnv1, _⟩ := Finset.mem_filter.mp hP₁
      obtain ⟨_, hnu2, hnv2, _⟩ := Finset.mem_filter.mp hP₂
      have hu1' : u ∉ insert v P₁ := by simp [huv, hnu1]
      have hu2' : u ∉ insert v P₂ := by simp [huv, hnu2]
      have h1' := congrArg (fun S => (S.erase u).erase v) hEq
      simpa [Finset.erase_insert hu1', Finset.erase_insert hu2',
        Finset.erase_insert hnv1, Finset.erase_insert hnv2] using h1'
    · intro Q hQ
      obtain ⟨hQ4, hz1⟩ := Finset.mem_filter.mp hQ
      have huQ : u ∈ Q := hQ_has_u Q hQ4 hz1
      have hvQ : v ∈ Q := hQ_has_v Q hQ4 hz1
      let P := (Q.erase u).erase v
      have hQeq : insert u (insert v P) = Q := by
        have hv' : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvQ⟩
        rw [Finset.insert_erase hv', Finset.insert_erase huQ]
      have hPcard : P.card = 2 := by
        have hQcard : Q.card = 4 := (Finset.mem_powersetCard.mp hQ4).2
        have hv' : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvQ⟩
        rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem huQ, hQcard]
      refine ⟨P, ?_, hQeq⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hPcard⟩, ?_, ?_, ?_⟩
      · simp [P, huv]
      · simp [P]
      · rwa [hQeq]
  -- Show `zCoeff f P = -1` for every `P ∈ H`, by evaluating `evenPartInt f (e_w + e_{w'})`!
  -- Actually even simpler: for `P = {w, w'} ∈ H`, evaluate `evenPartInt f (e_w + e_{w'})`:
  -- Wait: on `P = {w, w'}`, `D(w) = 0, D(w') = 0` (`f(1 ⊕ e_w) = f(1 ⊕ e_{w'}) = false` since `S_13 = 2`!),
  -- so `evenPartInt f (e_w + e_{w'}) = 4 * (z_P + D_4(w, w'))`!
  -- And `D_4(w, w') = z_{insert u (insert v P)} = 1` (since EVERY positive quartic contains `{u, v}`!).
  -- Since `evenPartInt f (e_w + e_{w'}) ∈ {-16, 0, 16}`, `z_P + 1` is divisible by 4, forcing `z_P = -1`!
  have hf_other_false : ∀ w : Fin 14, w ≠ u → w ≠ v → f (fun j => decide (j ≠ w)) = false := by
    intro w hwu hwv
    by_contra htf
    have htrue : f (fun j => decide (j ≠ w)) = true := Bool.eq_true_of_not_eq_false htf
    let S : Finset (Fin 14) := Finset.univ.filter (fun i => f (fun j => decide (j ≠ i)) = true)
    have hScard : S.card = 2 := by
      have hsum := layerTrueCard_thirteen_eq_sum f
      have hcardZ : (S.card : ℤ) = ∑ i : Fin 14, boolToInt (f (fun j => decide (j ≠ i))) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro i _
        cases f (fun j => decide (j ≠ i)) <;> simp [boolToInt]
      omega
    have hsub : ({u, v, w} : Finset (Fin 14)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({u, v, w} : Finset (Fin 14)).card = 3 := by
      have hu' : u ∉ ({v, w} : Finset (Fin 14)) := by simp [huv, Ne.symm hwu]
      rw [Finset.card_insert_of_notMem hu', Finset.card_pair (Ne.symm hwv)]
    have := Finset.card_le_card hsub
    omega
  -- Helper: `D_2(w) + D_4(w) = 0` for `w ∉ {u, v}`.
  have hDw_zero : ∀ w : Fin 14, w ≠ u → w ≠ v →
      (∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), if w ∈ P then zCoeff f P else 0) +
      (∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), if w ∈ Q then zCoeff f Q else 0) = 0 := by
    intro w hwu hwv
    have hcomp : (fun j : Fin 14 => !decide (j = w)) = (fun j => decide (j ≠ w)) := by
      funext j; by_cases h : j = w <;> simp [h]
    have hEw : evenPartInt f (fun j => decide (j = w)) = 0 := by
      unfold evenPartInt hInt; rw [hcomp, h1 w, hf_other_false w hwu hwv]; norm_num [boolToInt]
    have heval := evenPartInt_eq_sum f hdeg (fun j => decide (j = w))
    rw [hEw, sum_evenSubsetsLe4_eq_layers] at heval
    have h0t : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)),
        zCoeff f T * walshSign T (fun j => decide (j = w)) = 0 := by
      have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
      rw [h0set, Finset.sum_singleton, walshSign_empty, mul_one, ← layerA_zero, ha0]
    have h2t : ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
        zCoeff f P * walshSign P (fun j => decide (j = w)) =
        layerA f 2 - 2 * ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
          if w ∈ P then zCoeff f P else 0 := by
      unfold layerA; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro P _
      rw [walshSign_unit]; by_cases hw : w ∈ P <;> simp [hw] <;> ring_nf
    have h4t : ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
        zCoeff f Q * walshSign Q (fun j => decide (j = w)) =
        layerA f 4 - 2 * ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
          if w ∈ Q then zCoeff f Q else 0 := by
      unfold layerA; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro Q _
      rw [walshSign_unit]; by_cases hw : w ∈ Q <;> simp [hw] <;> ring_nf
    rw [h0t, h2t, h4t, hA2, hA4] at heval
    linarith
  -- Show `zCoeff f P = -1` for every `P ∈ H`, and `zCoeff f P = 0` for every other pair `P`.
  have hzP_of_mem_H : ∀ P ∈ H, zCoeff f P = -1 := by
    intro P hP
    obtain ⟨hP2, hnu, hnv, hzQ1⟩ := Finset.mem_filter.mp hP
    obtain ⟨w1, w2, hw12, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP2).2
    have hw1u : w1 ≠ u := fun h => hnu (by simp [h])
    have hw1v : w1 ≠ v := fun h => hnv (by simp [h])
    have hw2u : w2 ≠ u := fun h => hnu (by simp [h])
    have hw2v : w2 ≠ v := fun h => hnv (by simp [h])
    let xP : Fin 14 → Bool := fun j => decide (j = w1 ∨ j = w2)
    have heval := evenPartInt_eq_sum f hdeg xP
    rw [sum_evenSubsetsLe4_eq_layers] at heval
    have h0t : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T xP = 0 := by
      have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
      rw [h0set, Finset.sum_singleton, walshSign_empty, mul_one, ← layerA_zero, ha0]
    have hpair_exp : ∀ j : ℕ,
        ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T xP =
          layerA f j
          - 2 * (∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)), if w1 ∈ T then zCoeff f T else 0)
          - 2 * (∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)), if w2 ∈ T then zCoeff f T else 0)
          + 4 * (∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 14)),
              if w1 ∈ T ∧ w2 ∈ T then zCoeff f T else 0) := by
      intro j; unfold layerA
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T _
      rw [walshSign_pair T hw12]
      by_cases h1' : w1 ∈ T <;> by_cases h2' : w2 ∈ T <;> simp [h1', h2'] <;> ring_nf
    rw [h0t, hpair_exp 2, hpair_exp 4, hA2, hA4] at heval
    have hDw1 := hDw_zero w1 hw1u hw1v
    have hDw2 := hDw_zero w2 hw2u hw2v
    -- Sum of pairs containing `{w1, w2}` is just `zCoeff f {w1, w2}`!
    have hsumP2 :
        ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
            (if w1 ∈ T ∧ w2 ∈ T then zCoeff f T else 0) = zCoeff f {w1, w2} := by
      rw [Finset.sum_eq_single ({w1, w2} : Finset (Fin 14))]
      · simp
      · intro T hT hne
        have hT2 : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
        split_ifs with hmem
        · exfalso; apply hne
          have hsub : ({w1, w2} : Finset (Fin 14)) ⊆ T := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> [exact hmem.1; exact hmem.2]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hT2, Finset.card_pair hw12])).symm
        · rfl
      · intro h; exfalso; apply h
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hw12⟩
    -- Sum of quartics containing `{w1, w2}` is just `zCoeff f {u, v, w1, w2} = 1`!
    let Q0 : Finset (Fin 14) := insert u (insert v {w1, w2})
    have hQ0_card : Q0.card = 4 := by
      have hu' : u ∉ insert v ({w1, w2} : Finset (Fin 14)) := by simp [huv, Ne.symm hw1u, Ne.symm hw2u]
      have hv' : v ∉ ({w1, w2} : Finset (Fin 14)) := by simp [Ne.symm hw1v, Ne.symm hw2v]
      rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv', Finset.card_pair hw12]
    have hsumQ4 :
        ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
            (if w1 ∈ Q ∧ w2 ∈ Q then zCoeff f Q else 0) = 1 := by
      rw [Finset.sum_eq_single Q0]
      · simp [Q0, hzQ1]
      · intro Q hQ hne
        split_ifs with hmem
        · rcases hz4_std Q hQ with h0' | h1'
          · exact h0'
          · exfalso; apply hne
            have huQ := hQ_has_u Q hQ h1'
            have hvQ := hQ_has_v Q hQ h1'
            have hsub : Q0 ⊆ Q := by
              intro x hx; simp only [Q0, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> [exact huQ; exact hvQ; exact hmem.1; exact hmem.2]
            have hQcard : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hQcard, hQ0_card])).symm
        · rfl
      · intro h; exfalso; apply h
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ0_card⟩
    rw [hsumP2, hsumQ4] at heval
    have h4eq : evenPartInt f xP = 4 * (zCoeff f {w1, w2} + 1) := by linarith
    rcases hz2_std {w1, w2} hP2 with hneg | hzero
    · exact hneg
    · rw [hzero] at h4eq
      rcases evenPartInt_values f xP with hv' | hv' | hv' <;> linarith
  -- Since `H.card = 8` and `A_2 = -8`, EVERY pair `P ∉ H` has `zCoeff f P = 0`!
  have hzP_eq_neg_ite : ∀ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      zCoeff f P = if P ∈ H then -1 else 0 := by
    have hH_sub : H ⊆ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)) := Finset.filter_subset _ _
    have hrest_zero : ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)) \ H, zCoeff f P = 0 := by
      have htot := Finset.sum_sdiff hH_sub (f := zCoeff f)
      have hHsum : ∑ P ∈ H, zCoeff f P = -8 := by
        calc ∑ P ∈ H, zCoeff f P = ∑ _P ∈ H, (-1 : ℤ) := Finset.sum_congr rfl hzP_of_mem_H
          _ = -8 := by rw [Finset.sum_const, hH_card]; norm_num
      change (∑ P ∈ Finset.powersetCard 2 Finset.univ \ H, zCoeff f P) + ∑ P ∈ H, zCoeff f P = layerA f 2 at htot
      linarith
    intro P hP
    by_cases hpH : P ∈ H
    · simp [hpH, hzP_of_mem_H P hpH]
    · simp only [hpH, ↓reduceIte]
      have hmem : P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)) \ H :=
        Finset.mem_sdiff.mpr ⟨hP, hpH⟩
      have hle : -zCoeff f P ≤ 0 := by
        have := Finset.single_le_sum (f := fun T => -zCoeff f T)
          (fun T hT => by
            have hT2 := (Finset.mem_sdiff.mp hT).1
            rcases hz2_std T hT2 with h | h <;> omega) hmem
        rw [Finset.sum_neg_distrib, hrest_zero, neg_zero] at this
        exact this
      rcases hz2_std P hP with h | h <;> omega
  -- Now evaluate `evenPartInt f (e_u + e_w)` for EVERY `w ∉ {u, v}`!
  -- Because `Qpos = {insert u (insert v P) : P ∈ H}` and `{P : z_P = -1} = H`,
  -- `evenPartInt f (e_u + e_w) = -2 * (8 - 2 * deg_H(w))`!
  let degH : Fin 14 → ℕ := fun w => (H.filter (fun P => w ∈ P)).card
  have hdeg_vals : ∀ w : Fin 14, w ≠ u → w ≠ v → degH w = 0 ∨ degH w = 4 ∨ degH w = 8 := by
    intro w hwu hwv
    let xuw : Fin 14 → Bool := fun j => decide (j = u ∨ j = w)
    have heval := evenPartInt_eq_sum f hdeg xuw
    rw [sum_evenSubsetsLe4_eq_layers] at heval
    have h0t : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), zCoeff f T * walshSign T xuw = 0 := by
      have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
      rw [h0set, Finset.sum_singleton, walshSign_empty, mul_one, ← layerA_zero, ha0]
    have h2t : ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f P * walshSign P xuw =
        -∑ P ∈ H, walshSign P xuw := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f P * walshSign P xuw
          = ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
              if P ∈ H then -walshSign P xuw else 0 := by
            apply Finset.sum_congr rfl; intro P hP
            rw [hzP_eq_neg_ite P hP]; split_ifs <;> ring
        _ = ∑ P ∈ H, (-walshSign P xuw) := by
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext P; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun h => (Finset.mem_filter.mp h).1
    have h4t : ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f Q * walshSign Q xuw =
        -∑ P ∈ H, walshSign P xuw := by
      calc ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f Q * walshSign Q xuw
          = ∑ Q ∈ Qpos, walshSign Q xuw := by
            calc ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f Q * walshSign Q xuw
                = ∑ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
                    if zCoeff f Q = 1 then walshSign Q xuw else 0 := by
                  apply Finset.sum_congr rfl; intro Q hQ
                  rcases hz4_std Q hQ with h | h <;> simp [h]
              _ = ∑ Q ∈ Qpos, walshSign Q xuw := by rw [← Finset.sum_filter]
        _ = ∑ P ∈ H, walshSign (insert u (insert v P)) xuw := by
            symm
            apply Finset.sum_nbij (fun P => insert u (insert v P))
            · intro P hP
              obtain ⟨hP2, hnu, hnv, hz1⟩ := Finset.mem_filter.mp hP
              have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP2).2
              have hcard4 : (insert u (insert v P)).card = 4 := by
                have hu' : u ∉ insert v P := by simp [huv, hnu]
                rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hnv, hPcard]
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard4⟩, hz1⟩
            · intro P₁ hP₁ P₂ hP₂ hEq
              obtain ⟨_, hnu1, hnv1, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hP₁)
              obtain ⟨_, hnu2, hnv2, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hP₂)
              have hu1' : u ∉ insert v P₁ := by simp [huv, hnu1]
              have hu2' : u ∉ insert v P₂ := by simp [huv, hnu2]
              have h1' := congrArg (fun S => (S.erase u).erase v) hEq
              simpa [Finset.erase_insert hu1', Finset.erase_insert hu2',
                Finset.erase_insert hnv1, Finset.erase_insert hnv2] using h1'
            · intro Q hQ
              obtain ⟨hQ4, hz1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hQ)
              have huQ := hQ_has_u Q hQ4 hz1
              have hvQ := hQ_has_v Q hQ4 hz1
              let P := (Q.erase u).erase v
              have hQeq : insert u (insert v P) = Q := by
                have hv' : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvQ⟩
                rw [Finset.insert_erase hv', Finset.insert_erase huQ]
              have hPcard : P.card = 2 := by
                have hQcard : Q.card = 4 := (Finset.mem_powersetCard.mp hQ4).2
                have hv' : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvQ⟩
                rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem huQ, hQcard]
              refine ⟨P, Finset.mem_coe.mpr ?_, hQeq⟩
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨⟨Finset.subset_univ _, hPcard⟩, by simp [P, huv], by simp [P], by rwa [hQeq]⟩
            · intro _ _; rfl
        _ = -∑ P ∈ H, walshSign P xuw := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro P hP
            obtain ⟨_, hnu, hnv, _⟩ := Finset.mem_filter.mp hP
            have hu' : u ∉ insert v P := by simp [huv, hnu]
            rw [walshSign_insert hu', walshSign_insert hnv]
            have hxu : xuw u = true := by simp [xuw]
            have hxv : xuw v = false := by simp [xuw, Ne.symm huv, Ne.symm hwv]
            simp [hxu, hxv]
    have hH_walsh : ∑ P ∈ H, walshSign P xuw = 8 - 2 * (degH w : ℤ) := by
      have hterm : ∀ P ∈ H, walshSign P xuw = if w ∈ P then (-1 : ℤ) else 1 := by
        intro P hP
        obtain ⟨_, hnu, _, _⟩ := Finset.mem_filter.mp hP
        rw [walshSign_pair P (Ne.symm hwu)]
        simp [hnu]
      calc ∑ P ∈ H, walshSign P xuw
          = ∑ P ∈ H, ((1 : ℤ) - if w ∈ P then 2 else 0) := by
            apply Finset.sum_congr rfl; intro P hP
            rw [hterm P hP]; by_cases hw : w ∈ P <;> simp [hw]
        _ = (H.card : ℤ) - 2 * (degH w : ℤ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            have h2sum : ∑ P ∈ H, (if w ∈ P then (2 : ℤ) else 0) = 2 * (degH w : ℤ) := by
              unfold degH; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro P _; by_cases hw : w ∈ P <;> simp [hw]
            rw [h2sum]
        _ = 8 - 2 * (degH w : ℤ) := by rw [hH_card]; norm_num
    rw [h0t, h2t, h4t, hH_walsh] at heval
    rcases evenPartInt_values f xuw with hv' | hv' | hv' <;> omega
  -- Simple graph contradiction on `H` (8 edges, all vertex degrees in `{0, 4, 8}`):
  have hdeg_uv : degH u = 0 ∧ degH v = 0 := by
    constructor
    · unfold degH; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP; exact (Finset.mem_filter.mp hP).2.1
    · unfold degH; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP; exact (Finset.mem_filter.mp hP).2.2.1
  have hdeg_all : ∀ w : Fin 14, degH w = 0 ∨ degH w = 4 ∨ degH w = 8 := by
    intro w
    by_cases hwu : w = u
    · subst hwu; exact Or.inl hdeg_uv.1
    · by_cases hwv : w = v
      · subst hwv; exact Or.inl hdeg_uv.2
      · exact hdeg_vals w hwu hwv
  -- Handshaking lemma: `∑ w : Fin 14, degH w = 2 * H.card = 16`.
  have hhandshake : ∑ w : Fin 14, degH w = 16 := by
    calc ∑ w : Fin 14, degH w
        = ∑ w : Fin 14, ∑ P ∈ H, if w ∈ P then 1 else 0 := by
          apply Finset.sum_congr rfl; intro w _; unfold degH; rw [Finset.card_filter]
      _ = ∑ P ∈ H, ∑ w : Fin 14, if w ∈ P then 1 else 0 := Finset.sum_comm
      _ = ∑ _P ∈ H, 2 := by
          apply Finset.sum_congr rfl; intro P hP
          rw [← Finset.card_filter]
          have hf : Finset.univ.filter (fun w : Fin 14 => w ∈ P) = P := by ext w; simp
          rw [hf]
          exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
      _ = 16 := by rw [Finset.sum_const, smul_eq_mul, hH_card]
  -- Neighbors of any vertex `w₀` in `H` must have positive degree `≥ 4`, and there are `degH w₀` of them!
  have hnbr_bound : ∀ w₀ : Fin 14,
      let N0 := (Finset.univ : Finset (Fin 14)).filter (fun w => w ≠ w₀ ∧ ({w₀, w} : Finset (Fin 14)) ∈ H)
      N0.card = degH w₀ ∧ ∀ w ∈ N0, 4 ≤ degH w := by
    intro w₀
    dsimp only
    constructor
    · unfold degH
      apply Finset.card_bij (fun w _ => ({w₀, w} : Finset (Fin 14)))
      · intro w hw
        obtain ⟨_, hne, hmem⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hmem, Finset.mem_insert_self w₀ {w}⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        have h1ne := (Finset.mem_filter.mp hw₁).2.1
        have h2ne := (Finset.mem_filter.mp hw₂).2.1
        have h1not : w₀ ∉ ({w₁} : Finset (Fin 14)) := by simp [Ne.symm h1ne]
        have h2not : w₀ ∉ ({w₂} : Finset (Fin 14)) := by simp [Ne.symm h2ne]
        have := congrArg (fun S => S.erase w₀) hEq
        rw [Finset.erase_insert h1not, Finset.erase_insert h2not] at this
        exact Finset.singleton_injective this
      · intro P hP
        obtain ⟨hPH, hw0P⟩ := Finset.mem_filter.mp hP
        have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hPH).1).2
        have herase1 : (P.erase w₀).card = 1 := by rw [Finset.card_erase_of_mem hw0P, hP2]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase1
        have hwne : w ≠ w₀ := by
          have : w ∈ P.erase w₀ := hw.symm ▸ Finset.mem_singleton_self w
          exact (Finset.mem_erase.mp this).1
        have hPeq : ({w₀, w} : Finset (Fin 14)) = P := by
          rw [← Finset.insert_erase hw0P, hw]
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwne, hPeq.symm ▸ hPH⟩, hPeq⟩
    · intro w hw
      obtain ⟨_, _, hmem⟩ := Finset.mem_filter.mp hw
      have hpos : 0 < degH w := Finset.card_pos.mpr ⟨{w₀, w}, Finset.mem_filter.mpr ⟨hmem, by simp⟩⟩
      rcases hdeg_all w with h0' | h4' | h8' <;> omega
  -- Case split on whether any vertex has degree `8`!
  by_cases h8 : ∃ w₀ : Fin 14, degH w₀ = 8
  · obtain ⟨w₀, hw0⟩ := h8
    obtain ⟨hNcard, hNdeg⟩ := hnbr_bound w₀
    set N0 := (Finset.univ : Finset (Fin 14)).filter (fun w => w ≠ w₀ ∧ ({w₀, w} : Finset (Fin 14)) ∈ H)
    have hsum_N0 : 32 ≤ ∑ w ∈ N0, degH w := by
      calc 32 = ∑ _w ∈ N0, 4 := by rw [Finset.sum_const, smul_eq_mul, hNcard, hw0]
        _ ≤ ∑ w ∈ N0, degH w := Finset.sum_le_sum hNdeg
    have hle_tot : ∑ w ∈ N0, degH w ≤ ∑ w : Fin 14, degH w :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    omega
  · -- All degrees are in `{0, 4}`: `S4 = {w : degH w = 4}` has card `4`, contradicting `degH w₀ = 4`!
    push Not at h8
    let S4 : Finset (Fin 14) := Finset.univ.filter (fun w => degH w = 4)
    have h4card : 4 * S4.card = 16 := by
      have hsum_eq : ∑ w : Fin 14, degH w = ∑ w ∈ S4, 4 := by
        calc ∑ w : Fin 14, degH w
            = ∑ w : Fin 14, if degH w = 4 then 4 else 0 := by
              apply Finset.sum_congr rfl; intro w _
              rcases hdeg_all w with h0' | h4' | h8'
              · simp [h0']
              · simp [h4']
              · exact absurd h8' (h8 w)
          _ = ∑ w ∈ S4, 4 := by rw [← Finset.sum_filter]
      rw [hhandshake, Finset.sum_const, smul_eq_mul] at hsum_eq
      omega
    have hS4_card : S4.card = 4 := by omega
    obtain ⟨w₀, hw0⟩ := Finset.card_pos.mp (by omega : 0 < S4.card)
    have hw0_deg : degH w₀ = 4 := (Finset.mem_filter.mp hw0).2
    obtain ⟨hNcard, hNdeg⟩ := hnbr_bound w₀
    set N0 := (Finset.univ : Finset (Fin 14)).filter (fun w => w ≠ w₀ ∧ ({w₀, w} : Finset (Fin 14)) ∈ H)
    have hN_sub : N0 ⊆ S4.erase w₀ := by
      intro w hw
      have hne : w ≠ w₀ := (Finset.mem_filter.mp hw).2.1
      have hge4 := hNdeg w hw
      have h4' : degH w = 4 := by
        rcases hdeg_all w with h0' | h4' | h8'
        · omega
        · exact h4'
        · exact absurd h8' (h8 w)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4'⟩⟩
    have hle := Finset.card_le_card hN_sub
    rw [hNcard, hw0_deg, Finset.card_erase_of_mem hw0, hS4_card] at hle
    omega

/-! ### Part 2: Complete Coset-Rigidity Exclusion of `P19` -/

private lemma even_coset_rigidity (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    {l : Finset (Fin 14)} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (haff : ∀ x : Fin 14 → Bool, evenPartInt f x ≠ 0 → walshSign l x = s)
    (T : Finset (Fin 14)) (hT : T ∈ evenSubsetsLe4) (hzT : zCoeff f T ≠ 0) :
    symmDiff T l ∈ evenSubsetsLe4 ∧ zCoeff f (symmDiff T l) = s * zCoeff f T := by
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- Compute `∑ x, evenPartInt f x * walshSign (symmDiff T l) x` in two ways!
  have h1 :
      ∑ x : Fin 14 → Bool, evenPartInt f x * walshSign (symmDiff T l) x =
        s * ((2 : ℤ) ^ 14 * zCoeff f T) := by
    calc ∑ x : Fin 14 → Bool, evenPartInt f x * walshSign (symmDiff T l) x
        = ∑ x : Fin 14 → Bool, s * (evenPartInt f x * walshSign T x) := by
          apply Finset.sum_congr rfl; intro x _
          by_cases hEx : evenPartInt f x = 0
          · simp [hEx]
          · rw [← walshSign_mul, haff x hEx]; ring
      _ = s * ∑ x : Fin 14 → Bool, evenPartInt f x * walshSign T x := by rw [← Finset.mul_sum]
      _ = s * ∑ x : Fin 14 → Bool,
            ∑ S ∈ evenSubsetsLe4, zCoeff f S * (walshSign S x * walshSign T x) := by
          congr 1; apply Finset.sum_congr rfl; intro x _
          rw [evenPartInt_eq_sum f hdeg x, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro S _; ring
      _ = s * ∑ S ∈ evenSubsetsLe4, zCoeff f S * ∑ x : Fin 14 → Bool, walshSign S x * walshSign T x := by
          congr 1; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _; rw [← Finset.mul_sum]
      _ = s * ((2 : ℤ) ^ 14 * zCoeff f T) := by
          congr 1; simp_rw [sum_walshSign_mul]
          rw [Finset.sum_eq_single T]
          · simp [mul_comm]
          · intro S _ hST; simp [hST]
          · intro h; exact absurd hT h
  have h2 :
      ∑ x : Fin 14 → Bool, evenPartInt f x * walshSign (symmDiff T l) x =
        if symmDiff T l ∈ evenSubsetsLe4 then (2 : ℤ) ^ 14 * zCoeff f (symmDiff T l) else 0 := by
    calc ∑ x : Fin 14 → Bool, evenPartInt f x * walshSign (symmDiff T l) x
        = ∑ x : Fin 14 → Bool,
            ∑ S ∈ evenSubsetsLe4, zCoeff f S * (walshSign S x * walshSign (symmDiff T l) x) := by
          apply Finset.sum_congr rfl; intro x _
          rw [evenPartInt_eq_sum f hdeg x, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro S _; ring
      _ = ∑ S ∈ evenSubsetsLe4,
            zCoeff f S * ∑ x : Fin 14 → Bool, walshSign S x * walshSign (symmDiff T l) x := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _; rw [← Finset.mul_sum]
      _ = if symmDiff T l ∈ evenSubsetsLe4 then (2 : ℤ) ^ 14 * zCoeff f (symmDiff T l) else 0 := by
          simp_rw [sum_walshSign_mul]
          by_cases hmem : symmDiff T l ∈ evenSubsetsLe4
          · simp only [hmem, ↓reduceIte]
            rw [Finset.sum_eq_single (symmDiff T l)]
            · simp [mul_comm]
            · intro S _ hne; simp [hne]
            · intro h; exact absurd hmem h
          · simp only [hmem, ↓reduceIte]
            apply Finset.sum_eq_zero; intro S hS
            have hne : S ≠ symmDiff T l := fun h => hmem (h ▸ hS)
            simp [hne]
  by_cases hmem : symmDiff T l ∈ evenSubsetsLe4
  · simp only [hmem, ↓reduceIte] at h2
    have hpow : ((2 : ℤ) ^ 14) ≠ 0 := by norm_num
    refine ⟨hmem, mul_left_cancel₀ hpow ?_⟩
    linarith
  · simp only [hmem, ↓reduceIte] at h2
    have hzero : s * ((2 : ℤ) ^ 14 * zCoeff f T) = 0 := by linarith
    rcases hs with rfl | rfl <;> omega

private def evenTermSlack (T : Finset (Fin 14)) (z : ℤ) : ℤ :=
  if T.card = 2 then z * (z + 1) else if T.card = 4 then z * (z - 1) else 0

private lemma evenTermSlack_nonneg (T : Finset (Fin 14)) (z : ℤ) : 0 ≤ evenTermSlack T z := by
  unfold evenTermSlack
  split_ifs
  · by_cases h : z ≤ -1 <;> nlinarith
  · by_cases h : z ≤ 0 <;> nlinarith
  · exact le_refl 0

private lemma evenTermSlack_ge_two_of_abs_ge_two {T : Finset (Fin 14)}
    (hT : T.card = 2 ∨ T.card = 4) {z : ℤ} (hz : z ≤ -2 ∨ 2 ≤ z) :
    2 ≤ evenTermSlack T z := by
  unfold evenTermSlack
  rcases hT with h2 | h4
  · simp only [h2, ↓reduceIte]
    rcases hz with h | h <;> nlinarith
  · simp only [h4, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rcases hz with h | h <;> nlinarith

/-- **Complete Coset-Rigidity Exclusion of `P19` (`S_13 = 2`, `A_0 = 1`, `E_even = 24`)**:
If `f` is a normalized `(14, 5)` Boolean function with `S_13(f) = 2`, `A_0 = 1`,
`E_even = 24`, and `supp(evenPartInt f)` lies inside a codimension-2 affine subspace
`{x : χ_{l₁}(x) = s₁ ∧ χ_{l₂}(x) = s₂}` (`l₁, l₂ ≠ ∅`, `l₁ ≠ l₂`, `s₁, s₂ ∈ {-1, 1}`),
then `False`. -/
theorem p19_no_codim2_affine_support_deg5_dim14 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hS13 : layerTrueCard f 13 = 2)
    (ha1 : layerA f 0 = 1)
    (hE24 : ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 = 24)
    (l₁ l₂ : Finset (Fin 14)) (hl₁_ne : l₁ ≠ ∅) (hl₂_ne : l₂ ≠ ∅) (hl₁₂ : l₁ ≠ l₂)
    (s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (haff : ∀ x : Fin 14 → Bool, evenPartInt f x ≠ 0 → walshSign l₁ x = s₁ ∧ walshSign l₂ x = s₂) :
    False := by
  have hS2 : layerTrueCard f 2 = 91 := (layer13_eq_2_forces_layerA0_zero_or_one f hdeg h0 h1 hS13).1
  obtain ⟨_, hA2, _, hA4, _⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
  rw [hS13, ha1] at hA2 hA4
  norm_num at hA2 hA4
  -- `R_even = ∑_{T ∈ evenSubsetsLe4} evenTermSlack T (zCoeff f T) = 4`.
  have hReven_eq4 : ∑ T ∈ evenSubsetsLe4, evenTermSlack T (zCoeff f T) = 4 := by
    rw [sum_evenSubsetsLe4_eq_layers] at hE24 ⊢
    have hE0 : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2 = 1 := by
      have h0set : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
      rw [h0set, Finset.sum_singleton, ← layerA_zero, ha1]; norm_num
    have hS0 : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), evenTermSlack T (zCoeff f T) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      have hc : T.card = 0 := (Finset.mem_powersetCard.mp hT).2
      simp [evenTermSlack, hc]
    have hS2' : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), evenTermSlack T (zCoeff f T) =
        (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) + layerA f 2 := by
      unfold layerA; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro T hT
      have hc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
      simp [evenTermSlack, hc]; ring
    have hS4' : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), evenTermSlack T (zCoeff f T) =
        (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) - layerA f 4 := by
      unfold layerA; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro T hT
      have hc : T.card = 4 := (Finset.mem_powersetCard.mp hT).2
      simp [evenTermSlack, hc]; ring
    linarith
  -- Construct the 2-dim normal subspace `L = {∅, l₁, l₂, l₃}` where `l₃ = symmDiff l₁ l₂`.
  let l₃ : Finset (Fin 14) := symmDiff l₁ l₂
  let s₃ : ℤ := s₁ * s₂
  have hs₃ : s₃ = 1 ∨ s₃ = -1 := by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp [s₃]
  have hl₃_ne : l₃ ≠ ∅ := by
    intro h; apply hl₁₂
    have : symmDiff l₁ l₂ = ⊥ := h
    exact symmDiff_eq_bot.mp this
  have hl₁₃ : l₁ ≠ l₃ := by
    intro h; apply hl₂_ne
    have hsd : symmDiff l₁ l₃ = l₂ := by simp [l₃, symmDiff_symmDiff_cancel_left]
    rw [← h, symmDiff_self] at hsd
    exact hsd.symm
  have hl₂₃ : l₂ ≠ l₃ := by
    intro h; apply hl₁_ne
    have hsd : symmDiff l₃ l₂ = l₁ := by simp [l₃, symmDiff_symmDiff_cancel_right]
    rw [← h, symmDiff_self] at hsd
    exact hsd.symm
  have haff3 : ∀ x : Fin 14 → Bool, evenPartInt f x ≠ 0 → walshSign l₃ x = s₃ := by
    intro x hx
    obtain ⟨h1x, h2x⟩ := haff x hx
    rw [← walshSign_mul, h1x, h2x]
  let L : Finset (Finset (Fin 14)) := {∅, l₁, l₂, l₃}
  have hL_card : L.card = 4 := by
    have h1' : (∅ : Finset (Fin 14)) ∉ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))) := by
      simp [hl₁_ne.symm, hl₂_ne.symm, hl₃_ne.symm]
    have h2' : l₁ ∉ ({l₂, l₃} : Finset (Finset (Fin 14))) := by simp [hl₁₂, hl₁₃]
    rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2', Finset.card_pair hl₂₃]
  have hcoset_step : ∀ (T : Finset (Fin 14)), T ∈ evenSubsetsLe4 → zCoeff f T ≠ 0 →
      (symmDiff T l₁ ∈ evenSubsetsLe4 ∧ zCoeff f (symmDiff T l₁) = s₁ * zCoeff f T) ∧
      (symmDiff T l₂ ∈ evenSubsetsLe4 ∧ zCoeff f (symmDiff T l₂) = s₂ * zCoeff f T) ∧
      (symmDiff T l₃ ∈ evenSubsetsLe4 ∧ zCoeff f (symmDiff T l₃) = s₃ * zCoeff f T) := by
    intro T hT hzT
    exact ⟨even_coset_rigidity f hdeg hs₁ (fun x hx => (haff x hx).1) T hT hzT,
      even_coset_rigidity f hdeg hs₂ (fun x hx => (haff x hx).2) T hT hzT,
      even_coset_rigidity f hdeg hs₃ haff3 T hT hzT⟩
  -- Apply coset rigidity at `T = ∅` (`zCoeff f ∅ = 1`).
  have hEmpty_mem : (∅ : Finset (Fin 14)) ∈ evenSubsetsLe4 := by simp [evenSubsetsLe4, subsetsLe5]
  have hz_empty : zCoeff f ∅ = 1 := by rw [← layerA_zero]; exact ha1
  obtain ⟨⟨hl₁_mem, hz_l₁⟩, ⟨hl₂_mem, hz_l₂⟩, ⟨hl₃_mem, hz_l₃⟩⟩ :=
    hcoset_step ∅ hEmpty_mem (by omega)
  simp only [empty_symmDiff, hz_empty, mul_one] at hl₁_mem hz_l₁ hl₂_mem hz_l₂ hl₃_mem hz_l₃
  have hL_sub : L ⊆ evenSubsetsLe4 := by
    intro T hT; simp only [L, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> assumption
  have hwt_mem : ∀ {T : Finset (Fin 14)}, T ∈ evenSubsetsLe4 → T ≠ ∅ → T.card = 2 ∨ T.card = 4 := by
    intro T hT hne
    have hle : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    have hev : Even T.card := (Finset.mem_filter.mp hT).2
    have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨m, hm⟩ := hev
    omega
  -- Every nonzero `T ∈ evenSubsetsLe4` has `|zCoeff f T| = 1` (else its 4-coset contributes `≥ 8 > 4` slack!).
  have habs_one : ∀ T ∈ evenSubsetsLe4, zCoeff f T ≠ 0 → zCoeff f T = 1 ∨ zCoeff f T = -1 := by
    intro T hT hzT
    by_contra hbig
    have habs2 : zCoeff f T ≤ -2 ∨ 2 ≤ zCoeff f T := by omega
    have hTneL : T ∉ L := by
      intro hTL
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hTL
      rcases hTL with rfl | rfl | rfl | rfl
      · omega
      · rw [hz_l₁] at hbig; exact hbig hs₁
      · rw [hz_l₂] at hbig; exact hbig hs₂
      · rw [hz_l₃] at hbig; exact hbig hs₃
    obtain ⟨⟨h1m, hz1⟩, ⟨h2m, hz2⟩, ⟨h3m, hz3⟩⟩ := hcoset_step T hT hzT
    let C : Finset (Finset (Fin 14)) := {T, symmDiff T l₁, symmDiff T l₂, symmDiff T l₃}
    have hC_sub : C ⊆ evenSubsetsLe4 := by
      intro S hS; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> assumption
    have hC_card : C.card = 4 := by
      have d01 : T ≠ symmDiff T l₁ := fun h => hl₁_ne (by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff T) h.symm)
      have d02 : T ≠ symmDiff T l₂ := fun h => hl₂_ne (by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff T) h.symm)
      have d03 : T ≠ symmDiff T l₃ := fun h => hl₃_ne (by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff T) h.symm)
      have d12 : symmDiff T l₁ ≠ symmDiff T l₂ := fun h => hl₁₂ (by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff T) h)
      have d13 : symmDiff T l₁ ≠ symmDiff T l₃ := fun h => hl₁₃ (by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff T) h)
      have d23 : symmDiff T l₂ ≠ symmDiff T l₃ := fun h => hl₂₃ (by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff T) h)
      rw [Finset.card_insert_of_notMem (by simp [d01, d02, d03]),
        Finset.card_insert_of_notMem (by simp [d12, d13]), Finset.card_pair d23]
    have hC_ge2 : ∀ S ∈ C, 2 ≤ evenTermSlack S (zCoeff f S) := by
      intro S hS
      have hSne : S ≠ ∅ := by
        intro hemp; subst hemp; apply hTneL
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with h | h | h | h
        · simp [L, h]
        · have : T = l₁ := symmDiff_eq_bot.mp h.symm; simp [L, this]
        · have : T = l₂ := symmDiff_eq_bot.mp h.symm; simp [L, this]
        · have : T = l₃ := symmDiff_eq_bot.mp h.symm; simp [L, this]
      have hSwt := hwt_mem (hC_sub hS) hSne
      have hSz : zCoeff f S ≤ -2 ∨ 2 ≤ zCoeff f S := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl
        · exact habs2
        · rw [hz1]; rcases hs₁ with rfl | rfl <;> omega
        · rw [hz2]; rcases hs₂ with rfl | rfl <;> omega
        · rw [hz3]; rcases hs₃ with h | h <;> rw [h] at * <;> omega
      exact evenTermSlack_ge_two_of_abs_ge_two hSwt hSz
    have h8 : 8 ≤ ∑ S ∈ C, evenTermSlack S (zCoeff f S) := by
      calc (8 : ℤ) = ∑ _S ∈ C, (2 : ℤ) := by rw [Finset.sum_const, hC_card]; norm_num
        _ ≤ ∑ S ∈ C, evenTermSlack S (zCoeff f S) := Finset.sum_le_sum hC_ge2
    have hle4 : ∑ S ∈ C, evenTermSlack S (zCoeff f S) ≤ 4 := by
      rw [← hReven_eq4]
      exact Finset.sum_le_sum_of_subset_of_nonneg hC_sub (fun T _ _ => evenTermSlack_nonneg T _)
    omega
  -- Define `suppEven := {T ∈ evenSubsetsLe4 | zCoeff f T ≠ 0}`; its cardinality is `24`, and `suppEven \ L` has card `20`!
  let suppEven : Finset (Finset (Fin 14)) := evenSubsetsLe4.filter (fun T => zCoeff f T ≠ 0)
  have hsupp_card : suppEven.card = 24 := by
    have hsum1 : ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 = (suppEven.card : ℤ) := by
      unfold suppEven; rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro T hT
      by_cases hz : zCoeff f T = 0
      · simp [hz]
      · simp [hz]
        rcases habs_one T hT hz with h | h <;> rw [h] <;> norm_num
    omega
  have hL_sub_supp : L ⊆ suppEven := by
    intro T hT
    refine Finset.mem_filter.mpr ⟨hL_sub hT, ?_⟩
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · omega
    · rw [hz_l₁]; rcases hs₁ with rfl | rfl <;> omega
    · rw [hz_l₂]; rcases hs₂ with rfl | rfl <;> omega
    · rw [hz_l₃]; rcases hs₃ with h | h <;> rw [h] at * <;> omega
  -- Helper: coset action `T ↦ {T, T Δ l₁, T Δ l₂, T Δ l₃}` preserves `suppEven \ L`.
  -- Now split cleanly into **Case I (`s₁ = 1 ∧ s₂ = 1`, i.e., `0 ∈ H`)** vs **Case II (`0 ∉ H`)**!
  by_cases h0inH : s₁ = 1 ∧ s₂ = 1
  · -- ==================== CASE I: `0 ∈ H` (`s₁ = s₂ = s₃ = 1`) ====================
    obtain ⟨rfl, rfl⟩ := h0inH
    have hs3_1 : s₃ = 1 := by simp [s₃]
    -- Every `l ∈ L` has `zCoeff f l = 1`.
    -- `evenPartInt f 0 = 0` (`f 0 = false, f 1 = true`) gives `∑_{T ∈ suppEven} zCoeff f T = 0`,
    -- so `negSupp = {T ∈ suppEven | zCoeff f T = -1}` has cardinality `12`!
    have hsum_zero : ∑ T ∈ suppEven, zCoeff f T = 0 := by
      have hf1 := forced_antipode_deg5_dim14_proof f hdeg h0 h1
      have hE0 : evenPartInt f (fun _ => false) = 0 := by
        unfold evenPartInt hInt; simp [h0, hf1, boolToInt]
      have heval := evenPartInt_eq_sum f hdeg (fun _ => false)
      simp only [walshSign_zero, mul_one] at heval
      rw [hE0] at heval
      have hfilt : ∑ T ∈ evenSubsetsLe4, zCoeff f T = ∑ T ∈ suppEven, zCoeff f T := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro T hT hnot; simp only [Finset.mem_filter, not_and, not_not] at hnot
        exact hnot hT
      linarith
    let negSupp : Finset (Finset (Fin 14)) := suppEven.filter (fun T => zCoeff f T = -1)
    have hneg_card : negSupp.card = 12 := by
      have hsplit : ∑ T ∈ suppEven, zCoeff f T = (suppEven.card : ℤ) - 2 * (negSupp.card : ℤ) := by
        have h2neg : 2 * (negSupp.card : ℤ) = ∑ T ∈ suppEven, if zCoeff f T = -1 then (2 : ℤ) else 0 := by
          unfold negSupp; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro T _; by_cases h : zCoeff f T = -1 <;> simp [h]
        have h1' : (suppEven.card : ℤ) = ∑ _T ∈ suppEven, (1 : ℤ) := by simp
        rw [h2neg, h1', ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro T hT
        obtain ⟨hTm, hzT⟩ := Finset.mem_filter.mp hT
        rcases habs_one T hTm hzT with h | h <;> simp [h]
      omega
    -- Notice `negSupp` is closed under `symmDiff · l₁`, `symmDiff · l₂`, `symmDiff · l₃`!
    have hneg_closed : ∀ T ∈ negSupp,
        symmDiff T l₁ ∈ negSupp ∧ symmDiff T l₂ ∈ negSupp ∧ symmDiff T l₃ ∈ negSupp := by
      intro T hT
      obtain ⟨hTs, hzm1⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTm, _⟩ := Finset.mem_filter.mp hTs
      obtain ⟨⟨h1m, hz1⟩, ⟨h2m, hz2⟩, ⟨h3m, hz3⟩⟩ := hcoset_step T hTm (by omega)
      rw [hzm1, one_mul] at hz1 hz2
      rw [hs3_1, hzm1, one_mul] at hz3
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1m, by omega⟩, hz1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2m, by omega⟩, hz2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h3m, by omega⟩, hz3⟩⟩
    -- Notice `L` is disjoint from `negSupp` (every `T ∈ L` has `z = +1`)!
    have hL_disj_neg : Disjoint L negSupp := by
      rw [Finset.disjoint_left]; intro T hTL hTn
      have hzm1 : zCoeff f T = -1 := (Finset.mem_filter.mp hTn).2
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hTL
      rcases hTL with rfl | rfl | rfl | rfl <;> omega
    -- Compute slack on `L` (`2 * k` where `k = #{l ∈ {l₁, l₂, l₃} : l.card = 2}`) and slack on `negSupp` (`2 * #{T ∈ negSupp : T.card = 4}`)!
    let kL : ℕ := (({l₁, l₂, l₃} : Finset (Finset (Fin 14))).filter (fun l => l.card = 2)).card
    have hslack_L : ∑ T ∈ L, evenTermSlack T (zCoeff f T) = 2 * (kL : ℤ) := by
      have hL_eq : L = insert ∅ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))) := rfl
      have h0not : (∅ : Finset (Fin 14)) ∉ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))) := by
        simp [hl₁_ne.symm, hl₂_ne.symm, hl₃_ne.symm]
      rw [hL_eq, Finset.sum_insert h0not]
      have h0sl : evenTermSlack (∅ : Finset (Fin 14)) (zCoeff f ∅) = 0 := by simp [evenTermSlack]
      rw [h0sl, zero_add]
      unfold kL; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      have hl_mem : l ∈ evenSubsetsLe4 := hL_sub (Finset.mem_insert_of_mem hl)
      have hl_ne : l ≠ ∅ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      have hzl : zCoeff f l = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> [exact hz_l₁; exact hz_l₂; exact hz_l₃.trans hs3_1]
      rcases hwt_mem hl_mem hl_ne with h2 | h4
      · simp [evenTermSlack, h2, hzl]
      · simp [evenTermSlack, h4, hzl]
    let neg4 : Finset (Finset (Fin 14)) := negSupp.filter (fun T => T.card = 4)
    let neg2 : Finset (Finset (Fin 14)) := negSupp.filter (fun T => T.card = 2)
    have hslack_neg : ∑ T ∈ negSupp, evenTermSlack T (zCoeff f T) = 2 * (neg4.card : ℤ) := by
      unfold neg4; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T hT
      obtain ⟨hTs, hzm1⟩ := Finset.mem_filter.mp hT
      have hTne : T ≠ ∅ := by intro h; subst h; omega
      rcases hwt_mem (Finset.mem_filter.mp hTs).1 hTne with h2 | h4
      · simp [evenTermSlack, h2, hzm1]
      · simp [evenTermSlack, h4, hzm1]
    have hneg24_sum : neg2.card + neg4.card = 12 := by
      have hdisj : Disjoint neg2 neg4 := by
        rw [Finset.disjoint_left]; intro T h2 h4
        have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
      have hunion : neg2 ∪ neg4 = negSupp := by
        ext T; simp only [neg2, neg4, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hTne : T ≠ ∅ := by intro he; subst he; have := (Finset.mem_filter.mp h).2; omega
          rcases hwt_mem (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1 hTne with h2 | h4
          · exact Or.inl ⟨h, h2⟩
          · exact Or.inr ⟨h, h4⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hneg_card]
    have hbudget : kL + neg4.card ≤ 2 := by
      have hsub : L ∪ negSupp ⊆ evenSubsetsLe4 :=
        Finset.union_subset hL_sub (fun T hT => (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => evenTermSlack_nonneg T (zCoeff f T))
      rw [Finset.sum_union hL_disj_neg, hslack_L, hslack_neg, hReven_eq4] at hle
      omega
    -- Double-count wt-2 elements in `negSupp` using the coset translations `l₁, l₂, l₃`!
    -- Wait: EVEN SIMPLER! Since `neg2.card = 12 - neg4.card ≥ 10 + kL`:
    --   - `kL = 0`: `neg2.card ≥ 10`, so by pigeonhole on 4-element `L`-cosets (or just count pairs `(T, l)` where `T ∈ neg2` and `T Δ l ∈ neg2`!):
    --     Specifically, for every `T ∈ neg2`:
    --     `∑_{l ∈ {∅, l₁, l₂, l₃}} 1[T Δ l ∈ neg2] = 1 + ∑_{l ∈ {l₁, l₂, l₃}} 1[|T Δ l| = 2]`!
    --     AND sum over all `T ∈ negSupp`:
    --     `4 * neg2.card = ∑_{T ∈ negSupp} (card of wt-2 elements in T Δ L)`!!
    --     Wait: even simpler — sum `1[T ∈ neg2]` over `T ∈ negSupp` equals `neg2.card`,
    --     and for EVERY `T ∈ negSupp`, `T Δ L` has at most `M(kL)` elements of weight 2 (`M(0)=2, M(1)=3`)!
    --     Then `4 * neg2.card = ∑_{T ∈ negSupp} |{l ∈ L : (T Δ l).card = 2}| ≤ 12 * M(kL)`!!
    --     CHECK THAT!!
    --     - `kL = 0`: `M(0) = 2 ⇒ 4 * neg2.card ≤ 24 ⇒ neg2.card ≤ 6`, contradicting `neg2.card ≥ 10`!!
    --     - `kL = 1`: `M(1) = 3 ⇒ 4 * neg2.card ≤ 36 ⇒ neg2.card ≤ 9`, contradicting `neg2.card ≥ 11`!!
    --     - `kL = 2`: `neg4.card = 0`, so ALL 12 elements of `negSupp` have weight 2 (`neg2.card = 12`),
    --       while every `T ∈ neg2` must intersect BOTH disjoint wt-2 generators in 1 element, giving `neg2.card ≤ 4`!!
    -- OMG!! THAT DOUBLE-COUNTING PROOF AVOIDS QUOTIENTING BY COSETS COMPLETELY!!
    have h4neg2 :
        4 * neg2.card = ∑ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card := by
      calc 4 * neg2.card
          = ∑ _l ∈ L, neg2.card := by rw [Finset.sum_const, smul_eq_mul, hL_card]
        _ = ∑ l ∈ L, (negSupp.filter (fun T => (symmDiff T l).card = 2)).card := by
            apply Finset.sum_congr rfl; intro l hl
            apply Finset.card_bij (fun T _ => symmDiff T l)
            · intro T hT
              obtain ⟨hTn, hT2⟩ := Finset.mem_filter.mp hT
              have hcl : symmDiff T l ∈ negSupp := by
                simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
                rcases hl with rfl | rfl | rfl | rfl
                · simpa [symmDiff_empty]
                · exact (hneg_closed T hTn).1
                · exact (hneg_closed T hTn).2.1
                · exact (hneg_closed T hTn).2.2
              exact Finset.mem_filter.mpr ⟨hcl, by simpa [symmDiff_symmDiff_cancel_right] using hT2⟩
            · intro T₁ _ T₂ _ hEq
              simpa [symmDiff_symmDiff_cancel_right] using congrArg (fun S => symmDiff S l) hEq
            · intro T hT
              obtain ⟨hTn, hTl2⟩ := Finset.mem_filter.mp hT
              have hcl : symmDiff T l ∈ negSupp := by
                simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
                rcases hl with rfl | rfl | rfl | rfl
                · simpa [symmDiff_empty]
                · exact (hneg_closed T hTn).1
                · exact (hneg_closed T hTn).2.1
                · exact (hneg_closed T hTn).2.2
              exact ⟨symmDiff T l, Finset.mem_filter.mpr ⟨hcl, hTl2⟩,
                by simp [symmDiff_symmDiff_cancel_right]⟩
        _ = ∑ l ∈ L, ∑ T ∈ negSupp, if (symmDiff T l).card = 2 then 1 else 0 := by
            apply Finset.sum_congr rfl; intro l _; rw [Finset.card_filter]
        _ = ∑ T ∈ negSupp, ∑ l ∈ L, if (symmDiff T l).card = 2 then 1 else 0 := Finset.sum_comm
        _ = ∑ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card := by
            apply Finset.sum_congr rfl; intro T _; rw [← Finset.card_filter]
    -- Helper: two wt-2 sets `A, B` with `(A Δ B).card = 4` are disjoint.
    have hdisj_of_wt4 : ∀ A B : Finset (Fin 14), A.card = 2 → B.card = 2 →
        (symmDiff A B).card = 4 → Disjoint A B := by
      intro A B hA hB hAB
      have := card_symmDiff_eq_sub A B
      have h0' : (A ∩ B).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0')
    have hL_wts : (l₁.card = 2 ∨ l₁.card = 4) ∧ (l₂.card = 2 ∨ l₂.card = 4) ∧ (l₃.card = 2 ∨ l₃.card = 4) :=
      ⟨hwt_mem hl₁_mem hl₁_ne, hwt_mem hl₂_mem hl₂_ne, hwt_mem hl₃_mem hl₃_ne⟩
    -- Check the 3 values of `kL ∈ {0, 1, 2}`:
    have hkL_le2 : kL ≤ 2 := by omega
    rcases (by omega : kL = 0 ∨ kL = 1 ∨ kL = 2) with hk0 | hk1 | hk2
    · -- `kL = 0`: `l₁, l₂, l₃` all have card 4; every coset has ≤ 2 elements of card 2!
      have hall4 : l₁.card = 4 ∧ l₂.card = 4 ∧ l₃.card = 4 := by
        have hnot2 : ∀ l ∈ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))), l.card ≠ 2 := by
          intro l hl h2
          have hpos : 0 < kL := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, h2⟩⟩
          omega
        refine ⟨?_, ?_, ?_⟩
        · rcases hL_wts.1 with h | h; exact absurd h (hnot2 l₁ (by simp)); exact h
        · rcases hL_wts.2.1 with h | h; exact absurd h (hnot2 l₂ (by simp)); exact h
        · rcases hL_wts.2.2 with h | h; exact absurd h (hnot2 l₃ (by simp)); exact h
      have hcoset_le2 : ∀ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card ≤ 2 := by
        intro T hT
        by_contra hgt
        -- At least 3 elements of `L` give wt-2 translates `A, B, C` of `T`, pairwise disjoint, so the 4th has wt 6!
        have h3 : 3 ≤ (L.filter (fun l => (symmDiff T l).card = 2)).card := by omega
        -- At least one pair among `{l₁, l₂, l₃}` plus a 3rd element in `L` gives 3 distinct `a, b, c ∈ L` with `|T Δ a| = |T Δ b| = |T Δ c| = 2`.
        -- Better: pick the unique `d ∈ L` NOT in a 3-subset, or pick 3 distinct `a, b, c ∈ L.filter ...`:
        have hex3 : ∃ a b c : Finset (Fin 14), a ∈ L ∧ b ∈ L ∧ c ∈ L ∧
            a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            (symmDiff T a).card = 2 ∧ (symmDiff T b).card = 2 ∧ (symmDiff T c).card = 2 := by
          let F := L.filter (fun l => (symmDiff T l).card = 2)
          have hF3 : 3 ≤ F.card := h3
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (F.erase a).card)
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega : 0 < ((F.erase a).erase b).card)
          have hba := Finset.mem_erase.mp hb
          have hcb := Finset.mem_erase.mp hc
          have hca := Finset.mem_erase.mp hcb.2
          exact ⟨a, b, c, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hba.2).1,
            (Finset.mem_filter.mp hca.2).1, Ne.symm hba.1, Ne.symm hca.1, Ne.symm hcb.1,
            (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hba.2).2, (Finset.mem_filter.mp hca.2).2⟩
        obtain ⟨a, b, c, haL, hbL, hcL, hab, hac, hbc, ha2, hb2, hc2⟩ := hex3
        -- For any two distinct `x, y ∈ L`, `symmDiff x y ∈ {l₁, l₂, l₃}` so `(symmDiff x y).card = 4`!
        have hdiff4 : ∀ x y : Finset (Fin 14), x ∈ L → y ∈ L → x ≠ y → (symmDiff x y).card = 4 := by
          intro x y hx hy hxy
          have h1' : symmDiff l₁ l₂ = l₃ := rfl
          have h2' : symmDiff l₂ l₁ = l₃ := symmDiff_comm l₂ l₁
          have h3' : symmDiff l₁ l₃ = l₂ := by simp [l₃, symmDiff_symmDiff_cancel_left]
          have h4' : symmDiff l₃ l₁ = l₂ := by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_left]
          have h5' : symmDiff l₂ l₃ = l₁ := by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_right]
          have h6' : symmDiff l₃ l₂ = l₁ := by simp [l₃, symmDiff_symmDiff_cancel_right]
          simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
            (rw [hx, hy] at hxy ⊢;
             first
              | exact absurd rfl hxy
              | (rw [empty_symmDiff]; exact hall4.1)
              | (rw [empty_symmDiff]; exact hall4.2.1)
              | (rw [empty_symmDiff]; exact hall4.2.2)
              | (rw [symmDiff_empty]; exact hall4.1)
              | (rw [symmDiff_empty]; exact hall4.2.1)
              | (rw [symmDiff_empty]; exact hall4.2.2)
              | (rw [h1']; exact hall4.2.2)
              | (rw [h2']; exact hall4.2.2)
              | (rw [h3']; exact hall4.2.1)
              | (rw [h4']; exact hall4.2.1)
              | (rw [h5']; exact hall4.1)
              | (rw [h6']; exact hall4.1))
        let A := symmDiff T a; let B := symmDiff T b; let C := symmDiff T c
        have hAB4 : (symmDiff A B).card = 4 := by
          have : symmDiff A B = symmDiff a b := by
            simp only [A, B]; rw [symmDiff_comm T a, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
          rw [this]; exact hdiff4 a b haL hbL hab
        have hAC4 : (symmDiff A C).card = 4 := by
          have : symmDiff A C = symmDiff a c := by
            simp only [A, C]; rw [symmDiff_comm T a, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
          rw [this]; exact hdiff4 a c haL hcL hac
        have hBC4 : (symmDiff B C).card = 4 := by
          have : symmDiff B C = symmDiff b c := by
            simp only [B, C]; rw [symmDiff_comm T b, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
          rw [this]; exact hdiff4 b c hbL hcL hbc
        have hdAB := hdisj_of_wt4 A B ha2 hb2 hAB4
        have hdAC := hdisj_of_wt4 A C ha2 hc2 hAC4
        have hdBC := hdisj_of_wt4 B C hb2 hc2 hBC4
        -- Now `D := symmDiff A (symmDiff B C) = symmDiff T (symmDiff a (symmDiff b c))` has card `6`!
        let d := symmDiff a (symmDiff b c)
        have hdL : d ∈ L := by
          have hL_closed : ∀ x y : Finset (Fin 14), x ∈ L → y ∈ L → symmDiff x y ∈ L := by
            intro x y hx hy
            have h1' : symmDiff l₁ l₂ = l₃ := rfl
            have h2' : symmDiff l₂ l₁ = l₃ := symmDiff_comm l₂ l₁
            have h3' : symmDiff l₁ l₃ = l₂ := by simp [l₃, symmDiff_symmDiff_cancel_left]
            have h4' : symmDiff l₃ l₁ = l₂ := by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_left]
            have h5' : symmDiff l₂ l₃ = l₁ := by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_right]
            have h6' : symmDiff l₃ l₂ = l₁ := by simp [l₃, symmDiff_symmDiff_cancel_right]
            simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
            rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
              (rw [hx, hy]; simp [empty_symmDiff, symmDiff_empty, h1', h2', h3', h4', h5', h6', symmDiff_self])
          exact hL_closed a (symmDiff b c) haL (hL_closed b c hbL hcL)
        have hTd_eq : symmDiff T d = A ∪ (B ∪ C) := by
          have h1' : symmDiff T d = symmDiff A (symmDiff B C) := by
            simp only [A, B, C, d]
            -- Both sides equal `T Δ a Δ b Δ c` (since `T Δ T = ∅`)!
            have hT2 : symmDiff (symmDiff T b) (symmDiff T c) = symmDiff b c := by
              rw [symmDiff_comm T b, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
            rw [hT2, symmDiff_assoc]
          rw [h1', symmDiff_eq_union_of_disjoint hdBC,
            symmDiff_eq_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdAB, hdAC⟩)]
        have hcard6 : (symmDiff T d).card = 6 := by
          rw [hTd_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdAB, hdAC⟩),
            Finset.card_union_of_disjoint hdBC, ha2, hb2, hc2]
        -- Yet `symmDiff T d ∈ negSupp ⊆ evenSubsetsLe4`, so `(symmDiff T d).card ≤ 5`!
        have hmem_neg : symmDiff T d ∈ negSupp := by
          simp only [L, Finset.mem_insert, Finset.mem_singleton] at hdL
          rcases hdL with h | h | h | h
          · rw [h, symmDiff_empty]; exact hT
          · rw [h]; exact (hneg_closed T hT).1
          · rw [h]; exact (hneg_closed T hT).2.1
          · rw [h]; exact (hneg_closed T hT).2.2
        have hle5 : (symmDiff T d).card ≤ 5 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem_neg).1).1).1).2
        omega
      have hbound : ∑ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card ≤ 24 := by
        calc ∑ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card
            ≤ ∑ _T ∈ negSupp, 2 := Finset.sum_le_sum hcoset_le2
          _ = 24 := by rw [Finset.sum_const, smul_eq_mul, hneg_card]
      omega
    · -- `kL = 1`: 1 wt-2 element `w2` and 2 wt-4 elements `w4a, w4b`; NO coset has all 4 elements of card 2!
      have hex1 : ∃ w2 w4a w4b : Finset (Fin 14),
          w2 ∈ L ∧ w4a ∈ L ∧ w4b ∈ L ∧
          w2.card = 2 ∧ w4a.card = 4 ∧ w4b.card = 4 ∧ symmDiff w2 w4a = w4b := by
        -- Exactly one of `l₁, l₂, l₃` has card 2, and the other two have card 4.
        rcases hL_wts with ⟨h1w, h2w, h3w⟩
        have hnot_all4 : ¬ (l₁.card = 4 ∧ l₂.card = 4 ∧ l₃.card = 4) := by
          rintro ⟨h1', h2', h3'⟩
          have : kL = 0 := by
            unfold kL; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> omega
          omega
        have hnot_two2 : ∀ x y : Finset (Fin 14), x ∈ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))) →
            y ∈ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))) → x ≠ y → x.card = 2 → y.card ≠ 2 := by
          intro x y hx hy hxy hx2 hy2
          have hsub : ({x, y} : Finset (Finset (Fin 14))) ⊆
              ({l₁, l₂, l₃} : Finset (Finset (Fin 14))).filter (fun l => l.card = 2) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hx, hx2⟩
            · exact Finset.mem_filter.mpr ⟨hy, hy2⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hxy] at this; omega
        rcases h1w with h1_2 | h1_4
        · have h2_4 : l₂.card = 4 := h2w.resolve_left (hnot_two2 l₁ l₂ (by simp) (by simp) hl₁₂ h1_2)
          have h3_4 : l₃.card = 4 := h3w.resolve_left (hnot_two2 l₁ l₃ (by simp) (by simp) hl₁₃ h1_2)
          exact ⟨l₁, l₂, l₃, by simp [L], by simp [L], by simp [L], h1_2, h2_4, h3_4, rfl⟩
        · rcases h2w with h2_2 | h2_4
          · have h3_4 : l₃.card = 4 := h3w.resolve_left (hnot_two2 l₂ l₃ (by simp) (by simp) hl₂₃ h2_2)
            exact ⟨l₂, l₁, l₃, by simp [L], by simp [L], by simp [L], h2_2, h1_4, h3_4, symmDiff_comm l₂ l₁⟩
          · rcases h3w with h3_2 | h3_4
            · exact ⟨l₃, l₁, l₂, by simp [L], by simp [L], by simp [L], h3_2, h1_4, h2_4,
                by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_left]⟩
            · exact absurd ⟨h1_4, h2_4, h3_4⟩ hnot_all4
      obtain ⟨w2, w4a, w4b, hw2L, hw4aL, hw4bL, hw2c, hw4ac, hw4bc, hsym⟩ := hex1
      have hcoset_le3 : ∀ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card ≤ 3 := by
        intro T _
        by_contra hgt
        have hall2 : ∀ l ∈ L, (symmDiff T l).card = 2 := by
          have hcard4 : (L.filter (fun l => (symmDiff T l).card = 2)).card = 4 := by
            have := Finset.card_le_card (Finset.filter_subset (fun l => (symmDiff T l).card = 2) L)
            omega
          have heq : L.filter (fun l => (symmDiff T l).card = 2) = L :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard4, hL_card])
          intro l hl
          have hl' : l ∈ L.filter (fun l => (symmDiff T l).card = 2) := by rw [heq]; exact hl
          exact (Finset.mem_filter.mp hl').2
        have hT2 : T.card = 2 := by simpa [symmDiff_empty] using hall2 ∅ (by simp [L])
        let A := symmDiff T w2
        let B := symmDiff T w4a
        let C := symmDiff T w4b
        have hA2 : A.card = 2 := hall2 w2 hw2L
        have hB2 : B.card = 2 := hall2 w4a hw4aL
        have hC2 : C.card = 2 := hall2 w4b hw4bL
        have hdTB : Disjoint T B := by
          apply hdisj_of_wt4 T B hT2 hB2
          simpa [B, symmDiff_symmDiff_cancel_left] using hw4ac
        have hdAB : Disjoint A B := by
          apply hdisj_of_wt4 A B hA2 hB2
          have : symmDiff A B = w4b := by
            simp only [A, B]; rw [symmDiff_comm T w2, symmDiff_assoc, symmDiff_symmDiff_cancel_left, hsym]
          rw [this]; exact hw4bc
        -- `w2 = symmDiff T A ⊆ T ∪ A`, which is disjoint from `B`, so `C = symmDiff B w2 = B ∪ w2` has card `4 ≠ 2`!
        have hw2_sub : w2 ⊆ T ∪ A := by
          have : w2 = symmDiff T A := by simp [A, symmDiff_symmDiff_cancel_left]
          rw [this]; exact Finset.symmDiff_subset_union
        have hdBw2 : Disjoint B w2 :=
          Finset.disjoint_of_subset_right hw2_sub (Finset.disjoint_union_right.mpr ⟨hdTB.symm, hdAB.symm⟩)
        have hCeq : C = B ∪ w2 := by
          have h1' : C = symmDiff B w2 := by
            simp only [B, C, ← hsym]; rw [symmDiff_comm w2 w4a, ← symmDiff_assoc]
          rw [h1', symmDiff_eq_union_of_disjoint hdBw2]
        have hC4 : C.card = 4 := by rw [hCeq, Finset.card_union_of_disjoint hdBw2, hB2, hw2c]
        omega
      have hbound : ∑ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card ≤ 36 := by
        calc ∑ T ∈ negSupp, (L.filter (fun l => (symmDiff T l).card = 2)).card
            ≤ ∑ _T ∈ negSupp, 3 := Finset.sum_le_sum hcoset_le3
          _ = 36 := by rw [Finset.sum_const, smul_eq_mul, hneg_card]
      omega
    · -- `kL = 2`: `neg4.card = 0` (`neg2.card = 12`), and two wt-2 generators `la, lb` are disjoint (`|la Δ lb| = 4`).
      -- Every `T ∈ neg2` has `|T Δ la| = 2` and `|T Δ lb| = 2`, hence `|T ∩ la| = 1` and `|T ∩ lb| = 1`,
      -- forcing `T ⊆ la ∪ lb`, so `neg2.card ≤ (la ×ˢ lb).card = 4 < 12`!
      have hex2 : ∃ la lb : Finset (Fin 14),
          la ∈ L ∧ lb ∈ L ∧ la.card = 2 ∧ lb.card = 2 ∧ Disjoint la lb := by
        have hF_card : (({l₁, l₂, l₃} : Finset (Finset (Fin 14))).filter (fun l => l.card = 2)).card = 2 := hk2
        obtain ⟨la, lb, hne, hFeq⟩ := Finset.card_eq_two.mp hF_card
        have hla : la ∈ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))).filter (fun l => l.card = 2) :=
          hFeq.symm ▸ Finset.mem_insert_self la {lb}
        have hlb : lb ∈ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))).filter (fun l => l.card = 2) :=
          hFeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self lb)
        have hlaL : la ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mp hla).1
        have hlbL : lb ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mp hlb).1
        have hlac : la.card = 2 := (Finset.mem_filter.mp hla).2
        have hlbc : lb.card = 2 := (Finset.mem_filter.mp hlb).2
        -- `symmDiff la lb` is the 3rd element of `{l₁, l₂, l₃}`, which is NOT in the filter, hence has card 4!
        have h3mem : symmDiff la lb ∈ ({l₁, l₂, l₃} : Finset (Finset (Fin 14))) := by
          have ha3 := (Finset.mem_filter.mp hla).1
          have hb3 := (Finset.mem_filter.mp hlb).1
          have h1' : symmDiff l₁ l₂ = l₃ := rfl
          have h2' : symmDiff l₂ l₁ = l₃ := symmDiff_comm l₂ l₁
          have h3' : symmDiff l₁ l₃ = l₂ := by simp [l₃, symmDiff_symmDiff_cancel_left]
          have h4' : symmDiff l₃ l₁ = l₂ := by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_left]
          have h5' : symmDiff l₂ l₃ = l₁ := by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_right]
          have h6' : symmDiff l₃ l₂ = l₁ := by simp [l₃, symmDiff_symmDiff_cancel_right]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha3 hb3 ⊢
          rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;>
            first | exact absurd rfl hne | simp [h1', h2', h3', h4', h5', h6']
        have h3ne_la : symmDiff la lb ≠ la := by
          intro h; have hlb0 : lb = ∅ := by simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff la) h
          rw [hlb0] at hlbc; simp at hlbc
        have h3ne_lb : symmDiff la lb ≠ lb := by
          intro h; have hla0 : la = ∅ := by simpa [symmDiff_symmDiff_cancel_right] using congrArg (fun S => symmDiff S lb) h
          rw [hla0] at hlac; simp at hlac
        have h3not2 : (symmDiff la lb).card ≠ 2 := by
          intro h2
          have : symmDiff la lb ∈ ({la, lb} : Finset (Finset (Fin 14))) :=
            hFeq ▸ Finset.mem_filter.mpr ⟨h3mem, h2⟩
          simp [h3ne_la, h3ne_lb] at this
        have h3ne0 : symmDiff la lb ≠ ∅ := fun h => hne (symmDiff_eq_bot.mp h)
        have h3_4 : (symmDiff la lb).card = 4 :=
          (hwt_mem (hL_sub (Finset.mem_insert_of_mem h3mem)) h3ne0).resolve_left h3not2
        exact ⟨la, lb, hlaL, hlbL, hlac, hlbc, hdisj_of_wt4 la lb hlac hlbc h3_4⟩
      obtain ⟨la, lb, hlaL, hlbL, hlac, hlbc, hdisj_ab⟩ := hex2
      have hneg4_0 : neg4.card = 0 := by omega
      have hall_neg2 : ∀ T ∈ negSupp, T.card = 2 := by
        intro T hT
        have hTne : T ≠ ∅ := by intro h; subst h; have := (Finset.mem_filter.mp hT).2; omega
        rcases hwt_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1 hTne with h2 | h4
        · exact h2
        · have : 0 < neg4.card := Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, h4⟩⟩
          omega
      have hsub_cross : negSupp ⊆ (la ×ˢ lb).image (fun p => ({p.1, p.2} : Finset (Fin 14))) := by
        intro T hT
        have hT2 := hall_neg2 T hT
        have hTla_neg : symmDiff T la ∈ negSupp := by
          simp only [L, Finset.mem_insert, Finset.mem_singleton] at hlaL
          rcases hlaL with h | h | h | h
          · rw [h] at hlac; simp at hlac
          · rw [h]; exact (hneg_closed T hT).1
          · rw [h]; exact (hneg_closed T hT).2.1
          · rw [h]; exact (hneg_closed T hT).2.2
        have hTlb_neg : symmDiff T lb ∈ negSupp := by
          simp only [L, Finset.mem_insert, Finset.mem_singleton] at hlbL
          rcases hlbL with h | h | h | h
          · rw [h] at hlbc; simp at hlbc
          · rw [h]; exact (hneg_closed T hT).1
          · rw [h]; exact (hneg_closed T hT).2.1
          · rw [h]; exact (hneg_closed T hT).2.2
        have hTla2 := hall_neg2 _ hTla_neg
        have hTlb2 := hall_neg2 _ hTlb_neg
        have ha1 : (T ∩ la).card = 1 := by have := card_symmDiff_eq_sub T la; omega
        have hb1 : (T ∩ lb).card = 1 := by have := card_symmDiff_eq_sub T lb; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ha1
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hb1
        have hxmem : x ∈ T ∩ la := hx.symm ▸ Finset.mem_singleton_self x
        have hymem : y ∈ T ∩ lb := hy.symm ▸ Finset.mem_singleton_self y
        have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj_ab (Finset.mem_inter.mp hxmem).2
          (h ▸ (Finset.mem_inter.mp hymem).2)
        have hTeq : ({x, y} : Finset (Fin 14)) = T := by
          have hsub : ({x, y} : Finset (Fin 14)) ⊆ T := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (Finset.mem_inter.mp hxmem).1
            · exact (Finset.mem_inter.mp hymem).1
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hT2, Finset.card_pair hxy])
        exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
          ⟨(Finset.mem_inter.mp hxmem).2, (Finset.mem_inter.mp hymem).2⟩, hTeq⟩
      have hle4 : negSupp.card ≤ 4 := by
        calc negSupp.card
            ≤ ((la ×ˢ lb).image (fun p => ({p.1, p.2} : Finset (Fin 14)))).card := Finset.card_le_card hsub_cross
          _ ≤ (la ×ˢ lb).card := Finset.card_image_le
          _ = 4 := by rw [Finset.card_product, hlac, hlbc]
      omega
  · -- ==================== CASE II: `0 ∉ H` (`¬(s₁ = 1 ∧ s₂ = 1)`) ====================
    -- Exactly one of `{l₁, l₂, l₃}` has sign `+1` (`lp`), and the other two have sign `-1` (`lm1, lm2`).
    have hex_split : ∃ lp lm1 lm2 : Finset (Fin 14),
        L = {∅, lp, lm1, lm2} ∧
        lp ≠ ∅ ∧ lm1 ≠ ∅ ∧ lm2 ≠ ∅ ∧ lp ≠ lm1 ∧ lp ≠ lm2 ∧ lm1 ≠ lm2 ∧
        symmDiff lm1 lm2 = lp ∧
        zCoeff f lp = 1 ∧ zCoeff f lm1 = -1 ∧ zCoeff f lm2 = -1 ∧
        (∀ x : Fin 14 → Bool, evenPartInt f x ≠ 0 →
          walshSign lp x = 1 ∧ walshSign lm1 x = -1 ∧ walshSign lm2 x = -1) := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact absurd ⟨rfl, rfl⟩ h0inH
      · refine ⟨l₁, l₂, l₃, ?_, hl₁_ne, hl₂_ne, hl₃_ne, hl₁₂, hl₁₃, hl₂₃,
          by rw [symmDiff_comm]; simp [l₃, symmDiff_symmDiff_cancel_right],
          hz_l₁, hz_l₂, by simpa [s₃] using hz_l₃, ?_⟩
        · ext T; simp [L]
        · intro x hx; exact ⟨(haff x hx).1, (haff x hx).2, by simpa [s₃] using haff3 x hx⟩
      · refine ⟨l₂, l₁, l₃, ?_, hl₂_ne, hl₁_ne, hl₃_ne, hl₁₂.symm, hl₂₃, hl₁₃,
          by simp [l₃, symmDiff_symmDiff_cancel_left],
          hz_l₂, hz_l₁, by simpa [s₃] using hz_l₃, ?_⟩
        · ext T; simp only [L, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        · intro x hx; exact ⟨(haff x hx).2, (haff x hx).1, by simpa [s₃] using haff3 x hx⟩
      · refine ⟨l₃, l₁, l₂, ?_, hl₃_ne, hl₁_ne, hl₂_ne, hl₁₃.symm, hl₂₃.symm, hl₁₂,
          rfl, by simpa [s₃] using hz_l₃, hz_l₁, hz_l₂, ?_⟩
        · ext T; simp only [L, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        · intro x hx; exact ⟨by simpa [s₃] using haff3 x hx, (haff x hx).1, (haff x hx).2⟩
    obtain ⟨lp, lm1, lm2, hLeq, hlp0, hlm10, hlm20, hpm1, hpm2, hm12, hsymp,
      hz_lp, hz_lm1, hz_lm2, haff_pm⟩ := hex_split
    have hlp_mem : lp ∈ evenSubsetsLe4 := hL_sub (by rw [hLeq]; simp)
    have hlm1_mem : lm1 ∈ evenSubsetsLe4 := hL_sub (by rw [hLeq]; simp)
    have hlm2_mem : lm2 ∈ evenSubsetsLe4 := hL_sub (by rw [hLeq]; simp)
    have hcoset_pm : ∀ T ∈ suppEven,
        (symmDiff T lp ∈ suppEven ∧ zCoeff f (symmDiff T lp) = zCoeff f T) ∧
        (symmDiff T lm1 ∈ suppEven ∧ zCoeff f (symmDiff T lm1) = -zCoeff f T) ∧
        (symmDiff T lm2 ∈ suppEven ∧ zCoeff f (symmDiff T lm2) = -zCoeff f T) := by
      intro T hT
      obtain ⟨hTm, hzT⟩ := Finset.mem_filter.mp hT
      have h1' := even_coset_rigidity f hdeg (Or.inl rfl) (fun x hx => (haff_pm x hx).1) T hTm hzT
      have h2' := even_coset_rigidity f hdeg (Or.inr rfl) (fun x hx => (haff_pm x hx).2.1) T hTm hzT
      have h3' := even_coset_rigidity f hdeg (Or.inr rfl) (fun x hx => (haff_pm x hx).2.2) T hTm hzT
      exact ⟨⟨Finset.mem_filter.mpr ⟨h1'.1, by omega⟩, by linarith⟩,
        ⟨Finset.mem_filter.mpr ⟨h2'.1, by omega⟩, by linarith⟩,
        ⟨Finset.mem_filter.mpr ⟨h3'.1, by omega⟩, by linarith⟩⟩
    -- Pick `u ≠ v` with `evenPartInt f (e_u) = -16 ≠ 0` and `evenPartInt f (e_v) = -16 ≠ 0`:
    -- Forces `{u, v} ⊆ lm1 ∩ lm2`!
    obtain ⟨u, v, huv, hfu, hfv⟩ := exists_two_layer13_coords f hS13
    have hEu : evenPartInt f (fun j => decide (j = u)) ≠ 0 := by
      rw [evenPartInt_unit_eq_neg16 f h1 hfu]; norm_num
    have hEv : evenPartInt f (fun j => decide (j = v)) ≠ 0 := by
      rw [evenPartInt_unit_eq_neg16 f h1 hfv]; norm_num
    have hu_m1 : u ∈ lm1 := by
      have := (haff_pm _ hEu).2.1; rw [walshSign_unit] at this
      by_contra h; simp [h] at this
    have hu_m2 : u ∈ lm2 := by
      have := (haff_pm _ hEu).2.2; rw [walshSign_unit] at this
      by_contra h; simp [h] at this
    have hv_m1 : v ∈ lm1 := by
      have := (haff_pm _ hEv).2.1; rw [walshSign_unit] at this
      by_contra h; simp [h] at this
    have hv_m2 : v ∈ lm2 := by
      have := (haff_pm _ hEv).2.2; rw [walshSign_unit] at this
      by_contra h; simp [h] at this
    let Q : Finset (Fin 14) := {u, v}
    have hQcard : Q.card = 2 := Finset.card_pair huv
    have hQ_sub1 : Q ⊆ lm1 := by
      intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hQ_sub2 : Q ⊆ lm2 := by
      intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    -- Compute slack of `L` and verify `slack(L) ≤ 4` leaves ONLY **Type A** and **Type B**!
    have hL_slack_eq :
        ∑ T ∈ L, evenTermSlack T (zCoeff f T) =
          evenTermSlack lp 1 + evenTermSlack lm1 (-1) + evenTermSlack lm2 (-1) := by
      rw [hLeq]
      rw [Finset.sum_insert (by simp [hlp0.symm, hlm10.symm, hlm20.symm]),
        Finset.sum_insert (by simp [hpm1, hpm2]), Finset.sum_pair hm12]
      have h0s : evenTermSlack (∅ : Finset (Fin 14)) (zCoeff f ∅) = 0 := by simp [evenTermSlack]
      rw [h0s, zero_add, hz_lp, hz_lm1, hz_lm2]; ring
    have hL_slack_le4 : ∑ T ∈ L, evenTermSlack T (zCoeff f T) ≤ 4 := by
      rw [← hReven_eq4]
      exact Finset.sum_le_sum_of_subset_of_nonneg hL_sub (fun T _ _ => evenTermSlack_nonneg T _)
    have hwt_lp := hwt_mem hlp_mem hlp0
    have hwt_m1 := hwt_mem hlm1_mem hlm10
    have hwt_m2 := hwt_mem hlm2_mem hlm20
    -- Helper for zero slack outside `L`: once `∑_{T ∈ L} slack = 4`, EVERY `T ∈ suppEven \ L` has standard sign!
    have hstd_outside : ∑ T ∈ L, evenTermSlack T (zCoeff f T) = 4 →
        ∀ T ∈ suppEven \ L,
          (T.card = 2 → zCoeff f T = -1) ∧ (T.card = 4 → zCoeff f T = 1) := by
      intro hL4 T hT
      have hT_sub : T ∈ evenSubsetsLe4 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hT).1).1
      have hT_notL : T ∉ L := (Finset.mem_sdiff.mp hT).2
      have hT_ne0 : zCoeff f T ≠ 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hT).1).2
      have hsub : insert T L ⊆ evenSubsetsLe4 := Finset.insert_subset hT_sub hL_sub
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => evenTermSlack_nonneg S (zCoeff f S))
      rw [Finset.sum_insert hT_notL, hL4, hReven_eq4] at hle
      have h0sl : evenTermSlack T (zCoeff f T) = 0 := le_antisymm (by linarith) (evenTermSlack_nonneg T _)
      constructor
      · intro h2; simp only [evenTermSlack, h2, ↓reduceIte] at h0sl
        rcases habs_one T hT_sub hT_ne0 with h | h <;> (rw [h] at h0sl ⊢; try norm_num at h0sl)
      · intro h4; simp only [evenTermSlack, h4, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte] at h0sl
        rcases habs_one T hT_sub hT_ne0 with h | h <;> (rw [h] at h0sl ⊢; try norm_num at h0sl)
    -- Notice: `suppEven \ L` has `20` elements, and `T ↦ T Δ lm1` is a sign-flipping involution on `suppEven \ L`,
    -- so exactly `10` elements of `suppEven \ L` have `z = -1` (and hence card 2 when slack(L) = 4)!
    let rest : Finset (Finset (Fin 14)) := suppEven \ L
    have hrest_card : rest.card = 20 := by
      rw [Finset.card_sdiff_of_subset hL_sub_supp, hsupp_card, hL_card]
    have hrest_closed : ∀ T ∈ rest,
        symmDiff T lp ∈ rest ∧ symmDiff T lm1 ∈ rest ∧ symmDiff T lm2 ∈ rest := by
      intro T hT
      obtain ⟨hTs, hTnotL⟩ := Finset.mem_sdiff.mp hT
      obtain ⟨⟨h1s, _⟩, ⟨h2s, _⟩, ⟨h3s, _⟩⟩ := hcoset_pm T hTs
      have hnotL : ∀ l ∈ L, symmDiff T l ∉ L := by
        intro l hl hmemL
        apply hTnotL
        have hTeq : T = symmDiff (symmDiff T l) l := by simp [symmDiff_symmDiff_cancel_right]
        rw [hTeq]
        -- `L` is a subgroup under `symmDiff`!
        have hsubgrp : ∀ a b : Finset (Fin 14), a ∈ L → b ∈ L → symmDiff a b ∈ L := by
          intro a b ha hb
          rw [hLeq] at ha hb ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
          have h1' : symmDiff lm1 lm2 = lp := hsymp
          have h2' : symmDiff lm2 lm1 = lp := by rw [symmDiff_comm]; exact hsymp
          have h3' : symmDiff lp lm1 = lm2 := by rw [← hsymp, symmDiff_comm lm1 lm2, symmDiff_symmDiff_cancel_right]
          have h4' : symmDiff lm1 lp = lm2 := by rw [← hsymp, symmDiff_symmDiff_cancel_left]
          have h5' : symmDiff lp lm2 = lm1 := by rw [← hsymp, symmDiff_symmDiff_cancel_right]
          have h6' : symmDiff lm2 lp = lm1 := by rw [← hsymp, symmDiff_comm lm1 lm2, symmDiff_symmDiff_cancel_left]
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            simp [empty_symmDiff, symmDiff_empty, symmDiff_self, h1', h2', h3', h4', h5', h6']
        exact hsubgrp _ l hmemL hl
      exact ⟨Finset.mem_sdiff.mpr ⟨h1s, hnotL lp (by rw [hLeq]; simp)⟩,
        Finset.mem_sdiff.mpr ⟨h2s, hnotL lm1 (by rw [hLeq]; simp)⟩,
        Finset.mem_sdiff.mpr ⟨h3s, hnotL lm2 (by rw [hLeq]; simp)⟩⟩
    let restNeg : Finset (Finset (Fin 14)) := rest.filter (fun T => zCoeff f T = -1)
    have hrestNeg_card : restNeg.card = 10 := by
      let restPos : Finset (Finset (Fin 14)) := rest.filter (fun T => zCoeff f T = 1)
      have hdisj : Disjoint restNeg restPos := by
        rw [Finset.disjoint_left]; intro T h1' h2'
        have := (Finset.mem_filter.mp h1').2; have := (Finset.mem_filter.mp h2').2; omega
      have hunion : restNeg ∪ restPos = rest := by
        ext T; simp only [restNeg, restPos, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hTs := (Finset.mem_sdiff.mp h).1
          rcases habs_one T (Finset.mem_filter.mp hTs).1 (Finset.mem_filter.mp hTs).2 with h1' | hm1
          · exact Or.inr ⟨h, h1'⟩
          · exact Or.inl ⟨h, hm1⟩
      have heq_card : restNeg.card = restPos.card := by
        apply Finset.card_bij (fun T _ => symmDiff T lm1)
        · intro T hT
          obtain ⟨hTr, hzm1⟩ := Finset.mem_filter.mp hT
          exact Finset.mem_filter.mpr ⟨(hrest_closed T hTr).2.1,
            by rw [(hcoset_pm T (Finset.mem_sdiff.mp hTr).1).2.1.2, hzm1]; norm_num⟩
        · intro T₁ _ T₂ _ hEq
          simpa [symmDiff_symmDiff_cancel_right] using congrArg (fun S => symmDiff S lm1) hEq
        · intro T hT
          obtain ⟨hTr, hz1⟩ := Finset.mem_filter.mp hT
          refine ⟨symmDiff T lm1, Finset.mem_filter.mpr ⟨(hrest_closed T hTr).2.1,
            by rw [(hcoset_pm T (Finset.mem_sdiff.mp hTr).1).2.1.2, hz1]⟩,
            by simp [symmDiff_symmDiff_cancel_right]⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hrest_card] at hsum
      omega
    -- Now case split on `(lm1.card, lm2.card, lp.card)`!
    -- Helper for Type A given `qSet, aSet` disjoint pairs with `L = {∅, aSet, qSet, aSet ∪ qSet}` and `z(aSet)=1, z(qSet)=-1, z(aSet∪qSet)=-1`:
    have hTypeA_contra : ∀ (qSet aSet : Finset (Fin 14)),
        qSet = Q → aSet.card = 2 → Disjoint qSet aSet →
        (lp = aSet ∧ ((lm1 = qSet ∧ lm2 = qSet ∪ aSet) ∨ (lm2 = qSet ∧ lm1 = qSet ∪ aSet))) →
        False := by
      intro qSet aSet hqEq haCard hdisj_qa ⟨hlpEq, hlmEq⟩
      have hL4 : ∑ T ∈ L, evenTermSlack T (zCoeff f T) = 4 := by
        rw [hL_slack_eq, hlpEq]
        have hqa4 : (qSet ∪ aSet).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj_qa, hqEq, hQcard, haCard]
        have hq2 : qSet.card = 2 := hqEq ▸ hQcard
        rcases hlmEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [evenTermSlack, haCard, hq2, hqa4]
      have hstd := hstd_outside hL4
      -- Every `T ∈ restNeg` has card 2, `T ∩ qSet = ∅`, and `(T ∩ aSet).card = 1`!
      obtain ⟨a, b, hab, haEq⟩ := Finset.card_eq_two.mp haCard
      have hrestNeg_struct : ∀ T ∈ restNeg,
          T.card = 2 ∧ Disjoint T qSet ∧ (T ∩ aSet).card = 1 := by
        intro T hT
        obtain ⟨hTr, hzm1⟩ := Finset.mem_filter.mp hT
        have hTs := (Finset.mem_sdiff.mp hTr).1
        have hTne : T ≠ ∅ := by intro h; subst h; omega
        have hT2 : T.card = 2 := by
          rcases hwt_mem (Finset.mem_filter.mp hTs).1 hTne with h2 | h4
          · exact h2
          · have := (hstd T hTr).2 h4; omega
        -- `symmDiff T aSet ∈ restNeg` has card 2, so `(T ∩ aSet).card = 1`!
        have hTa_r : symmDiff T aSet ∈ rest := hlpEq ▸ (hrest_closed T hTr).1
        have hTa_m1 : zCoeff f (symmDiff T aSet) = -1 := by
          rw [← hlpEq, (hcoset_pm T hTs).1.2, hzm1]
        have hTa2 : (symmDiff T aSet).card = 2 := by
          have hne : symmDiff T aSet ≠ ∅ := by
            intro h; apply (Finset.mem_sdiff.mp hTr).2
            rw [symmDiff_eq_bot.mp h, ← hlpEq, hLeq]; simp
          rcases hwt_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hTa_r).1).1 hne with h2 | h4
          · exact h2
          · have := (hstd _ hTa_r).2 h4; omega
        have hTa_inter : (T ∩ aSet).card = 1 := by have := card_symmDiff_eq_sub T aSet; omega
        -- `symmDiff T qSet ∈ rest` has `z = +1`, hence card `4`, so `Disjoint T qSet`!
        have hTq_r : symmDiff T qSet ∈ rest := by
          rcases hlmEq with ⟨h1', _⟩ | ⟨h2', _⟩
          · rw [← h1']; exact (hrest_closed T hTr).2.1
          · rw [← h2']; exact (hrest_closed T hTr).2.2
        have hTq_p1 : zCoeff f (symmDiff T qSet) = 1 := by
          rcases hlmEq with ⟨h1', _⟩ | ⟨h2', _⟩
          · rw [← h1', (hcoset_pm T hTs).2.1.2, hzm1]; norm_num
          · rw [← h2', (hcoset_pm T hTs).2.2.2, hzm1]; norm_num
        have hTq4 : (symmDiff T qSet).card = 4 := by
          have hne : symmDiff T qSet ≠ ∅ := by
            intro h; have hTq : T = qSet := symmDiff_eq_bot.mp h
            apply (Finset.mem_sdiff.mp hTr).2
            rw [hTq, hLeq]
            rcases hlmEq with ⟨h1', _⟩ | ⟨h2', _⟩
            · simp [h1']
            · simp [h2']
          rcases hwt_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hTq_r).1).1 hne with h2 | h4
          · have := (hstd _ hTq_r).1 h2; omega
          · exact h4
        have hTq_disj : Disjoint T qSet := disj_of_wt4 hT2 (hqEq ▸ hQcard) hTq4
        exact ⟨hT2, hTq_disj, hTa_inter⟩
      -- Let `X := {x : Fin 14 | x ∉ qSet ∪ aSet ∧ {a, x} ∈ restNeg}`. Show `X.card = 5` and
      -- `rest` is the disjoint union over `x ∈ X` of `{{a, x}, {b, x}, qSet ∪ {a, x}, qSet ∪ {b, x}}`!
      let X : Finset (Fin 14) := Finset.univ.filter (fun x => x ∉ qSet ∪ aSet ∧ ({a, x} : Finset (Fin 14)) ∈ restNeg)
      have ha_mem : a ∈ aSet := haEq.symm ▸ Finset.mem_insert_self a {b}
      have hb_mem : b ∈ aSet := haEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hpair_swap : ∀ x : Fin 14, x ∉ aSet → symmDiff ({a, x} : Finset (Fin 14)) aSet = {b, x} := by
        intro x hx; rw [haEq]; ext z
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        have hxa : x ≠ a := fun h => hx (h ▸ ha_mem)
        have hxb : x ≠ b := fun h => hx (h ▸ hb_mem)
        by_cases za : z = a <;> by_cases zb : z = b <;> by_cases zx : z = x <;>
          simp [za, zb, zx, hab, hab.symm, hxa, hxa.symm, hxb, hxb.symm]
      have hX_card : X.card = 5 := by
        -- `restNeg` bijects with `X × Bool` via `(x, false) ↦ {a, x}`, `(x, true) ↦ {b, x}`!
        have h2X : 2 * X.card = restNeg.card := by
          have hcard_prod : (X ×ˢ (Finset.univ : Finset Bool)).card = 2 * X.card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
          rw [← hcard_prod]
          apply Finset.card_bij (fun p _ => if p.2 then ({b, p.1} : Finset (Fin 14)) else {a, p.1})
          · intro ⟨x, flag⟩ hp
            have hxX := (Finset.mem_product.mp hp).1
            obtain ⟨_, hxnot, hax⟩ := Finset.mem_filter.mp hxX
            have hxnotA : x ∉ aSet := fun h => hxnot (Finset.mem_union_right _ h)
            cases flag
            · simpa using hax
            · simp only [↓reduceIte]
              rw [← hpair_swap x hxnotA]
              have hax_r := (Finset.mem_filter.mp hax).1
              have hax_s := (Finset.mem_sdiff.mp hax_r).1
              exact Finset.mem_filter.mpr ⟨hlpEq ▸ (hrest_closed _ hax_r).1,
                by rw [← hlpEq, (hcoset_pm ({a, x} : Finset (Fin 14)) hax_s).1.2, (Finset.mem_filter.mp hax).2]⟩
          · intro ⟨x₁, f₁⟩ hp₁ ⟨x₂, f₂⟩ hp₂ hEq
            have hx1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2.1
            have hx2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2.1
            have h1a : x₁ ≠ a := fun h => hx1 (Finset.mem_union_right _ (h ▸ ha_mem))
            have h1b : x₁ ≠ b := fun h => hx1 (Finset.mem_union_right _ (h ▸ hb_mem))
            have h2a : x₂ ≠ a := fun h => hx2 (Finset.mem_union_right _ (h ▸ ha_mem))
            have h2b : x₂ ≠ b := fun h => hx2 (Finset.mem_union_right _ (h ▸ hb_mem))
            cases f₁ <;> cases f₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq
            · have : x₁ ∈ ({a, x₂} : Finset (Fin 14)) := by rw [← hEq]; simp
              simp [h1a] at this; exact Prod.ext this rfl
            · exfalso
              have : a ∈ ({b, x₂} : Finset (Fin 14)) := by rw [← hEq]; simp
              simp [hab, h2a.symm] at this
            · exfalso
              have : b ∈ ({a, x₂} : Finset (Fin 14)) := by rw [← hEq]; simp
              simp [hab.symm, h2b.symm] at this
            · have : x₁ ∈ ({b, x₂} : Finset (Fin 14)) := by rw [← hEq]; simp
              simp [h1b] at this; exact Prod.ext this rfl
          · intro T hT
            obtain ⟨hT2, hTdisjQ, hTa1⟩ := hrestNeg_struct T hT
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hTa1
            have hcmem : c ∈ T ∩ aSet := hc.symm ▸ Finset.mem_singleton_self c
            have hcT : c ∈ T := (Finset.mem_inter.mp hcmem).1
            have hcA : c ∈ aSet := (Finset.mem_inter.mp hcmem).2
            have hTerc : (T.erase c).card = 1 := by rw [Finset.card_erase_of_mem hcT, hT2]
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hTerc
            have hxT : x ∈ T := (Finset.mem_erase.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
            have hxc : x ≠ c := (Finset.mem_erase.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
            have hTeq : ({c, x} : Finset (Fin 14)) = T := by rw [← Finset.insert_erase hcT, hx]
            have hxnotA : x ∉ aSet := by
              intro h
              have : x ∈ T ∩ aSet := Finset.mem_inter.mpr ⟨hxT, h⟩
              rw [hc, Finset.mem_singleton] at this; exact hxc this
            have hxnotQ : x ∉ qSet := Finset.disjoint_left.mp hTdisjQ hxT
            have hxnotQA : x ∉ qSet ∪ aSet := by simp [hxnotQ, hxnotA]
            rw [haEq] at hcA; simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
            rcases hcA with hcA | hcA
            · rw [hcA] at hTeq
              refine ⟨(x, false), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hxnotQA, hTeq.symm ▸ hT⟩, Finset.mem_univ _⟩, hTeq⟩
            · rw [hcA] at hTeq
              have hax : ({a, x} : Finset (Fin 14)) ∈ restNeg := by
                have hsw : symmDiff ({b, x} : Finset (Fin 14)) aSet = ({a, x} : Finset (Fin 14)) := by
                  rw [← hpair_swap x hxnotA, symmDiff_symmDiff_cancel_right]
                rw [← hsw]
                have hTr := (Finset.mem_filter.mp hT).1
                have hTs := (Finset.mem_sdiff.mp hTr).1
                rw [← hTeq] at hTr hTs hT
                exact Finset.mem_filter.mpr ⟨hlpEq ▸ (hrest_closed _ hTr).1,
                  by rw [← hlpEq, (hcoset_pm _ hTs).1.2, (Finset.mem_filter.mp hT).2]⟩
              refine ⟨(x, true), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hxnotQA, hax⟩, Finset.mem_univ _⟩, hTeq⟩
        omega
      -- Pick any `x₀ ∈ X`, and evaluate `evenPartInt f y` at `y := fun j => decide (j = u ∨ j = x₀)`!
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have hx₀notQA : x₀ ∉ qSet ∪ aSet := (Finset.mem_filter.mp hx₀).2.1
      have hux₀ : u ≠ x₀ := fun h => hx₀notQA (Finset.mem_union_left _ (by rw [← h, hqEq]; simp [Q]))
      let y : Fin 14 → Bool := fun j => decide (j = u ∨ j = x₀)
      have heval_y := evenPartInt_eq_sum f hdeg y
      have hfilt_y : ∑ T ∈ evenSubsetsLe4, zCoeff f T * walshSign T y =
          (∑ T ∈ L, zCoeff f T * walshSign T y) + ∑ T ∈ rest, zCoeff f T * walshSign T y := by
        have h1' : ∑ T ∈ evenSubsetsLe4, zCoeff f T * walshSign T y =
            ∑ T ∈ suppEven, zCoeff f T * walshSign T y := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro T hT hnot
          have hz : zCoeff f T = 0 := by
            simp only [Finset.mem_filter, not_and, not_not] at hnot; exact hnot hT
          simp [hz]
        rw [h1', ← Finset.sum_sdiff hL_sub_supp, add_comm]
      -- Compute sum over `L` at `y`: `1 + 1 - (-1) - (-1) = 4`!
      have hy_u : y u = true := by simp [y]
      have hy_v : y v = false := by
        have hvx0 : v ≠ x₀ := fun h => hx₀notQA (Finset.mem_union_left _ (by rw [← h, hqEq]; simp [Q]))
        simp [y, huv.symm, hvx0]
      have hy_a : y a = false := by
        have hau : a ≠ u := fun h => Finset.disjoint_left.mp hdisj_qa (by rw [hqEq]; simp [Q]) (h ▸ ha_mem)
        have hax0 : a ≠ x₀ := fun h => hx₀notQA (Finset.mem_union_right _ (h ▸ ha_mem))
        simp [y, hau, hax0]
      have hy_b : y b = false := by
        have hbu : b ≠ u := fun h => Finset.disjoint_left.mp hdisj_qa (by rw [hqEq]; simp [Q]) (h ▸ hb_mem)
        have hbx0 : b ≠ x₀ := fun h => hx₀notQA (Finset.mem_union_right _ (h ▸ hb_mem))
        simp [y, hbu, hbx0]
      have hwy_Q : walshSign qSet y = -1 := by
        rw [hqEq]; unfold Q
        rw [walshSign_insert (by simp [huv]), walshSign_singleton]
        simp [hy_u, hy_v]
      have hwy_A : walshSign aSet y = 1 := by
        rw [haEq, walshSign_insert (by simp [hab]), walshSign_singleton]
        simp [hy_a, hy_b]
      have hwy_QA : walshSign (qSet ∪ aSet) y = -1 := by
        rw [← symmDiff_eq_union_of_disjoint hdisj_qa, ← walshSign_mul, hwy_Q, hwy_A]; norm_num
      have hsum_L_y : ∑ T ∈ L, zCoeff f T * walshSign T y = 4 := by
        rw [hLeq, Finset.sum_insert (by simp [hlp0.symm, hlm10.symm, hlm20.symm]),
          Finset.sum_insert (by simp [hpm1, hpm2]), Finset.sum_pair hm12]
        rw [hz_empty, walshSign_empty, hz_lp, hz_lm1, hz_lm2, hlpEq, hwy_A]
        rcases hlmEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hwy_Q, hwy_QA] <;> norm_num
      -- Compute sum over `rest` at `y`: for EVERY `T ∈ restNeg`, its pair `{T, T Δ qSet}` gives
      -- `z_T χ_T(y) + z_{TΔqSet} χ_{TΔqSet}(y) = -χ_T(y) + (-χ_T(y)) = -2 χ_T(y)`!
      -- And `rest` is the disjoint union of `restNeg` and `restPos` (which bijects with `restNeg` via `T ↦ T Δ qSet`)!
      have hsum_rest_y : ∑ T ∈ rest, zCoeff f T * walshSign T y = -12 := by
        let restPos := rest.filter (fun T => zCoeff f T = 1)
        have hdisj_np : Disjoint restNeg restPos := by
          rw [Finset.disjoint_left]; intro T h1' h2'
          have := (Finset.mem_filter.mp h1').2; have := (Finset.mem_filter.mp h2').2; omega
        have hunion_np : restNeg ∪ restPos = rest := by
          ext T; simp only [restNeg, restPos, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            have hTs := (Finset.mem_sdiff.mp h).1
            rcases habs_one T (Finset.mem_filter.mp hTs).1 (Finset.mem_filter.mp hTs).2 with h1' | hm1
            · exact Or.inr ⟨h, h1'⟩
            · exact Or.inl ⟨h, hm1⟩
        have hpos_eq : ∑ T ∈ restPos, zCoeff f T * walshSign T y = -∑ T ∈ restNeg, walshSign T y := by
          rw [← Finset.sum_neg_distrib]
          symm
          apply Finset.sum_nbij (fun T => symmDiff T qSet)
          · intro T hT
            obtain ⟨hTr, hzm1⟩ := Finset.mem_filter.mp hT
            have hTs := (Finset.mem_sdiff.mp hTr).1
            rcases hlmEq with ⟨h1', _⟩ | ⟨h2', _⟩
            · rw [← h1']; exact Finset.mem_filter.mpr ⟨(hrest_closed T hTr).2.1,
                by rw [(hcoset_pm T hTs).2.1.2, hzm1]; norm_num⟩
            · rw [← h2']; exact Finset.mem_filter.mpr ⟨(hrest_closed T hTr).2.2,
                by rw [(hcoset_pm T hTs).2.2.2, hzm1]; norm_num⟩
          · intro T₁ _ T₂ _ hEq
            simpa [symmDiff_symmDiff_cancel_right] using congrArg (fun S => symmDiff S qSet) hEq
          · intro T hT
            obtain ⟨hTr, hz1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hT)
            have hTs := (Finset.mem_sdiff.mp hTr).1
            refine ⟨symmDiff T qSet, Finset.mem_coe.mpr ?_, by simp [symmDiff_symmDiff_cancel_right]⟩
            rcases hlmEq with ⟨h1', _⟩ | ⟨h2', _⟩
            · rw [← h1']; exact Finset.mem_filter.mpr ⟨(hrest_closed T hTr).2.1,
                by rw [(hcoset_pm T hTs).2.1.2, hz1]⟩
            · rw [← h2']; exact Finset.mem_filter.mpr ⟨(hrest_closed T hTr).2.2,
                by rw [(hcoset_pm T hTs).2.2.2, hz1]⟩
          · intro T hT
            obtain ⟨hTr, hzm1⟩ := Finset.mem_filter.mp hT
            have hTs := (Finset.mem_sdiff.mp hTr).1
            have hz1 : zCoeff f (symmDiff T qSet) = 1 := by
              rcases hlmEq with ⟨h1', _⟩ | ⟨h2', _⟩
              · rw [← h1', (hcoset_pm T hTs).2.1.2, hzm1]; norm_num
              · rw [← h2', (hcoset_pm T hTs).2.2.2, hzm1]; norm_num
            rw [hz1, one_mul, ← walshSign_mul, hwy_Q]; ring
        have hneg_eq : ∑ T ∈ restNeg, zCoeff f T * walshSign T y = -∑ T ∈ restNeg, walshSign T y := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro T hT
          rw [(Finset.mem_filter.mp hT).2]; ring
        -- Compute `∑ T ∈ restNeg, walshSign T y = 6` (`{a, x₀}` and `{b, x₀}` give `-1`, the other 8 give `+1`!):
        have hrestNeg_walsh : ∑ T ∈ restNeg, walshSign T y = 6 := by
          let hit : Finset (Finset (Fin 14)) := {{a, x₀}, {b, x₀}}
          have hax0_mem : ({a, x₀} : Finset (Fin 14)) ∈ restNeg := (Finset.mem_filter.mp hx₀).2.2
          have hbx0_mem : ({b, x₀} : Finset (Fin 14)) ∈ restNeg := by
            have hx0notA : x₀ ∉ aSet := fun h => hx₀notQA (Finset.mem_union_right _ h)
            rw [← hpair_swap x₀ hx0notA]
            have hTr := (Finset.mem_filter.mp hax0_mem).1
            exact Finset.mem_filter.mpr ⟨hlpEq ▸ (hrest_closed _ hTr).1,
              by rw [← hlpEq, (hcoset_pm _ (Finset.mem_sdiff.mp hTr).1).1.2, (Finset.mem_filter.mp hax0_mem).2]⟩
          have hhit_sub : hit ⊆ restNeg := by
            intro T hT; simp only [hit, Finset.mem_insert, Finset.mem_singleton] at hT
            rcases hT with rfl | rfl <;> assumption
          have hhit_ne : ({a, x₀} : Finset (Fin 14)) ≠ {b, x₀} := by
            intro h
            have : a ∈ ({b, x₀} : Finset (Fin 14)) := h ▸ Finset.mem_insert_self a {x₀}
            have hax0 : a ≠ x₀ := fun h' => hx₀notQA (Finset.mem_union_right _ (h' ▸ ha_mem))
            simp [hab, hax0] at this
          have hhit_card : hit.card = 2 := Finset.card_pair hhit_ne
          have hwalsh_hit : ∀ T ∈ hit, walshSign T y = -1 := by
            intro T hT; simp only [hit, Finset.mem_insert, Finset.mem_singleton] at hT
            have hyx0 : y x₀ = true := by simp [y]
            rcases hT with rfl | rfl
            · have hax0 : a ≠ x₀ := fun h' => hx₀notQA (Finset.mem_union_right _ (h' ▸ ha_mem))
              rw [walshSign_insert (by simp [hax0]), walshSign_singleton]; simp [hy_a, hyx0]
            · have hbx0 : b ≠ x₀ := fun h' => hx₀notQA (Finset.mem_union_right _ (h' ▸ hb_mem))
              rw [walshSign_insert (by simp [hbx0]), walshSign_singleton]; simp [hy_b, hyx0]
          have hwalsh_miss : ∀ T ∈ restNeg \ hit, walshSign T y = 1 := by
            intro T hT
            obtain ⟨hTn, hTnotHit⟩ := Finset.mem_sdiff.mp hT
            obtain ⟨hT2, hTdisjQ, hTa1⟩ := hrestNeg_struct T hTn
            have huT : u ∉ T := Finset.disjoint_right.mp hTdisjQ (by rw [hqEq]; simp [Q])
            have hx0T : x₀ ∉ T := by
              intro hx0in
              obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hTa1
              have hcm : c ∈ T ∩ aSet := hc.symm ▸ Finset.mem_singleton_self c
              have hcT := (Finset.mem_inter.mp hcm).1
              have hcA := (Finset.mem_inter.mp hcm).2
              have hcx0 : c ≠ x₀ := fun h => hx₀notQA (Finset.mem_union_right _ (h ▸ hcA))
              have hTeq : ({c, x₀} : Finset (Fin 14)) = T := by
                have hsub : ({c, x₀} : Finset (Fin 14)) ⊆ T := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact Finset.eq_of_subset_of_card_le hsub (by rw [hT2, Finset.card_pair hcx0])
              rw [haEq] at hcA; simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
              apply hTnotHit
              rcases hcA with rfl | rfl <;> simp [hit, ← hTeq]
            rw [walshSign_pair T hux₀]; simp [huT, hx0T]
          rw [← Finset.sum_sdiff hhit_sub]
          have h1' : ∑ T ∈ restNeg \ hit, walshSign T y = 8 := by
            calc ∑ T ∈ restNeg \ hit, walshSign T y = ∑ _T ∈ restNeg \ hit, (1 : ℤ) :=
                  Finset.sum_congr rfl hwalsh_miss
              _ = 8 := by rw [Finset.sum_const, Finset.card_sdiff_of_subset hhit_sub, hrestNeg_card, hhit_card]; norm_num
          have h2' : ∑ T ∈ hit, walshSign T y = -2 := by
            calc ∑ T ∈ hit, walshSign T y = ∑ _T ∈ hit, (-1 : ℤ) := Finset.sum_congr rfl hwalsh_hit
              _ = -2 := by rw [Finset.sum_const, hhit_card]; norm_num
          linarith
        rw [← hunion_np, Finset.sum_union hdisj_np, hneg_eq, hpos_eq, hrestNeg_walsh]; ring
      rw [hfilt_y, hsum_L_y, hsum_rest_y] at heval_y
      rcases evenPartInt_values f y with hv' | hv' | hv' <;> linarith
    -- Now dispatch `(lm1.card, lm2.card, lp.card)`:
    rcases hwt_m1 with hm1_2 | hm1_4
    · -- `lm1.card = 2`, so `lm1 = Q`, `lm2.card = 4`, `lp = lm2 \ Q` has card 2 -> Type A!
      have hlm1Q : lm1 = Q := (Finset.eq_of_subset_of_card_le hQ_sub1 (by rw [hm1_2, hQcard])).symm
      have hm2_4 : lm2.card = 4 := by
        rcases hwt_m2 with hm2_2 | hm2_4
        · exfalso; apply hm12
          have hlm2Q : lm2 = Q := (Finset.eq_of_subset_of_card_le hQ_sub2 (by rw [hm2_2, hQcard])).symm
          rw [hlm1Q, hlm2Q]
        · exact hm2_4
      let aSet := lm2 \ Q
      have haCard : aSet.card = 2 := by rw [Finset.card_sdiff_of_subset hQ_sub2, hm2_4, hQcard]
      have hdisj_qa : Disjoint Q aSet := Finset.disjoint_sdiff
      have hlm2_eq : lm2 = Q ∪ aSet := (Finset.union_sdiff_of_subset hQ_sub2).symm
      have hlp_eq : lp = aSet := by
        rw [← hsymp, hlm1Q, hlm2_eq, ← symmDiff_eq_union_of_disjoint hdisj_qa,
          symmDiff_symmDiff_cancel_left]
      exact hTypeA_contra Q aSet rfl haCard hdisj_qa ⟨hlp_eq, Or.inl ⟨hlm1Q, hlm2_eq⟩⟩
    · rcases hwt_m2 with hm2_2 | hm2_4
      · -- Symmetric Type A (`lm2 = Q`)!
        have hlm2Q : lm2 = Q := (Finset.eq_of_subset_of_card_le hQ_sub2 (by rw [hm2_2, hQcard])).symm
        let aSet := lm1 \ Q
        have haCard : aSet.card = 2 := by rw [Finset.card_sdiff_of_subset hQ_sub1, hm1_4, hQcard]
        have hdisj_qa : Disjoint Q aSet := Finset.disjoint_sdiff
        have hlm1_eq : lm1 = Q ∪ aSet := (Finset.union_sdiff_of_subset hQ_sub1).symm
        have hlp_eq : lp = aSet := by
          rw [← hsymp, hlm2Q, hlm1_eq, ← symmDiff_eq_union_of_disjoint hdisj_qa,
            symmDiff_comm Q aSet, symmDiff_symmDiff_cancel_right]
        exact hTypeA_contra Q aSet rfl haCard hdisj_qa ⟨hlp_eq, Or.inr ⟨hlm2Q, hlm1_eq⟩⟩
      · -- Both `lm1.card = 4` and `lm2.card = 4`!
        rcases hwt_lp with hlp_2 | hlp_4
        · -- `lp.card = 2` gives `slack(L) = 2 + 2 + 2 = 6 > 4`, contradiction!
          rw [hL_slack_eq] at hL_slack_le4
          simp [evenTermSlack, hlp_2, hm1_4, hm2_4] at hL_slack_le4
        · -- **Type B**: `lp.card = lm1.card = lm2.card = 4`, `slack(L) = 0 + 2 + 2 = 4`!
          -- `lm1 ∩ lm2 = Q`, `A := lm1 \ Q`, `B := lm2 \ Q` are disjoint pairs with `lp = A ∪ B`!
          -- Every `T ∈ restNeg` has `T.card = 2`, `(T Δ lp).card = 2 ⇒ T ⊆ A ∪ B`, and `(T Δ lm1).card = 4 ⇒ |T ∩ A| = 1, |T ∩ B| = 1`,
          -- giving `10 = restNeg.card ≤ 4`!
          have hL4 : ∑ T ∈ L, evenTermSlack T (zCoeff f T) = 4 := by
            rw [hL_slack_eq]; simp [evenTermSlack, hlp_4, hm1_4, hm2_4]
          have hstd := hstd_outside hL4
          have hinter2 : (lm1 ∩ lm2).card = 2 := by
            have := card_symmDiff_eq_sub lm1 lm2; rw [hsymp, hlp_4, hm1_4, hm2_4] at this; omega
          have hinterQ : lm1 ∩ lm2 = Q :=
            (Finset.eq_of_subset_of_card_le (Finset.subset_inter hQ_sub1 hQ_sub2) (by rw [hinter2, hQcard])).symm
          let A := lm1 \ Q
          let B := lm2 \ Q
          have hA2 : A.card = 2 := by rw [Finset.card_sdiff_of_subset hQ_sub1, hm1_4, hQcard]
          have hB2 : B.card = 2 := by rw [Finset.card_sdiff_of_subset hQ_sub2, hm2_4, hQcard]
          have hdisj_AB : Disjoint A B := by
            rw [Finset.disjoint_left]; intro x hxA hxB
            have hm : x ∈ lm1 ∩ lm2 := Finset.mem_inter.mpr
              ⟨(Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxB).1⟩
            rw [hinterQ] at hm; exact (Finset.mem_sdiff.mp hxA).2 hm
          have hlp_AB : lp = A ∪ B := by
            rw [← hsymp]; ext x
            simp only [A, B, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨h1', h2'⟩ | ⟨h2', h1'⟩)
              · left; refine ⟨h1', fun hxQ => h2' (hQ_sub2 hxQ)⟩
              · right; refine ⟨h2', fun hxQ => h1' (hQ_sub1 hxQ)⟩
            · rintro (⟨h1', hnotQ⟩ | ⟨h2', hnotQ⟩)
              · left; refine ⟨h1', fun h2' => hnotQ (hinterQ ▸ Finset.mem_inter.mpr ⟨h1', h2'⟩)⟩
              · right; refine ⟨h2', fun h1' => hnotQ (hinterQ ▸ Finset.mem_inter.mpr ⟨h1', h2'⟩)⟩
          have hsub_cross : restNeg ⊆ (A ×ˢ B).image (fun p => ({p.1, p.2} : Finset (Fin 14))) := by
            intro T hT
            obtain ⟨hTr, hzm1⟩ := Finset.mem_filter.mp hT
            have hTs := (Finset.mem_sdiff.mp hTr).1
            have hTne : T ≠ ∅ := by intro h; subst h; omega
            have hT2 : T.card = 2 := by
              rcases hwt_mem (Finset.mem_filter.mp hTs).1 hTne with h2 | h4
              · exact h2
              · have := (hstd T hTr).2 h4; omega
            -- `symmDiff T lp ∈ restNeg` has card 2, so `(T ∩ lp).card = 2 ⇒ T ⊆ lp = A ∪ B`!
            have hTp_r := (hrest_closed T hTr).1
            have hTp_m1 : zCoeff f (symmDiff T lp) = -1 := by rw [(hcoset_pm T hTs).1.2, hzm1]
            have hTp2 : (symmDiff T lp).card = 2 := by
              have hne : symmDiff T lp ≠ ∅ := by
                intro h; apply (Finset.mem_sdiff.mp hTr).2
                rw [symmDiff_eq_bot.mp h, hLeq]; simp
              rcases hwt_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hTp_r).1).1 hne with h2 | h4
              · exact h2
              · have := (hstd _ hTp_r).2 h4; omega
            have hTsub_lp : T ⊆ A ∪ B := by
              have hcap : (T ∩ lp).card = 2 := by have := card_symmDiff_eq_sub T lp; omega
              have hEq : T ∩ lp = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
              rw [← hlp_AB, ← hEq]; exact Finset.inter_subset_right
            -- `symmDiff T lm1 ∈ rest` has `z = +1`, hence card `4`, so `(T ∩ lm1).card = 1`!
            have hTm1_r := (hrest_closed T hTr).2.1
            have hTm1_p1 : zCoeff f (symmDiff T lm1) = 1 := by
              rw [(hcoset_pm T hTs).2.1.2, hzm1]; norm_num
            have hTm1_4 : (symmDiff T lm1).card = 4 := by
              have hne : symmDiff T lm1 ≠ ∅ := by
                intro h; apply (Finset.mem_sdiff.mp hTr).2
                rw [symmDiff_eq_bot.mp h, hLeq]; simp
              rcases hwt_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hTm1_r).1).1 hne with h2 | h4
              · have := (hstd _ hTm1_r).1 h2; omega
              · exact h4
            have hTm1_inter : (T ∩ lm1).card = 1 := by have := card_symmDiff_eq_sub T lm1; omega
            have hTA_eq : T ∩ A = T ∩ lm1 := by
              ext x; simp only [A, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro ⟨hxT, hx1, _⟩; exact ⟨hxT, hx1⟩
              · rintro ⟨hxT, hx1⟩
                refine ⟨hxT, hx1, fun hxQ => ?_⟩
                rcases Finset.mem_union.mp (hTsub_lp hxT) with hA' | hB'
                · exact (Finset.mem_sdiff.mp hA').2 hxQ
                · exact (Finset.mem_sdiff.mp hB').2 hxQ
            have hTA1 : (T ∩ A).card = 1 := by rw [hTA_eq]; exact hTm1_inter
            have hTB1 : (T ∩ B).card = 1 := by
              have hdisj_t : Disjoint (T ∩ A) (T ∩ B) :=
                hdisj_AB.mono Finset.inter_subset_right Finset.inter_subset_right
              have hunion_t : (T ∩ A) ∪ (T ∩ B) = T := by
                rw [← Finset.inter_union_distrib_left]
                exact Finset.inter_eq_left.mpr hTsub_lp
              have := Finset.card_union_of_disjoint hdisj_t
              rw [hunion_t, hT2, hTA1] at this; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hTA1
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hTB1
            have hxm : x ∈ T ∩ A := hx.symm ▸ Finset.mem_singleton_self x
            have hym : y ∈ T ∩ B := hy.symm ▸ Finset.mem_singleton_self y
            have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj_AB
              (Finset.mem_inter.mp hxm).2 (h ▸ (Finset.mem_inter.mp hym).2)
            have hTeq : ({x, y} : Finset (Fin 14)) = T := by
              have hsub : ({x, y} : Finset (Fin 14)) ⊆ T := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact (Finset.mem_inter.mp hxm).1
                · exact (Finset.mem_inter.mp hym).1
              exact Finset.eq_of_subset_of_card_le hsub (by rw [hT2, Finset.card_pair hxy])
            exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
              ⟨(Finset.mem_inter.mp hxm).2, (Finset.mem_inter.mp hym).2⟩, hTeq⟩
          have hle4 : restNeg.card ≤ 4 := by
            calc restNeg.card
                ≤ ((A ×ˢ B).image (fun p => ({p.1, p.2} : Finset (Fin 14)))).card := Finset.card_le_card hsub_cross
              _ ≤ (A ×ˢ B).card := Finset.card_image_le
              _ = 4 := by rw [Finset.card_product, hA2, hB2]
          omega

end DegreeSensitivity
