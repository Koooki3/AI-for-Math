module

public import DegreeSensitivity.TrackAPos2ObstructionAndBounds

@[expose] public section

/-!
# Branch B Anomaly Coverage Irreducibility, Unique FAC Spectrum & Fourier Convolution Parity (Tier-12 `M4`)

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing:

1. **Anomaly Coverage Irreducibility & Unconditional Branch B Collapse**
   (`s2_eq_90_branchB_irreducibility_and_unconditional_bounds_raw`):
   For every normalized, origin-sensitive, pointwise self-dual `(14, 5)` Boolean function `f`
   with `S_2(f) = 90` in Branch B (no two intersecting isolated clean pairs):
   - *(Irreducibility, unconditional)* Every anomaly support `P ∈ anom` (`|anom| = 8`, `r_P = 2`)
     contains a **Private Isolated Pair** `{i, j} ⊆ P ∩ I` (`i ≠ j`, `defectDeg f i = 0`,
     `defectDeg f j = 0`, `pairSlack f i j = 2`, covered ONLY by `P`).
   - *(Unconditional `n_1 = 0` and `p = 0`)* No degree-1 anomaly (`n_1 = 0`) and NO degree-5
     `+2` anomaly (`p = 0`, invoking `isolated_r2_pair_no_deg5_pos2_anomaly_proof` on the
     private isolated pair), completely replacing the Tier-11 double-coverage capacity analysis.
   - *(Unconditional `n_3 ≤ 1`)* Pure combinatorial `C_6` derangement refutation of `n_3 = 2, q = 6`,
     leaving only `(n_3, p, q) ∈ {(0, 0, 8), (1, 0, 7)}` unconditionally.

2. **Unique FAC Branch B Spectrum & Isolated `R_{ij} = 2` Partner Lower Bounds**
   (`s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners_raw`):
   Under explicit **Full Anomaly Coverage** (`∀ v : Fin 14, ∃ T ∈ anom, v ∈ T`):
   - Refutes `(n_3, p, q) = (1, 0, 7)` via the same `C_6` derangement lemma, locking the
     unique anomaly spectrum type **`(n_3, p, q) = (0, 0, 8)`** (8 degree-5 `-1` anomalies).
   - Locks the exact global Fourier coefficient counts:
     `10 × (+1)` and `4 × (+2)` at degree 1, `108 × (-1)` at degree 3, `8 × (-1)` and `114 × (+1)`
     at degree 5 (exact **`|C_5^odd| = 122`**).
   - Proves **`N_2^I ≥ 47`** (at least `47` unordered isolated pairs with `pairSlack f i j = 2`,
     each a Single-Negative-Triangle Complex) and that **at least `10` isolated coordinates**
     each possess **at least `8` isolated `R_{ij} = 2` partners**.

3. **Exact Fourier Booleanity Convolution & Mod-2 Parity**
   (`fourier_booleanity_convolution_exact_and_mod2_parity_raw`):
   For every degree-`≤ 5` Boolean function `f : {0,1}^{14} → {0,1}` and every nonempty `U ⊆ Fin 14`:
   - Exact integer convolution: `∑_{T ∈ subsetsLe5} z_T · z_{T ∆ U} = 0`.
   - Mod-2 unordered-pair parity: the number of unordered odd-coefficient pairs `{A, B}` with
     `A ∆ B = U` is **even**.
   - Weight-`10` specialization (`|U| = 10`): exact signed sum over disjoint 5-sets `A ⊔ B = U`
     vanishes, the count of unordered odd 5-set partitions `A ⊔ B = U` is **even**, and whenever
     `U` contains no negative degree-5 coefficient (`∀ A ⊆ U, |A| = 5 → 0 ≤ z_A`), no two
     disjoint 5-sets `A, B ⊆ U` can both have nonzero `z_A, z_B`.
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Shared Combinatorial `C_6` Derangement Lemma (for both `n_3 = 2` and FAC `n_3 = 1`) -/

/-- If `T₁, T₂, W` are pairwise disjoint finsets of sizes `3, 3, 6`, `A5` is a 6-element family of
subsets of `T₁ ∪ T₂ ∪ W` such that:
- every `P ∈ A5` has `|P ∩ T₁| = 1`, `|P ∩ T₂| = 1`, `|P ∩ W| = 3`,
- there is a bijection `σ : Fin 14 → Fin 14` mapping `T₁` into `T₂` with `∀ a ∈ T₁, ∀ P ∈ A5, ¬ (a ∈ P ∧ σ a ∈ P)`,
- distinct `P₁ ≠ P₂ ∈ A5` cannot share BOTH their `T₁`-vertex and their `T₂`-vertex,
- every `w ∈ W` lies in exactly `3` sets of `A5` and covers ALL of `T₁ ∪ T₂` via `A5`,
then there exists `w₀ ∈ W` and 3 distinct vertices `w₁, w₂, w₃ ∈ W \ {w₀}` that NEVER co-occur
with `w₀` in any `P ∈ A5`. -/
private lemma c6_derangement_three_uncovered_partners
    (T₁ T₂ W : Finset (Fin 14)) (A5 : Finset (Finset (Fin 14)))
    (hT1 : T₁.card = 3) (hT2 : T₂.card = 3) (hW : W.card = 6)
    (hD12 : Disjoint T₁ T₂) (hD1W : Disjoint T₁ W) (hD2W : Disjoint T₂ W)
    (hA5card : A5.card = 6)
    (hP1 : ∀ P ∈ A5, (P ∩ T₁).card = 1)
    (hP2 : ∀ P ∈ A5, (P ∩ T₂).card = 1)
    (hPW : ∀ P ∈ A5, (P ∩ W).card = 3)
    (σ : Fin 14 → Fin 14)
    (hσ_mem : ∀ a ∈ T₁, σ a ∈ T₂)
    (hσ_inj : Set.InjOn σ (T₁ : Set (Fin 14)))
    (hσ_miss : ∀ a ∈ T₁, ∀ P ∈ A5, ¬ (a ∈ P ∧ σ a ∈ P))
    (huniq_pair : ∀ P₁ ∈ A5, ∀ P₂ ∈ A5, ∀ a ∈ T₁, ∀ b ∈ T₂,
      a ∈ P₁ → b ∈ P₁ → a ∈ P₂ → b ∈ P₂ → P₁ = P₂)
    (hw_deg : ∀ w ∈ W, (A5.filter (fun P => w ∈ P)).card = 3)
    (hw_cov1 : ∀ w ∈ W, ∀ a ∈ T₁, ∃ P ∈ A5, w ∈ P ∧ a ∈ P)
    (hw_cov2 : ∀ w ∈ W, ∀ b ∈ T₂, ∃ P ∈ A5, w ∈ P ∧ b ∈ P) :
    ∃ w₀ ∈ W, ∃ u₁ ∈ W, ∃ u₂ ∈ W, ∃ u₃ ∈ W,
      w₀ ≠ u₁ ∧ w₀ ≠ u₂ ∧ w₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      (∀ P ∈ A5, ¬ (w₀ ∈ P ∧ u₁ ∈ P)) ∧
      (∀ P ∈ A5, ¬ (w₀ ∈ P ∧ u₂ ∈ P)) ∧
      (∀ P ∈ A5, ¬ (w₀ ∈ P ∧ u₃ ∈ P)) := by
  classical
  -- Unpack `T₁ = {a₁, a₂, a₃}` and `T₂ = {b₁, b₂, b₃}` with `b_r = σ a_r`!
  obtain ⟨a₁, a₂, a₃, h12, h13, h23, hT1eq⟩ := Finset.card_eq_three.mp hT1
  let b₁ := σ a₁; let b₂ := σ a₂; let b₃ := σ a₃
  have ha1 : a₁ ∈ T₁ := by rw [hT1eq]; simp
  have ha2 : a₂ ∈ T₁ := by rw [hT1eq]; simp
  have ha3 : a₃ ∈ T₁ := by rw [hT1eq]; simp
  have hb1 : b₁ ∈ T₂ := hσ_mem a₁ ha1
  have hb2 : b₂ ∈ T₂ := hσ_mem a₂ ha2
  have hb3 : b₃ ∈ T₂ := hσ_mem a₃ ha3
  have hb12 : b₁ ≠ b₂ := fun h => h12 (hσ_inj ha1 ha2 h)
  have hb13 : b₁ ≠ b₃ := fun h => h13 (hσ_inj ha1 ha3 h)
  have hb23 : b₂ ≠ b₃ := fun h => h23 (hσ_inj ha2 ha3 h)
  have hT2eq : T₂ = {b₁, b₂, b₃} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hT2, Finset.card_insert_of_notMem (by simp [hb12, hb13]),
          Finset.card_insert_of_notMem (by simp [hb23]), Finset.card_singleton]
  -- Partition `A5` into the two derangements `Mpos` (`a₁b₂, a₂b₃, a₃b₁`) and `Mneg` (`a₁b₃, a₂b₁, a₃b₂`)!
  let isPos : Finset (Fin 14) → Prop := fun P =>
    (a₁ ∈ P ∧ b₂ ∈ P) ∨ (a₂ ∈ P ∧ b₃ ∈ P) ∨ (a₃ ∈ P ∧ b₁ ∈ P)
  let isNeg : Finset (Fin 14) → Prop := fun P =>
    (a₁ ∈ P ∧ b₃ ∈ P) ∨ (a₂ ∈ P ∧ b₁ ∈ P) ∨ (a₃ ∈ P ∧ b₂ ∈ P)
  let Mpos := A5.filter isPos
  let Mneg := A5.filter isNeg
  -- Helper: every `P ∈ A5` has a unique `a ∈ T₁` and a unique `b ∈ T₂`, and `b ≠ σ a`!
  have hP_pos_or_neg : ∀ P ∈ A5, isPos P ∨ isNeg P := by
    intro P hP
    obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp (hP1 P hP)
    obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp (hP2 P hP)
    have haP : a ∈ P ∧ a ∈ T₁ := Finset.mem_inter.mp (haEq ▸ Finset.mem_singleton_self a)
    have hbP : b ∈ P ∧ b ∈ T₂ := Finset.mem_inter.mp (hbEq ▸ Finset.mem_singleton_self b)
    have ha' : a = a₁ ∨ a = a₂ ∨ a = a₃ := by simpa [hT1eq] using haP.2
    have hb' : b = b₁ ∨ b = b₂ ∨ b = b₃ := by simpa [hT2eq] using hbP.2
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact absurd ⟨haP.1, hbP.1⟩ (hσ_miss _ ha1 P hP)
    · exact Or.inl (Or.inl ⟨haP.1, hbP.1⟩)
    · exact Or.inr (Or.inl ⟨haP.1, hbP.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨haP.1, hbP.1⟩))
    · exact absurd ⟨haP.1, hbP.1⟩ (hσ_miss _ ha2 P hP)
    · exact Or.inl (Or.inr (Or.inl ⟨haP.1, hbP.1⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨haP.1, hbP.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨haP.1, hbP.1⟩))
    · exact absurd ⟨haP.1, hbP.1⟩ (hσ_miss _ ha3 P hP)
  have hP_disj_pn : ∀ P ∈ A5, ¬ (isPos P ∧ isNeg P) := by
    intro P hP ⟨hp, hn⟩
    obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp (hP1 P hP)
    obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp (hP2 P hP)
    have ha_uniq : ∀ x ∈ T₁, x ∈ P → x = a := fun x hx1 hxP =>
      Finset.mem_singleton.mp (haEq ▸ Finset.mem_inter.mpr ⟨hxP, hx1⟩)
    have hb_uniq : ∀ y ∈ T₂, y ∈ P → y = b := fun y hy2 hyP =>
      Finset.mem_singleton.mp (hbEq ▸ Finset.mem_inter.mpr ⟨hyP, hy2⟩)
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hn with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact hb23 ((hb_uniq b₂ hb2 h2).trans (hb_uniq b₃ hb3 g2).symm)
    · exact h12 ((ha_uniq a₁ ha1 h1).trans (ha_uniq a₂ ha2 g1).symm)
    · exact h13 ((ha_uniq a₁ ha1 h1).trans (ha_uniq a₃ ha3 g1).symm)
    · exact h12 ((ha_uniq a₁ ha1 g1).trans (ha_uniq a₂ ha2 h1).symm)
    · exact hb13 ((hb_uniq b₁ hb1 g2).trans (hb_uniq b₃ hb3 h2).symm)
    · exact h23 ((ha_uniq a₂ ha2 h1).trans (ha_uniq a₃ ha3 g1).symm)
    · exact h13 ((ha_uniq a₁ ha1 g1).trans (ha_uniq a₃ ha3 h1).symm)
    · exact h23 ((ha_uniq a₂ ha2 g1).trans (ha_uniq a₃ ha3 h1).symm)
    · exact hb12 ((hb_uniq b₁ hb1 h2).trans (hb_uniq b₂ hb2 g2).symm)
  -- `|Mpos| ≤ 3` and `|Mneg| ≤ 3` (by `huniq_pair`), and `|Mpos| + |Mneg| = |A5| = 6`, so BOTH have card `3`!
  have hMpos_le3 : Mpos.card ≤ 3 := by
    let f : Finset (Fin 14) → Fin 3 := fun P =>
      if a₁ ∈ P ∧ b₂ ∈ P then 0 else if a₂ ∈ P ∧ b₃ ∈ P then 1 else 2
    have hinj : Set.InjOn f (Mpos : Set (Finset (Fin 14))) := by
      intro P₁ h1 P₂ h2 hEq
      have hP1A : P₁ ∈ A5 := (Finset.mem_filter.mp h1).1
      have hP2A : P₂ ∈ A5 := (Finset.mem_filter.mp h2).1
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      dsimp only [f] at hEq
      by_cases c1 : a₁ ∈ P₁ ∧ b₂ ∈ P₁ <;> by_cases c2 : a₁ ∈ P₂ ∧ b₂ ∈ P₂
      · exact huniq_pair P₁ hP1A P₂ hP2A a₁ ha1 b₂ hb2 c1.1 c1.2 c2.1 c2.2
      · simp only [c1, c2, ↓reduceIte] at hEq
        by_cases c3 : a₂ ∈ P₂ ∧ b₃ ∈ P₂ <;> simp [c3] at hEq
      · simp only [c1, c2, ↓reduceIte] at hEq
        by_cases c3 : a₂ ∈ P₁ ∧ b₃ ∈ P₁ <;> simp [c3] at hEq
      · simp only [c1, c2, ↓reduceIte] at hEq
        by_cases c3 : a₂ ∈ P₁ ∧ b₃ ∈ P₁ <;> by_cases c4 : a₂ ∈ P₂ ∧ b₃ ∈ P₂
        · exact huniq_pair P₁ hP1A P₂ hP2A a₂ ha2 b₃ hb3 c3.1 c3.2 c4.1 c4.2
        · simp [c3, c4] at hEq
        · simp [c3, c4] at hEq
        · have h31 : a₃ ∈ P₁ ∧ b₁ ∈ P₁ := by
            rcases hp1 with h | h | h
            · exact absurd h c1
            · exact absurd h c3
            · exact h
          have h32 : a₃ ∈ P₂ ∧ b₁ ∈ P₂ := by
            rcases hp2 with h | h | h
            · exact absurd h c2
            · exact absurd h c4
            · exact h
          exact huniq_pair P₁ hP1A P₂ hP2A a₃ ha3 b₁ hb1 h31.1 h31.2 h32.1 h32.2
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  have hMneg_le3 : Mneg.card ≤ 3 := by
    let f : Finset (Fin 14) → Fin 3 := fun P =>
      if a₁ ∈ P ∧ b₃ ∈ P then 0 else if a₂ ∈ P ∧ b₁ ∈ P then 1 else 2
    have hinj : Set.InjOn f (Mneg : Set (Finset (Fin 14))) := by
      intro P₁ h1 P₂ h2 hEq
      have hP1A : P₁ ∈ A5 := (Finset.mem_filter.mp h1).1
      have hP2A : P₂ ∈ A5 := (Finset.mem_filter.mp h2).1
      have hn1 := (Finset.mem_filter.mp h1).2
      have hn2 := (Finset.mem_filter.mp h2).2
      dsimp only [f] at hEq
      by_cases c1 : a₁ ∈ P₁ ∧ b₃ ∈ P₁ <;> by_cases c2 : a₁ ∈ P₂ ∧ b₃ ∈ P₂
      · exact huniq_pair P₁ hP1A P₂ hP2A a₁ ha1 b₃ hb3 c1.1 c1.2 c2.1 c2.2
      · simp only [c1, c2, ↓reduceIte] at hEq
        by_cases c3 : a₂ ∈ P₂ ∧ b₁ ∈ P₂ <;> simp [c3] at hEq
      · simp only [c1, c2, ↓reduceIte] at hEq
        by_cases c3 : a₂ ∈ P₁ ∧ b₁ ∈ P₁ <;> simp [c3] at hEq
      · simp only [c1, c2, ↓reduceIte] at hEq
        by_cases c3 : a₂ ∈ P₁ ∧ b₁ ∈ P₁ <;> by_cases c4 : a₂ ∈ P₂ ∧ b₁ ∈ P₂
        · exact huniq_pair P₁ hP1A P₂ hP2A a₂ ha2 b₁ hb1 c3.1 c3.2 c4.1 c4.2
        · simp [c3, c4] at hEq
        · simp [c3, c4] at hEq
        · have h31 : a₃ ∈ P₁ ∧ b₂ ∈ P₁ := by
            rcases hn1 with h | h | h
            · exact absurd h c1
            · exact absurd h c3
            · exact h
          have h32 : a₃ ∈ P₂ ∧ b₂ ∈ P₂ := by
            rcases hn2 with h | h | h
            · exact absurd h c2
            · exact absurd h c4
            · exact h
          exact huniq_pair P₁ hP1A P₂ hP2A a₃ ha3 b₂ hb2 h31.1 h31.2 h32.1 h32.2
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  have hMdisj : Disjoint Mpos Mneg := by
    rw [Finset.disjoint_left]; intro P hp hn
    exact hP_disj_pn P (Finset.mem_filter.mp hp).1 ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hn).2⟩
  have hMunion : Mpos ∪ Mneg = A5 := by
    ext P; simp only [Mpos, Mneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => by
      rcases hP_pos_or_neg P h with hp | hn
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hn⟩⟩
  have hMpos_card : Mpos.card = 3 := by
    have := Finset.card_union_of_disjoint hMdisj; rw [hMunion, hA5card] at this; omega
  have hMneg_card : Mneg.card = 3 := by
    have := Finset.card_union_of_disjoint hMdisj; rw [hMunion, hA5card] at this; omega
  -- Key property: every `w ∈ W` has its 3 sets either ALL in `Mpos` or ALL in `Mneg`!
  have hw_pure : ∀ w ∈ W,
      (A5.filter (fun P => w ∈ P) = Mpos) ∨ (A5.filter (fun P => w ∈ P) = Mneg) := by
    intro w hw
    let Aw := A5.filter (fun P => w ∈ P)
    have hAw3 : Aw.card = 3 := hw_deg w hw
    -- Every `a ∈ T₁` is covered by some `P ∈ Aw`, and each `P ∈ Aw` has `|P ∩ T₁| = 1`,
    -- so `Aw` has 1 set containing `a₁`, 1 containing `a₂`, 1 containing `a₃`!
    obtain ⟨P₁, hP1A, hwP1, ha1P1⟩ := hw_cov1 w hw a₁ ha1
    obtain ⟨P₂, hP2A, hwP2, ha2P2⟩ := hw_cov1 w hw a₂ ha2
    obtain ⟨P₃, hP3A, hwP3, ha3P3⟩ := hw_cov1 w hw a₃ ha3
    have hP12 : P₁ ≠ P₂ := by
      intro h; subst h
      have hsub : ({a₁, a₂} : Finset (Fin 14)) ⊆ P₁ ∩ T₁ := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨ha1P1, ha1⟩
        · exact Finset.mem_inter.mpr ⟨ha2P2, ha2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair h12, hP1 P₁ hP1A] at this; omega
    have hP13 : P₁ ≠ P₃ := by
      intro h; subst h
      have hsub : ({a₁, a₃} : Finset (Fin 14)) ⊆ P₁ ∩ T₁ := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨ha1P1, ha1⟩
        · exact Finset.mem_inter.mpr ⟨ha3P3, ha3⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair h13, hP1 P₁ hP1A] at this; omega
    have hP23 : P₂ ≠ P₃ := by
      intro h; subst h
      have hsub : ({a₂, a₃} : Finset (Fin 14)) ⊆ P₂ ∩ T₁ := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨ha2P2, ha2⟩
        · exact Finset.mem_inter.mpr ⟨ha3P3, ha3⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair h23, hP1 P₂ hP2A] at this; omega
    have hAwEq : Aw = {P₁, P₂, P₃} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      · rw [hAw3, Finset.card_insert_of_notMem (by simp [hP12, hP13]),
            Finset.card_insert_of_notMem (by simp [hP23]), Finset.card_singleton]
    -- Also `P₁, P₂, P₃` must cover ALL of `{b₁, b₂, b₃}` (`hw_cov2`), and each `P_r` has `|P_r ∩ T₂| = 1`
    -- and cannot contain `b_r`!
    have hP_no_self : ∀ (r : Fin 3),
        (r = 0 → b₁ ∉ P₁) ∧ (r = 1 → b₂ ∉ P₂) ∧ (r = 2 → b₃ ∉ P₃) := by
      intro r; refine ⟨fun _ hb => hσ_miss a₁ ha1 P₁ hP1A ⟨ha1P1, hb⟩,
        fun _ hb => hσ_miss a₂ ha2 P₂ hP2A ⟨ha2P2, hb⟩,
        fun _ hb => hσ_miss a₃ ha3 P₃ hP3A ⟨ha3P3, hb⟩⟩
    have hb1_not : b₁ ∉ P₁ := (hP_no_self 0).1 rfl
    have hb2_not : b₂ ∉ P₂ := (hP_no_self 1).2.1 rfl
    have hb3_not : b₃ ∉ P₃ := (hP_no_self 2).2.2 rfl
    -- Obtain the unique `T₂`-element of each `P_r`:
    have getB : ∀ P ∈ A5, (b₁ ∈ P ∧ b₂ ∉ P ∧ b₃ ∉ P) ∨ (b₂ ∈ P ∧ b₁ ∉ P ∧ b₃ ∉ P) ∨ (b₃ ∈ P ∧ b₁ ∉ P ∧ b₂ ∉ P) := by
      intro P hP
      obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp (hP2 P hP)
      have hy : y ∈ P ∧ y ∈ T₂ := Finset.mem_inter.mp (hyEq ▸ Finset.mem_singleton_self y)
      have hnot : ∀ z ∈ T₂, z ≠ y → z ∉ P := fun z hzT hne hzP =>
        hne (Finset.mem_singleton.mp (hyEq ▸ Finset.mem_inter.mpr ⟨hzP, hzT⟩))
      have hy3 : y = b₁ ∨ y = b₂ ∨ y = b₃ := by simpa [hT2eq] using hy.2
      rcases hy3 with rfl | rfl | rfl
      · exact Or.inl ⟨hy.1, hnot b₂ hb2 hb12.symm, hnot b₃ hb3 hb13.symm⟩
      · exact Or.inr (Or.inl ⟨hy.1, hnot b₁ hb1 hb12, hnot b₃ hb3 hb23.symm⟩)
      · exact Or.inr (Or.inr ⟨hy.1, hnot b₁ hb1 hb13, hnot b₂ hb2 hb23⟩)
    -- `b₁, b₂, b₃` are each in one of `{P₁, P₂, P₃}`:
    have hcov_in : ∀ b ∈ T₂, b ∈ P₁ ∨ b ∈ P₂ ∨ b ∈ P₃ := by
      intro b hb
      obtain ⟨P, hPA, hwP, hbP⟩ := hw_cov2 w hw b hb
      have hPAw : P ∈ Aw := Finset.mem_filter.mpr ⟨hPA, hwP⟩
      rw [hAwEq] at hPAw; simp only [Finset.mem_insert, Finset.mem_singleton] at hPAw
      rcases hPAw with rfl | rfl | rfl
      · exact Or.inl hbP
      · exact Or.inr (Or.inl hbP)
      · exact Or.inr (Or.inr hbP)
    have hcb1 := hcov_in b₁ hb1
    have hcb2 := hcov_in b₂ hb2
    have hcb3 := hcov_in b₃ hb3
    -- Case split on which `b ∈ {b₂, b₃}` lies in `P₁`:
    rcases getB P₁ hP1A with ⟨h11, _, _⟩ | ⟨h12b, h11n, h13n⟩ | ⟨h13b, h11n, h12n⟩
    · exact absurd h11 hb1_not
    · -- `b₂ ∈ P₁` => `P₁ ∈ Mpos`; forces `b₃ ∈ P₂` (`P₂ ∈ Mpos`) and `b₁ ∈ P₃` (`P₃ ∈ Mpos`)!
      have hP1m : P₁ ∈ Mpos := Finset.mem_filter.mpr ⟨hP1A, Or.inl ⟨ha1P1, h12b⟩⟩
      have hP2m : P₂ ∈ Mpos := by
        rcases getB P₂ hP2A with ⟨h21, _, h23n⟩ | ⟨h22, _, _⟩ | ⟨h23b, _, _⟩
        · exfalso; rcases hcb3 with h | h | h
          · exact h13n h
          · exact h23n h
          · exact hb3_not h
        · exact absurd h22 hb2_not
        · exact Finset.mem_filter.mpr ⟨hP2A, Or.inr (Or.inl ⟨ha2P2, h23b⟩)⟩
      have hP3m : P₃ ∈ Mpos := by
        rcases getB P₃ hP3A with ⟨h31b, _, _⟩ | ⟨h32, h31n, _⟩ | ⟨h33, _, _⟩
        · exact Finset.mem_filter.mpr ⟨hP3A, Or.inr (Or.inr ⟨ha3P3, h31b⟩)⟩
        · exfalso; rcases hcb1 with h | h | h
          · exact h11n h
          · -- `b₁ ∈ P₂` contradicts `P₂ ∈ Mpos` (which has `b₃ ∈ P₂`)!
            have hP2n : P₂ ∈ Mneg := Finset.mem_filter.mpr ⟨hP2A, Or.inr (Or.inl ⟨ha2P2, h⟩)⟩
            exact Finset.disjoint_left.mp hMdisj hP2m hP2n
          · exact h31n h
        · exact absurd h33 hb3_not
      left
      apply Finset.eq_of_subset_of_card_le
      · intro P hP; change P ∈ Aw at hP; rw [hAwEq] at hP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl <;> assumption
      · rw [hMpos_card, hAw3]
    · -- `b₃ ∈ P₁` => `P₁ ∈ Mneg`; forces `b₁ ∈ P₂` (`P₂ ∈ Mneg`) and `b₂ ∈ P₃` (`P₃ ∈ Mneg`)!
      have hP1m : P₁ ∈ Mneg := Finset.mem_filter.mpr ⟨hP1A, Or.inl ⟨ha1P1, h13b⟩⟩
      have hP2m : P₂ ∈ Mneg := by
        rcases getB P₂ hP2A with ⟨h21b, _, _⟩ | ⟨h22, _, _⟩ | ⟨h23, h21n, _⟩
        · exact Finset.mem_filter.mpr ⟨hP2A, Or.inr (Or.inl ⟨ha2P2, h21b⟩)⟩
        · exact absurd h22 hb2_not
        · exfalso; rcases hcb2 with h | h | h
          · exact h12n h
          · exact hb2_not h
          · -- `b₂ ∈ P₃` => `b₁ ∉ P₃`
            rcases getB P₃ hP3A with ⟨h31, h32n, _⟩ | ⟨_, h31n, _⟩ | ⟨h33, _, _⟩
            · exact h32n h
            · rcases hcb1 with g | g | g
              · exact h11n g
              · exact h21n g
              · exact h31n g
            · exact absurd h33 hb3_not
      have hP3m : P₃ ∈ Mneg := by
        rcases getB P₃ hP3A with ⟨h31, h32n, _⟩ | ⟨h32b, _, _⟩ | ⟨h33, _, _⟩
        · exfalso; rcases hcb2 with h | h | h
          · exact h12n h
          · exact hb2_not h
          · exact h32n h
        · exact Finset.mem_filter.mpr ⟨hP3A, Or.inr (Or.inr ⟨ha3P3, h32b⟩)⟩
        · exact absurd h33 hb3_not
      right
      apply Finset.eq_of_subset_of_card_le
      · intro P hP; change P ∈ Aw at hP; rw [hAwEq] at hP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl <;> assumption
      · rw [hMneg_card, hAw3]
  -- Partition `W` into `Wpos` (`Aw = Mpos`) and `Wneg` (`Aw = Mneg`); double-count `∑_{P ∈ Mpos} |P ∩ W| = 9`!
  let Wpos := W.filter (fun w => A5.filter (fun P => w ∈ P) = Mpos)
  let Wneg := W.filter (fun w => A5.filter (fun P => w ∈ P) = Mneg)
  have hMpos_ne_neg : Mpos ≠ Mneg := by
    intro hEq
    have h0 : Mpos.card = 0 := by
      have : Mpos ∩ Mneg = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hMdisj
      rw [← hEq, Finset.inter_self] at this; rw [this]; simp
    omega
  have hW_disj : Disjoint Wpos Wneg := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hMpos_ne_neg ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hW_union : Wpos ∪ Wneg = W := by
    ext w; simp only [Wpos, Wneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => by
      rcases hw_pure w h with hp | hn
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hn⟩⟩
  -- Double count `∑_{P ∈ Mpos} |P ∩ W| = 3 * |Wpos|`!
  have hdc_pos : 9 = 3 * Wpos.card := by
    have h1 : ∑ P ∈ Mpos, (P ∩ W).card = 9 := by
      calc ∑ P ∈ Mpos, (P ∩ W).card = ∑ _P ∈ Mpos, 3 := Finset.sum_congr rfl (fun P hP => hPW P (Finset.mem_filter.mp hP).1)
        _ = Mpos.card * 3 := by simp
        _ = 9 := by rw [hMpos_card]
    have h2 : ∑ P ∈ Mpos, (P ∩ W).card = ∑ w ∈ W, (Mpos.filter (fun P => w ∈ P)).card := by
      have hr : ∀ P ∈ Mpos, (P ∩ W).card = ∑ w ∈ W, if w ∈ P then 1 else 0 := by
        intro P _; rw [← Finset.card_filter]; congr 1; ext w; simp [and_comm]
      rw [Finset.sum_congr rfl hr, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _; rw [Finset.card_filter]
    have h3 : ∑ w ∈ W, (Mpos.filter (fun P => w ∈ P)).card = 3 * Wpos.card := by
      rw [← hW_union, Finset.sum_union hW_disj]
      have hpos_v : ∑ w ∈ Wpos, (Mpos.filter (fun P => w ∈ P)).card = 3 * Wpos.card := by
        have hv : ∀ w ∈ Wpos, (Mpos.filter (fun P => w ∈ P)).card = 3 := by
          intro w hw
          have heq := (Finset.mem_filter.mp hw).2
          have hflt : Mpos.filter (fun P => w ∈ P) = Mpos := by
            ext P; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hPm; rw [← heq] at hPm; exact (Finset.mem_filter.mp hPm).2
          rw [hflt, hMpos_card]
        rw [Finset.sum_congr rfl hv, Finset.sum_const, smul_eq_mul, mul_comm]
      have hneg_v : ∑ w ∈ Wneg, (Mpos.filter (fun P => w ∈ P)).card = 0 := by
        apply Finset.sum_eq_zero; intro w hw
        have heq := (Finset.mem_filter.mp hw).2
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro P hPm hwP
        have hPAw : P ∈ A5.filter (fun Q => w ∈ Q) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hPm).1, hwP⟩
        rw [heq] at hPAw
        exact Finset.disjoint_left.mp hMdisj hPm hPAw
      rw [hpos_v, hneg_v, add_zero]
    omega
  have hWpos3 : Wpos.card = 3 := by omega
  have hWneg3 : Wneg.card = 3 := by
    have := Finset.card_union_of_disjoint hW_disj; rw [hW_union, hW] at this; omega
  obtain ⟨w₀, hw₀p⟩ := Finset.card_pos.mp (by omega : 0 < Wpos.card)
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hWneq⟩ := Finset.card_eq_three.mp hWneg3
  have hw₀W : w₀ ∈ W := (Finset.mem_filter.mp hw₀p).1
  have hu1n : u₁ ∈ Wneg := by rw [hWneq]; simp
  have hu2n : u₂ ∈ Wneg := by rw [hWneq]; simp
  have hu3n : u₃ ∈ Wneg := by rw [hWneq]; simp
  have hno_co : ∀ u ∈ Wneg, ∀ P ∈ A5, ¬ (w₀ ∈ P ∧ u ∈ P) := by
    intro u hun P hPA ⟨hw0P, huP⟩
    have h1 : P ∈ Mpos := (Finset.mem_filter.mp hw₀p).2 ▸ Finset.mem_filter.mpr ⟨hPA, hw0P⟩
    have h2 : P ∈ Mneg := (Finset.mem_filter.mp hun).2 ▸ Finset.mem_filter.mpr ⟨hPA, huP⟩
    exact Finset.disjoint_left.mp hMdisj h1 h2
  have hne_neg : ∀ u ∈ Wneg, w₀ ≠ u := fun u hun hEq =>
    Finset.disjoint_left.mp hW_disj hw₀p (hEq ▸ hun)
  exact ⟨w₀, hw₀W, u₁, (Finset.mem_filter.mp hu1n).1, u₂, (Finset.mem_filter.mp hu2n).1,
    u₃, (Finset.mem_filter.mp hu3n).1,
    hne_neg u₁ hu1n, hne_neg u₂ hu2n, hne_neg u₃ hu3n, hu12, hu13, hu23,
    hno_co u₁ hu1n, hno_co u₂ hu2n, hno_co u₃ hu3n⟩

/-! ### Part 2: Branch B Irreducibility & Unconditional Collapse (`n_1 = 0, p = 0, n_3 ≤ 1`) -/

private lemma s2_eq_90_isolated_card_local (f : BooleanFun 14)
    (hs2 : layerTrueCard f 2 = 90) :
    (Finset.univ.filter (fun k : Fin 14 => defectDeg f k = 0)).card = 12 ∧
    (Finset.univ.filter (fun k : Fin 14 => defectDeg f k ≠ 0)).card = 2 := by
  classical
  -- Reuse `s2_eq_90_exists_isolated_clean_pair` / direct sum of `defectDeg`:
  -- We know `∑ k : Fin 14, defectDeg f k = 2 * (91 - 90) = 2` and `defectDeg f k ≥ 0`!
  -- Wait: let's prove `∑ k, defectDeg f k = 2` directly from `layerTrueCard f 2 = 90`:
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
    rw [Finset.disjoint_left]; intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2; rw [a] at b; cases b
  have hun : L2true ∪ L2false = L2all := by
    ext x; simp only [L2true, L2false, L2all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f x <;> simp
  have hL2false1 : L2false.card = 1 := by
    have := Finset.card_union_of_disjoint hdisj; rw [hun, hL2all91] at this
    change L2true.card = 90 at hs2; omega
  obtain ⟨x₀, hx₀Eq⟩ := Finset.card_eq_one.mp hL2false1
  have hx₀m : x₀ ∈ L2false := hx₀Eq ▸ Finset.mem_singleton_self x₀
  have hx₀c := (Finset.mem_filter.mp hx₀m).2.1
  have hx₀f := (Finset.mem_filter.mp hx₀m).2.2
  obtain ⟨d₁, d₂, hd12, hsupp0⟩ := Finset.card_eq_two.mp hx₀c
  have hx₀fun : x₀ = fun m => decide (m = d₁ ∨ m = d₂) := by
    funext m
    have hiff : m ∈ ({d₁, d₂} : Finset (Fin 14)) ↔ x₀ m = true := by rw [← hsupp0]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiff
    cases hm : x₀ m <;> simp_all
  have hdef_iff : ∀ a b : Fin 14, a ≠ b →
      (f (fun m => decide (m = a ∨ m = b)) = false ↔ (a = d₁ ∧ b = d₂) ∨ (a = d₂ ∧ b = d₁)) := by
    intro a b hab; constructor
    · intro hfab
      let y : Fin 14 → Bool := fun m => decide (m = a ∨ m = b)
      have hy : y ∈ L2false := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hfab⟩
        have hs : Finset.univ.filter (fun m : Fin 14 => y m = true) = {a, b} := by ext m; simp [y]
        rw [hs, Finset.card_pair hab]
      rw [hx₀Eq, Finset.mem_singleton] at hy
      have heqS : ({a, b} : Finset (Fin 14)) = {d₁, d₂} := by
        rw [← hsupp0]; ext m; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and]; rw [← hy]; simp [y]
      have ha : a = d₁ ∨ a = d₂ := by
        have : a ∈ ({d₁, d₂} : Finset (Fin 14)) := heqS ▸ Finset.mem_insert_self a {b}
        simpa using this
      have hb : b = d₁ ∨ b = d₂ := by
        have : b ∈ ({d₁, d₂} : Finset (Fin 14)) := heqS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simpa using this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hab
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · rw [ha, hb, ← hx₀fun]; exact hx₀f
      · rw [ha, hb]
        have : (fun m : Fin 14 => decide (m = d₂ ∨ m = d₁)) = x₀ := by
          rw [hx₀fun]; funext m; simp [or_comm]
        rw [this]; exact hx₀f
  have hdeg_eq : ∀ k : Fin 14, defectDeg f k = if k = d₁ ∨ k = d₂ then 1 else 0 := by
    intro k; unfold defectDeg
    by_cases hk : k = d₁ ∨ k = d₂
    · rw [if_pos hk]
      rcases hk with hk1 | hk2
      · rw [hk1, Finset.sum_eq_single d₂]
        · rw [if_pos ((hdef_iff d₁ d₂ hd12).mpr (Or.inl ⟨rfl, rfl⟩))]
        · intro m hm hne
          have h1 : m ≠ d₁ := (Finset.mem_erase.mp hm).1
          have hnf : f (fun r => decide (r = d₁ ∨ r = m)) ≠ false := by
            intro hf; rcases (hdef_iff d₁ m h1.symm).mp hf with ⟨_, rfl⟩ | ⟨h', _⟩
            · exact hne rfl
            · exact hd12 h'
          rw [if_neg hnf]
        · intro hn; exact absurd (Finset.mem_erase.mpr ⟨hd12.symm, Finset.mem_univ d₂⟩) hn
      · rw [hk2, Finset.sum_eq_single d₁]
        · rw [if_pos ((hdef_iff d₂ d₁ hd12.symm).mpr (Or.inr ⟨rfl, rfl⟩))]
        · intro m hm hne
          have h1 : m ≠ d₂ := (Finset.mem_erase.mp hm).1
          have hnf : f (fun r => decide (r = d₂ ∨ r = m)) ≠ false := by
            intro hf; rcases (hdef_iff d₂ m h1.symm).mp hf with ⟨h', _⟩ | ⟨_, rfl⟩
            · exact hd12 h'.symm
            · exact hne rfl
          rw [if_neg hnf]
        · intro hn; exact absurd (Finset.mem_erase.mpr ⟨hd12, Finset.mem_univ d₁⟩) hn
    · rw [if_neg hk]; apply Finset.sum_eq_zero; intro m hm
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      have hnf : f (fun r => decide (r = k ∨ r = m)) ≠ false := by
        intro hf; rcases (hdef_iff k m hmk.symm).mp hf with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hk (Or.inl rfl)
        · exact hk (Or.inr rfl)
      rw [if_neg hnf]
  have hdef_set : Finset.univ.filter (fun k : Fin 14 => defectDeg f k ≠ 0) = {d₁, d₂} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  have hiso_set : Finset.univ.filter (fun k : Fin 14 => defectDeg f k = 0) = Finset.univ \ {d₁, d₂} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  refine ⟨?_, ?_⟩
  · rw [hiso_set, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hd12]
  · rw [hdef_set, Finset.card_pair hd12]

private lemma pairSlack_comm (f : BooleanFun 14) (i j : Fin 14) :
    pairSlack f i j = pairSlack f j i := by
  unfold pairSlack
  have hflt : subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) =
      subsetsLe5.filter (fun T => j ∈ T ∧ i ∈ T) := by
    ext T; simp only [Finset.mem_filter, and_comm]
  rw [hflt]

/-- Every `T ∈ anom` has `pairSlack` characterization: `pairSlack f i j = 0 ↔ ∀ T ∈ anom, ¬ (i ∈ T ∧ j ∈ T)`. -/
private lemma pairSlack_eq_zero_iff_no_anom (f : BooleanFun 14) (i j : Fin 14) :
    pairSlack f i j = 0 ↔ ∀ T ∈ subsetsLe5.filter (fun T => coeffSlack f T ≠ 0), ¬ (i ∈ T ∧ j ∈ T) := by
  constructor
  · intro h0 T hT ⟨hi, hj⟩
    have hTm : T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, hi, hj⟩
    have hle := Finset.single_le_sum (fun U _ => coeffSlack_nonneg f U) hTm
    have hge2 := coeffSlack_ge_two_of_ne_zero f T (Finset.mem_filter.mp hT).2
    unfold pairSlack at h0; omega
  · intro hall; unfold pairSlack; apply Finset.sum_eq_zero; intro T hT
    by_contra hcs
    have hTm := Finset.mem_filter.mp hT
    exact hall T (Finset.mem_filter.mpr ⟨hTm.1, hcs⟩) hTm.2

/-- **Branch B Anomaly Coverage Irreducibility & Unconditional Collapse (`M4`)**:
Without assuming Full Anomaly Coverage (FAC), in `S_2(f) = 90` Branch B:
1. Every anomaly support `P ∈ anom` (`|anom| = 8`, `r_P = 2`) contains a **Private Isolated Pair**
   `{i, j} ⊆ P ∩ I` (`i ≠ j`, `defectDeg f i = 0`, `defectDeg f j = 0`, `pairSlack f i j = 2`,
   covered only by `P`).
2. Unconditionally: `n_1 = 0` (zero deg-1 anomalies), `p = 0` (zero deg-5 `+2` anomalies),
   `n_3 ≤ 1`, and `(n_3, p, q) ∈ {(0, 0, 8), (1, 0, 7)}`. -/
theorem s2_eq_90_branchB_irreducibility_and_unconditional_bounds_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      layerTrueCard f 2 = 90 →
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        defectDeg f i = 0 → defectDeg f j = 0 → defectDeg f k = 0 →
        ¬ (pairSlack f i j = 0 ∧ pairSlack f i k = 0)) →
      let I : Finset (Fin 14) := Finset.univ.filter (fun k => defectDeg f k = 0)
      let anom : Finset (Finset (Fin 14)) := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
      let n1 : ℕ := (anom.filter (fun T => T.card = 1)).card
      let n3 : ℕ := (anom.filter (fun T => T.card = 3)).card
      let p : ℕ := (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card
      let q : ℕ := (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card
      anom.card = 8 ∧
      (∀ T ∈ anom, coeffSlack f T = 2) ∧
      (∀ P ∈ anom, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ i ∈ P ∧ j ∈ P ∧
        pairSlack f i j = 2 ∧ ∀ T ∈ anom, i ∈ T → j ∈ T → T = P) ∧
      n1 = 0 ∧ p = 0 ∧ n3 ≤ 1 ∧ n3 + q = 8 ∧
      ((n3 = 0 ∧ q = 8) ∨ (n3 = 1 ∧ q = 7)) := by
  classical
  intro f hdeg h0 h1 hsd hs2 hbranchB
  dsimp only
  let I : Finset (Fin 14) := Finset.univ.filter (fun k => defectDeg f k = 0)
  let anom : Finset (Finset (Fin 14)) := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
  have hI12 : I.card = 12 := (s2_eq_90_isolated_card_local f hs2).1
  have hmp := s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies_proof f hdeg h0 h1 hsd hs2
  dsimp only at hmp
  have hB : anom.card = 8 ∧ (∀ T ∈ anom, coeffSlack f T = 2) ∧
      36 ≤ ∑ T ∈ anom, (T ∩ I).card ∧
      2 * (anom.filter (fun T => T.card = 1)).card + (anom.filter (fun T => T.card = 3)).card ≤ 2 := by
    rcases hmp with ⟨i, j, k, hiI, hjI, hkI, hij, hik, hjk, hcij, hcik⟩ | hB'
    · exact absurd ⟨hcij, hcik⟩ (hbranchB i j k hij hik hjk
        (Finset.mem_filter.mp hiI).2 (Finset.mem_filter.mp hjI).2 (Finset.mem_filter.mp hkI).2)
    · exact ⟨hB'.1, hB'.2.1, hB'.2.2.1, hB'.2.2.2.1⟩
  rcases hB with ⟨hanom8, hall_r2, hsum36, _⟩
  -- Every `T ∈ anom` has `T.card ∈ {1, 3, 5}` (odd, since self-dual forces even `z_T = 0`, `coeffSlack = 0`!)
  have hT_odd : ∀ T ∈ anom, T.card = 1 ∨ T.card = 3 ∨ T.card = 5 := by
    intro T hT
    have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    have hcs : coeffSlack f T ≠ 0 := (Finset.mem_filter.mp hT).2
    rcases Nat.even_or_odd T.card with hev | ⟨m, hm⟩
    · exfalso
      have hz0 := zCoeff_eq_zero_of_self_dual_even f hdeg hsd hT5 hev
      apply hcs; unfold coeffSlack; rcases hev with ⟨k, hk⟩
      have : T.card = 0 ∨ T.card = 2 ∨ T.card = 4 := by omega
      rcases this with h | h | h <;> simp [h, hz0]
    · omega
  -- For any `i ∈ I`, at least `10` vertices `j ∈ I.erase i` are covered with `i` by `anom`!
  have hcov_ge10 : ∀ i ∈ I, 10 ≤ ((I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T)).card := by
    intro i hi
    have hcl_le1 : ((I.erase i).filter (fun j => pairSlack f i j = 0)).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hgt
      have hj' := Finset.mem_filter.mp hj
      have hk' := Finset.mem_filter.mp hk
      have hji : j ≠ i := (Finset.mem_erase.mp hj'.1).1
      have hki : k ≠ i := (Finset.mem_erase.mp hk'.1).1
      exact hbranchB i j k hji.symm hki.symm hjk
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_erase.mp hj'.1).2).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hk'.1).2).2 ⟨hj'.2, hk'.2⟩
    have hpart : ((I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T)).card +
        ((I.erase i).filter (fun j => pairSlack f i j = 0)).card = (I.erase i).card := by
      have hcompl : (I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T) =
          (I.erase i).filter (fun j => ¬ pairSlack f i j = 0) := by
        ext j; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, T, hT, hiT, hjT⟩
          exact ⟨hj, fun h0' => (pairSlack_eq_zero_iff_no_anom f i j).mp h0' T hT ⟨hiT, hjT⟩⟩
        · rintro ⟨hj, hne0⟩
          refine ⟨hj, ?_⟩
          by_contra hnone
          apply hne0
          rw [pairSlack_eq_zero_iff_no_anom]
          intro T hT ⟨hiT, hjT⟩; exact hnone ⟨T, hT, hiT, hjT⟩
      rw [hcompl]
      have hdisj : Disjoint ((I.erase i).filter (fun j => ¬ pairSlack f i j = 0))
          ((I.erase i).filter (fun j => pairSlack f i j = 0)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : (I.erase i).filter (fun j => ¬ pairSlack f i j = 0) ∪
          (I.erase i).filter (fun j => pairSlack f i j = 0) = I.erase i := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; by_cases hp : pairSlack f i x = 0
          · exact Or.inr ⟨hx, hp⟩
          · exact Or.inl ⟨hx, hp⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    rw [Finset.card_erase_of_mem hi, hI12] at hpart; omega
  -- Step 1: **Anomaly Coverage Irreducibility** (every `P ∈ anom` has a Private Isolated Pair!)
  have hirred : ∀ P ∈ anom, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ i ∈ P ∧ j ∈ P ∧
      pairSlack f i j = 2 ∧ ∀ T ∈ anom, i ∈ T → j ∈ T → T = P := by
    intro P hP
    by_contra hno
    push_neg at hno
    -- If `P` has no private isolated pair, then EVERY isolated pair covered by `anom` is STILL covered by `anom.erase P`!
    have hcov_er : ∀ i ∈ I, 10 ≤ ((I.erase i).filter (fun j => ∃ T ∈ anom.erase P, i ∈ T ∧ j ∈ T)).card := by
      intro i hi
      refine le_trans (hcov_ge10 i hi) (Finset.card_le_card ?_)
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjer, ⟨T, hTA, hiT, hjT⟩⟩
      refine Finset.mem_filter.mpr ⟨hjer, ?_⟩
      by_cases hTP : T = P
      · subst hTP
        have hjI : j ∈ I := (Finset.mem_erase.mp hjer).2
        have hji : j ≠ i := (Finset.mem_erase.mp hjer).1
        -- Since `pairSlack f i j` would equal `2` if `P` were unique, `hno` gives another `T' ∈ anom`!
        have hex : ∃ T' ∈ anom, i ∈ T' ∧ j ∈ T' ∧ T' ≠ T := by
          by_contra hnone; push_neg at hnone
          have hps2 : pairSlack f i j = 2 := by
            unfold pairSlack
            rw [Finset.sum_eq_single T]
            · exact hall_r2 T hP
            · intro U hU hne; by_contra hcs
              have hUA : U ∈ anom := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).1, hcs⟩
              exact hne (hnone U hUA (Finset.mem_filter.mp hU).2.1 (Finset.mem_filter.mp hU).2.2)
            · intro hn; exact absurd (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP).1, hiT, hjT⟩) hn
          obtain ⟨T', hT'A, hiT', hjT', hne⟩ := hno i hi j hjI hji.symm hiT hjT hps2
          exact hne (hnone T' hT'A hiT' hjT')
        obtain ⟨T', hT'A, hiT', hjT', hne⟩ := hex
        exact ⟨T', Finset.mem_erase.mpr ⟨hne, hT'A⟩, hiT', hjT'⟩
      · exact ⟨T, Finset.mem_erase.mpr ⟨hTP, hTA⟩, hiT, hjT⟩
    -- Each `i ∈ I` must lie in `≥ 3` sets of `anom.erase P` (since each set covers `≤ 4` partners)!
    have hdeg_er : ∀ i ∈ I, 3 ≤ ((anom.erase P).filter (fun T => i ∈ T)).card := by
      intro i hi
      have hsub : (I.erase i).filter (fun j => ∃ T ∈ anom.erase P, i ∈ T ∧ j ∈ T) ⊆
          ((anom.erase P).filter (fun T => i ∈ T)).biUnion (fun T => T.erase i) := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjer, T, hTer, hiT, hjT⟩
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hTer, hiT⟩,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjer).1, hjT⟩⟩
      have hcard_le := le_trans (hcov_er i hi) (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
      have hbound : ∑ T ∈ (anom.erase P).filter (fun T => i ∈ T), (T.erase i).card ≤
          ∑ _T ∈ (anom.erase P).filter (fun T => i ∈ T), 4 := by
        apply Finset.sum_le_sum; intro T hT
        have hTm := Finset.mem_filter.mp hT
        have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hTm.1).2).1).2
        rw [Finset.card_erase_of_mem hTm.2]; omega
      rw [Finset.sum_const, smul_eq_mul] at hbound; omega
    -- Double count: `36 ≤ ∑_{i ∈ I} deg_{anom.erase P}(i) = ∑_{T ∈ anom.erase P} |T ∩ I| ≤ 7 * 5 = 35`!
    have h36 : 36 ≤ ∑ T ∈ anom.erase P, (T ∩ I).card := by
      have h1 : 36 ≤ ∑ i ∈ I, ((anom.erase P).filter (fun T => i ∈ T)).card := by
        calc 36 = I.card * 3 := by rw [hI12]
          _ = ∑ _i ∈ I, 3 := by simp
          _ ≤ ∑ i ∈ I, ((anom.erase P).filter (fun T => i ∈ T)).card := Finset.sum_le_sum hdeg_er
      have h2 : ∑ i ∈ I, ((anom.erase P).filter (fun T => i ∈ T)).card =
          ∑ T ∈ anom.erase P, (T ∩ I).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _
        have hflt : I.filter (fun i => i ∈ T) = T ∩ I := by
          ext i; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
        rw [← Finset.card_filter, hflt]
      omega
    have h35 : ∑ T ∈ anom.erase P, (T ∩ I).card ≤ 35 := by
      calc ∑ T ∈ anom.erase P, (T ∩ I).card
          ≤ ∑ _T ∈ anom.erase P, 5 := Finset.sum_le_sum (fun T hT =>
              le_trans (Finset.card_le_card Finset.inter_subset_left)
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hT).2).1).2)
        _ = (anom.erase P).card * 5 := by simp
        _ = 35 := by rw [Finset.card_erase_of_mem hP, hanom8]
    omega
  -- Step 2: Unconditional `n_1 = 0`!
  have hn1_zero : (anom.filter (fun T => T.card = 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP hP1
    obtain ⟨i, _, j, _, hij, hiP, hjP, _, _⟩ := hirred P hP
    have hsub : ({i, j} : Finset (Fin 14)) ⊆ P := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rw [Finset.card_pair hij, hP1] at this; omega
  -- Step 3: Unconditional `p = 0` (via `isolated_r2_pair_no_deg5_pos2_anomaly_proof`)!
  have hp_zero : (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP ⟨hP5, hz2⟩
    obtain ⟨i, hiI, j, hjI, hij, hiP, hjP, hps2, _⟩ := hirred P hP
    exact isolated_r2_pair_no_deg5_pos2_anomaly_proof f hdeg h0 h1 hsd hij
      (Finset.mem_filter.mp hiI).2 (Finset.mem_filter.mp hjI).2 hps2 P hP5 hiP hjP hz2
  -- Every `T ∈ anom` with `T.card = 5` has `zCoeff f T = -1` (since `r_T = 2` ⇒ `z_T ∈ {-1, 2}`, and `p = 0`)!
  have h5_neg1 : ∀ T ∈ anom, T.card = 5 → zCoeff f T = -1 := by
    intro T hT hT5
    have hr2 := hall_r2 T hT
    simp [coeffSlack, hT5] at hr2
    have hz_or : zCoeff f T = -1 ∨ zCoeff f T = 2 := by
      have : (zCoeff f T + 1) * (zCoeff f T - 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
    rcases hz_or with hm1 | h2
    · exact hm1
    · exfalso
      have hm : T ∈ anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2) :=
        Finset.mem_filter.mpr ⟨hT, hT5, h2⟩
      rw [Finset.card_eq_zero] at hp_zero; rw [hp_zero] at hm; exact Finset.notMem_empty T hm
  have hn3_add_q : (anom.filter (fun T => T.card = 3)).card +
      (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card = 8 := by
    have hdisj : Disjoint (anom.filter (fun T => T.card = 3))
        (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2.1; omega
    have hun : anom.filter (fun T => T.card = 3) ∪
        anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1) = anom := by
      ext T; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hT; rcases hT_odd T hT with h1' | h3' | h5'
        · exfalso; have hm : T ∈ anom.filter (fun T => T.card = 1) := Finset.mem_filter.mpr ⟨hT, h1'⟩
          rw [Finset.card_eq_zero] at hn1_zero; rw [hn1_zero] at hm; exact Finset.notMem_empty T hm
        · exact Or.inl ⟨hT, h3'⟩
        · exact Or.inr ⟨hT, h5', h5_neg1 T hT h5'⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun, hanom8]
  -- Step 4: Unconditional `n_3 ≤ 1` (via `c6_derangement_three_uncovered_partners`)!
  have hn3_le1 : (anom.filter (fun T => T.card = 3)).card ≤ 1 := by
    by_contra hgt; push_neg at hgt
    -- Already `n_3 ≤ 2` from `2*n_1 + n_3 ≤ 2`, so `n_3 = 2` and `q = 6`!
    have hn3_le2 : (anom.filter (fun T => T.card = 3)).card ≤ 2 := by
      have hsum_le : ∑ T ∈ anom, (T ∩ I).card ≤ 3 * (anom.filter (fun T => T.card = 3)).card +
          5 * (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card := by
        have hdisj : Disjoint (anom.filter (fun T => T.card = 3))
            (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)) := by
          rw [Finset.disjoint_left]; intro T h1 h2
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2.1; omega
        have hun : anom.filter (fun T => T.card = 3) ∪
            anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1) = anom := by
          ext T; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hT; rcases hT_odd T hT with h1' | h3' | h5'
            · exfalso; have hm : T ∈ anom.filter (fun T => T.card = 1) := Finset.mem_filter.mpr ⟨hT, h1'⟩
              rw [Finset.card_eq_zero] at hn1_zero; rw [hn1_zero] at hm; exact Finset.notMem_empty T hm
            · exact Or.inl ⟨hT, h3'⟩
            · exact Or.inr ⟨hT, h5', h5_neg1 T hT h5'⟩
        have hsum_split : ∑ T ∈ anom, (T ∩ I).card =
            (∑ T ∈ anom.filter (fun T => T.card = 3), (T ∩ I).card) +
            (∑ T ∈ anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1), (T ∩ I).card) := by
          conv_lhs => rw [← hun]
          exact Finset.sum_union hdisj
        have s1 : ∑ T ∈ anom.filter (fun T => T.card = 3), (T ∩ I).card ≤
            3 * (anom.filter (fun T => T.card = 3)).card := by
          calc ∑ T ∈ anom.filter (fun T => T.card = 3), (T ∩ I).card
              ≤ ∑ _T ∈ anom.filter (fun T => T.card = 3), 3 := Finset.sum_le_sum (fun T hT => by
                  rw [← (Finset.mem_filter.mp hT).2]; exact Finset.card_le_card Finset.inter_subset_left)
            _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ T ∈ anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1), (T ∩ I).card ≤
            5 * (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card := by
          calc ∑ T ∈ anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1), (T ∩ I).card
              ≤ ∑ _T ∈ anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1), 5 := Finset.sum_le_sum (fun T hT => by
                  rw [← (Finset.mem_filter.mp hT).2.1]; exact Finset.card_le_card Finset.inter_subset_left)
            _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      omega
    have hn3_eq2 : (anom.filter (fun T => T.card = 3)).card = 2 := by omega
    let A3 := anom.filter (fun T => T.card = 3)
    let A5 := anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)
    have hA5card : A5.card = 6 := by dsimp [A5]; omega
    obtain ⟨T₁, T₂, hT12, hA3eq⟩ := Finset.card_eq_two.mp hn3_eq2
    change A3 = {T₁, T₂} at hA3eq
    have hT1m : T₁ ∈ A3 := hA3eq ▸ Finset.mem_insert_self T₁ {T₂}
    have hT2m : T₂ ∈ A3 := hA3eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂)
    have hT1A : T₁ ∈ anom := (Finset.mem_filter.mp hT1m).1
    have hT2A : T₂ ∈ anom := (Finset.mem_filter.mp hT2m).1
    have hT1c : T₁.card = 3 := (Finset.mem_filter.mp hT1m).2
    have hT2c : T₂.card = 3 := (Finset.mem_filter.mp hT2m).2
    have hAdisj : Disjoint A3 A5 := by
      rw [Finset.disjoint_left]; intro T h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2.1; omega
    have hAun : A3 ∪ A5 = anom := by
      ext T; simp only [A3, A5, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hT; rcases hT_odd T hT with h1' | h3' | h5'
        · exfalso; have hm : T ∈ anom.filter (fun T => T.card = 1) := Finset.mem_filter.mpr ⟨hT, h1'⟩
          rw [Finset.card_eq_zero] at hn1_zero; rw [hn1_zero] at hm; exact Finset.notMem_empty T hm
        · exact Or.inl ⟨hT, h3'⟩
        · exact Or.inr ⟨hT, h5', h5_neg1 T hT h5'⟩
    -- Total size `∑_{T ∈ anom} |T| = 36`, forcing EVERY `T ∈ anom` to satisfy `T ⊆ I` and EVERY `i ∈ I` to have `deg = 3`!
    have hsum_card : ∑ T ∈ anom, T.card = 36 := by
      rw [← hAun, Finset.sum_union hAdisj]
      have s1 : ∑ T ∈ A3, T.card = 6 := by
        rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2), Finset.sum_const, smul_eq_mul, hn3_eq2]
      have s2 : ∑ T ∈ A5, T.card = 30 := by
        rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2.1), Finset.sum_const, smul_eq_mul, hA5card]
      omega
    have hsum_eq36 : ∑ T ∈ anom, (T ∩ I).card = 36 := by
      have hle : ∑ T ∈ anom, (T ∩ I).card ≤ ∑ T ∈ anom, T.card :=
        Finset.sum_le_sum (fun T _ => Finset.card_le_card Finset.inter_subset_left)
      omega
    have hall_sub_I : ∀ T ∈ anom, T ⊆ I := by
      intro T hT
      have heq : (T ∩ I).card = T.card := by
        by_contra hne
        have hlt : (T ∩ I).card < T.card := lt_of_le_of_ne (Finset.card_le_card Finset.inter_subset_left) hne
        have hlt_sum : ∑ U ∈ anom, (U ∩ I).card < ∑ U ∈ anom, U.card :=
          Finset.sum_lt_sum (fun U _ => Finset.card_le_card Finset.inter_subset_left) ⟨T, hT, hlt⟩
        omega
      have hTIeq : T ∩ I = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq heq.symm)
      rw [← hTIeq]; exact Finset.inter_subset_right
    have hdeg_ge3 : ∀ i ∈ I, 3 ≤ (anom.filter (fun T => i ∈ T)).card := by
      intro i hi
      have hsub : (I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T) ⊆
          (anom.filter (fun T => i ∈ T)).biUnion (fun T => T.erase i) := by
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjer, T, hTA, hiT, hjT⟩
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hTA, hiT⟩,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjer).1, hjT⟩⟩
      have hle := le_trans (hcov_ge10 i hi) (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
      have hb : ∑ T ∈ anom.filter (fun T => i ∈ T), (T.erase i).card ≤
          ∑ _T ∈ anom.filter (fun T => i ∈ T), 4 := Finset.sum_le_sum (fun T hT => by
            have hm := Finset.mem_filter.mp hT
            have h5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm.1).1).2
            rw [Finset.card_erase_of_mem hm.2]; omega)
      rw [Finset.sum_const, smul_eq_mul] at hb; omega
    have hdeg_eq3 : ∀ i ∈ I, (anom.filter (fun T => i ∈ T)).card = 3 := by
      have hdc : ∑ i ∈ I, (anom.filter (fun T => i ∈ T)).card = 36 := by
        rw [← hsum_eq36]
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _
        have hflt : I.filter (fun i => i ∈ T) = T ∩ I := by
          ext i; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
        rw [← Finset.card_filter, hflt]
      intro i hi; by_contra hne
      have hgt : 3 < (anom.filter (fun T => i ∈ T)).card := lt_of_le_of_ne (hdeg_ge3 i hi) (Ne.symm hne)
      have hlt : 36 < ∑ j ∈ I, (anom.filter (fun T => j ∈ T)).card := by
        calc 36 = ∑ _j ∈ I, 3 := by rw [Finset.sum_const, smul_eq_mul, hI12]
          _ < ∑ j ∈ I, (anom.filter (fun T => j ∈ T)).card := Finset.sum_lt_sum hdeg_ge3 ⟨i, hi, hgt⟩
      omega
    -- `T₁` and `T₂` must be disjoint!
    have hD12 : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxI : x ∈ I := hall_sub_I T₁ hT1A hx1
      have hsub : (I.erase x).filter (fun j => ∃ T ∈ anom, x ∈ T ∧ j ∈ T) ⊆
          (anom.filter (fun T => x ∈ T)).biUnion (fun T => T.erase x) := by
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjer, T, hTA, hxT, hjT⟩
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hTA, hxT⟩,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjer).1, hjT⟩⟩
      have hle := le_trans (hcov_ge10 x hxI) (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
      let Sx := anom.filter (fun T => x ∈ T)
      have hT1Sx : T₁ ∈ Sx := Finset.mem_filter.mpr ⟨hT1A, hx1⟩
      have hT2Sx : T₂ ∈ Sx := Finset.mem_filter.mpr ⟨hT2A, hx2⟩
      have hSx3 : Sx.card = 3 := hdeg_eq3 x hxI
      have hrem1 : ((Sx.erase T₁).erase T₂).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hT12.symm, hT2Sx⟩),
            Finset.card_erase_of_mem hT1Sx, hSx3]
      obtain ⟨P, hPEq⟩ := Finset.card_eq_one.mp hrem1
      have hPSx : P ∈ Sx := (Finset.mem_erase.mp (Finset.mem_erase.mp (hPEq ▸ Finset.mem_singleton_self P)).2).2
      have hPne1 : P ≠ T₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (hPEq ▸ Finset.mem_singleton_self P)).2).1
      have hPne2 : P ≠ T₂ := (Finset.mem_erase.mp (hPEq ▸ Finset.mem_singleton_self P)).1
      have hSxEq : Sx = {T₁, T₂, P} := by
        ext Q; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
        · intro hQ; by_cases h1 : Q = T₁
          · exact Or.inl h1
          · by_cases h2 : Q = T₂
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp (hPEq ▸ Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hQ⟩⟩)))
        · rintro (rfl | rfl | rfl) <;> assumption
      have hsum8 : ∑ T ∈ Sx, (T.erase x).card ≤ 8 := by
        rw [hSxEq, Finset.sum_insert (by simp [hT12, hPne1.symm]),
            Finset.sum_insert (by simp [hPne2.symm]), Finset.sum_singleton]
        have hP5 : P.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hPSx).1).1).2
        rw [Finset.card_erase_of_mem hx1, Finset.card_erase_of_mem hx2,
            Finset.card_erase_of_mem (Finset.mem_filter.mp hPSx).2, hT1c, hT2c]
        omega
      change ∑ T ∈ anom.filter (fun T => x ∈ T), (T.erase x).card ≤ 8 at hsum8
      omega
    -- For every `x ∈ T₁ ∪ T₂`, `x` lies in 1 of `{T₁, T₂}` and 2 sets of `A5`, whose `erase x` sets are
    -- PAIRWISE DISJOINT and cover EXACTLY 10 vertices of `I.erase x`, leaving a UNIQUE clean-pair partner!
    have hx_tight : ∀ x ∈ T₁ ∪ T₂,
        let Sx := anom.filter (fun T => x ∈ T)
        (∀ U ∈ Sx, ∀ V ∈ Sx, U ≠ V → Disjoint (U.erase x) (V.erase x)) ∧
        (A5.filter (fun P => x ∈ P)).card = 2 ∧
        ((I.erase x).filter (fun j => ∃ T ∈ anom, x ∈ T ∧ j ∈ T)).card = 10 := by
      intro x hxU
      have hxI : x ∈ I := by
        rcases Finset.mem_union.mp hxU with h1 | h2
        · exact hall_sub_I T₁ hT1A h1
        · exact hall_sub_I T₂ hT2A h2
      have hSx3 : (anom.filter (fun T => x ∈ T)).card = 3 := hdeg_eq3 x hxI
      have hA3x : (A3.filter (fun T => x ∈ T)).card = 1 := by
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · have hx2n : x ∉ T₂ := Finset.disjoint_left.mp hD12 hx1
          have hflt : A3.filter (fun T => x ∈ T) = {T₁} := by
            ext T; simp only [hA3eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hxT⟩
              · rfl
              · exact absurd hxT hx2n
            · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
          rw [hflt, Finset.card_singleton]
        · have hx1n : x ∉ T₁ := Finset.disjoint_right.mp hD12 hx2
          have hflt : A3.filter (fun T => x ∈ T) = {T₂} := by
            ext T; simp only [hA3eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hxT⟩
              · exact absurd hxT hx1n
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hx2⟩
          rw [hflt, Finset.card_singleton]
      have hA5x : (A5.filter (fun T => x ∈ T)).card = 2 := by
        have hdisj' : Disjoint (A3.filter (fun T => x ∈ T)) (A5.filter (fun T => x ∈ T)) :=
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAdisj
        have hun' : A3.filter (fun T => x ∈ T) ∪ A5.filter (fun T => x ∈ T) = anom.filter (fun T => x ∈ T) := by
          rw [← Finset.filter_union, hAun]
        have := Finset.card_union_of_disjoint hdisj'; rw [hun', hSx3, hA3x] at this; omega
      have hsum10 : ∑ T ∈ anom.filter (fun T => x ∈ T), (T.erase x).card = 10 := by
        have hdisj' : Disjoint (A3.filter (fun T => x ∈ T)) (A5.filter (fun T => x ∈ T)) :=
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAdisj
        have hun' : A3.filter (fun T => x ∈ T) ∪ A5.filter (fun T => x ∈ T) = anom.filter (fun T => x ∈ T) := by
          rw [← Finset.filter_union, hAun]
        rw [← hun', Finset.sum_union hdisj']
        have s3 : ∑ T ∈ A3.filter (fun T => x ∈ T), (T.erase x).card = 2 := by
          have hv : ∀ T ∈ A3.filter (fun T => x ∈ T), (T.erase x).card = 2 := by
            intro T hT; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hT).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2]
          rw [Finset.sum_congr rfl hv, Finset.sum_const, smul_eq_mul, hA3x]
        have s5 : ∑ T ∈ A5.filter (fun T => x ∈ T), (T.erase x).card = 8 := by
          have hv : ∀ T ∈ A5.filter (fun T => x ∈ T), (T.erase x).card = 4 := by
            intro T hT; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hT).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2.1]
          rw [Finset.sum_congr rfl hv, Finset.sum_const, smul_eq_mul, hA5x]
        omega
      have hbi_eq : (I.erase x).filter (fun j => ∃ T ∈ anom, x ∈ T ∧ j ∈ T) =
          (anom.filter (fun T => x ∈ T)).biUnion (fun T => T.erase x) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨hji, _⟩, T, hTA, hxT, hjT⟩; exact ⟨T, ⟨hTA, hxT⟩, hji, hjT⟩
        · rintro ⟨T, ⟨hTA, hxT⟩, hji, hjT⟩; exact ⟨⟨hji, hall_sub_I T hTA hjT⟩, T, hTA, hxT, hjT⟩
      have hge10 := hcov_ge10 x hxI
      have hbi_le := Finset.card_biUnion_le (s := anom.filter (fun T => x ∈ T)) (t := fun T => T.erase x)
      rw [← hbi_eq, hsum10] at hbi_le
      have hbi10 : ((anom.filter (fun T => x ∈ T)).biUnion (fun T => T.erase x)).card = 10 := by
        rw [← hbi_eq]; omega
      refine ⟨?_, hA5x, by omega⟩
      intro U hU V hV hUV
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨y, hyU, hyV⟩ := hnd
      -- Strict inequality in `card_biUnion_le` when `U.erase x` and `V.erase x` share `y`!
      have hsub1 : (anom.filter (fun T => x ∈ T)).biUnion (fun T => T.erase x) =
          (U.erase x) ∪ ((anom.filter (fun T => x ∈ T)).erase U).biUnion (fun T => T.erase x) := by
        conv_lhs => rw [← Finset.insert_erase hU]
        rw [Finset.biUnion_insert]
      have hy_in2 : y ∈ ((anom.filter (fun T => x ∈ T)).erase U).biUnion (fun T => T.erase x) :=
        Finset.mem_biUnion.mpr ⟨V, Finset.mem_erase.mpr ⟨hUV.symm, hV⟩, hyV⟩
      have hinter_pos : 0 < ((U.erase x) ∩ ((anom.filter (fun T => x ∈ T)).erase U).biUnion (fun T => T.erase x)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyU, hy_in2⟩⟩
      have hcu := Finset.card_union_add_card_inter (U.erase x)
        (((anom.filter (fun T => x ∈ T)).erase U).biUnion (fun T => T.erase x))
      rw [← hsub1] at hcu
      have hle2 := Finset.card_biUnion_le (s := (anom.filter (fun T => x ∈ T)).erase U) (t := fun T => T.erase x)
      have hsum_er := Finset.add_sum_erase (anom.filter (fun T => x ∈ T)) (fun T => (T.erase x).card) hU
      omega
    -- Deduce `|P ∩ T₁| = 1`, `|P ∩ T₂| = 1`, `|P ∩ W| = 3` for all `P ∈ A5`, and clean-pair bijection `σ : T₁ → T₂`!
    have hP_inter_le1 : ∀ P ∈ A5, (P ∩ T₁).card ≤ 1 ∧ (P ∩ T₂).card ≤ 1 := by
      intro P hP; constructor
      · by_contra hgt; push_neg at hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
        have hx1 := (Finset.mem_inter.mp hx).2; have hy1 := (Finset.mem_inter.mp hy).2
        have hxP := (Finset.mem_inter.mp hx).1; have hyP := (Finset.mem_inter.mp hy).1
        have hPA : P ∈ anom := (Finset.mem_filter.mp hP).1
        have hPne : P ≠ T₁ := fun h => by have := (Finset.mem_filter.mp hP).2.1; rw [h, hT1c] at this; omega
        have hdj := (hx_tight x (Finset.mem_union_left _ hx1)).1 P
          (Finset.mem_filter.mpr ⟨hPA, hxP⟩) T₁ (Finset.mem_filter.mpr ⟨hT1A, hx1⟩) hPne
        exact Finset.disjoint_left.mp hdj (Finset.mem_erase.mpr ⟨hxy.symm, hyP⟩) (Finset.mem_erase.mpr ⟨hxy.symm, hy1⟩)
      · by_contra hgt; push_neg at hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
        have hx2 := (Finset.mem_inter.mp hx).2; have hy2 := (Finset.mem_inter.mp hy).2
        have hxP := (Finset.mem_inter.mp hx).1; have hyP := (Finset.mem_inter.mp hy).1
        have hPA : P ∈ anom := (Finset.mem_filter.mp hP).1
        have hPne : P ≠ T₂ := fun h => by have := (Finset.mem_filter.mp hP).2.1; rw [h, hT2c] at this; omega
        have hdj := (hx_tight x (Finset.mem_union_right _ hx2)).1 P
          (Finset.mem_filter.mpr ⟨hPA, hxP⟩) T₂ (Finset.mem_filter.mpr ⟨hT2A, hx2⟩) hPne
        exact Finset.disjoint_left.mp hdj (Finset.mem_erase.mpr ⟨hxy.symm, hyP⟩) (Finset.mem_erase.mpr ⟨hxy.symm, hy2⟩)
    have hP1 : ∀ P ∈ A5, (P ∩ T₁).card = 1 := by
      have hdc : ∑ P ∈ A5, (P ∩ T₁).card = 6 := by
        have h1 : ∑ P ∈ A5, (P ∩ T₁).card = ∑ x ∈ T₁, (A5.filter (fun P => x ∈ P)).card := by
          have hr : ∀ P ∈ A5, (P ∩ T₁).card = ∑ x ∈ T₁, if x ∈ P then 1 else 0 := by
            intro P _
            have hflt : T₁.filter (fun x => x ∈ P) = P ∩ T₁ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
            rw [← Finset.card_filter, hflt]
          rw [Finset.sum_congr rfl hr, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _; rw [Finset.card_filter]
        rw [h1, Finset.sum_congr rfl (fun x hx => (hx_tight x (Finset.mem_union_left _ hx)).2.1),
            Finset.sum_const, smul_eq_mul, hT1c]
      intro P hP; by_contra hne
      have hlt : (P ∩ T₁).card < 1 := lt_of_le_of_ne (hP_inter_le1 P hP).1 hne
      have hls : ∑ Q ∈ A5, (Q ∩ T₁).card < ∑ _Q ∈ A5, 1 :=
        Finset.sum_lt_sum (fun Q hQ => (hP_inter_le1 Q hQ).1) ⟨P, hP, hlt⟩
      rw [Finset.sum_const, smul_eq_mul, hA5card] at hls; omega
    have hP2 : ∀ P ∈ A5, (P ∩ T₂).card = 1 := by
      have hdc : ∑ P ∈ A5, (P ∩ T₂).card = 6 := by
        have h1 : ∑ P ∈ A5, (P ∩ T₂).card = ∑ x ∈ T₂, (A5.filter (fun P => x ∈ P)).card := by
          have hr : ∀ P ∈ A5, (P ∩ T₂).card = ∑ x ∈ T₂, if x ∈ P then 1 else 0 := by
            intro P _
            have hflt : T₂.filter (fun x => x ∈ P) = P ∩ T₂ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
            rw [← Finset.card_filter, hflt]
          rw [Finset.sum_congr rfl hr, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _; rw [Finset.card_filter]
        rw [h1, Finset.sum_congr rfl (fun x hx => (hx_tight x (Finset.mem_union_right _ hx)).2.1),
            Finset.sum_const, smul_eq_mul, hT2c]
      intro P hP; by_contra hne
      have hlt : (P ∩ T₂).card < 1 := lt_of_le_of_ne (hP_inter_le1 P hP).2 hne
      have hls : ∑ Q ∈ A5, (Q ∩ T₂).card < ∑ _Q ∈ A5, 1 :=
        Finset.sum_lt_sum (fun Q hQ => (hP_inter_le1 Q hQ).2) ⟨P, hP, hlt⟩
      rw [Finset.sum_const, smul_eq_mul, hA5card] at hls; omega
    let W := I \ (T₁ ∪ T₂)
    have hUsubI : T₁ ∪ T₂ ⊆ I := Finset.union_subset (hall_sub_I T₁ hT1A) (hall_sub_I T₂ hT2A)
    have hW6 : W.card = 6 := by
      rw [Finset.card_sdiff_of_subset hUsubI, hI12, Finset.card_union_of_disjoint hD12, hT1c, hT2c]
    have hD1W : Disjoint T₁ W := Finset.disjoint_left.mpr (fun x hx1 hxW =>
      (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ hx1))
    have hD2W : Disjoint T₂ W := Finset.disjoint_left.mpr (fun x hx2 hxW =>
      (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right _ hx2))
    have hPW3 : ∀ P ∈ A5, (P ∩ W).card = 3 := by
      intro P hP
      have hPI : P ⊆ I := hall_sub_I P (Finset.mem_filter.mp hP).1
      have hsplit : (P ∩ T₁) ∪ (P ∩ T₂) ∪ (P ∩ W) = P := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, W, Finset.mem_sdiff]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hxP
          by_cases h1 : x ∈ T₁
          · exact Or.inl (Or.inl ⟨hxP, h1⟩)
          · by_cases h2 : x ∈ T₂
            · exact Or.inl (Or.inr ⟨hxP, h2⟩)
            · exact Or.inr ⟨hxP, hPI hxP, by simp [h1, h2]⟩
      have hd12 : Disjoint (P ∩ T₁) (P ∩ T₂) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hD12
      have hd12W : Disjoint ((P ∩ T₁) ∪ (P ∩ T₂)) (P ∩ W) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hD1W,
               Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hD2W⟩
      have hc := Finset.card_union_of_disjoint hd12W
      rw [hsplit, Finset.card_union_of_disjoint hd12, hP1 P hP, hP2 P hP, (Finset.mem_filter.mp hP).2.1] at hc
      omega
    -- Every `a ∈ T₁` misses a UNIQUE `b ∈ T₂` (`pairSlack f a b = 0`)!
    have hex_miss : ∀ a ∈ T₁, ∃ b ∈ T₂, pairSlack f a b = 0 := by
      intro a ha1
      -- `a` lies in 2 sets of `A5`, each intersecting `T₂` in 1 element, so they cover ≤ 2 elements of `T₂` (size 3)!
      let covT2 := (A5.filter (fun P => a ∈ P)).biUnion (fun P => P ∩ T₂)
      have hcov_le2 : covT2.card ≤ 2 := by
        calc covT2.card ≤ ∑ P ∈ A5.filter (fun P => a ∈ P), (P ∩ T₂).card := Finset.card_biUnion_le
          _ = ∑ _P ∈ A5.filter (fun P => a ∈ P), 1 := Finset.sum_congr rfl (fun P hP => hP2 P (Finset.mem_filter.mp hP).1)
          _ = (A5.filter (fun P => a ∈ P)).card := by simp
          _ = 2 := (hx_tight a (Finset.mem_union_left _ ha1)).2.1
      have hsdiff_ne : (T₂ \ covT2).Nonempty := by
        rw [← Finset.card_pos]
        have hle := Finset.card_sdiff_add_card_inter T₂ covT2
        have hi : (T₂ ∩ covT2).card ≤ covT2.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨b, hb⟩ := hsdiff_ne
      rcases Finset.mem_sdiff.mp hb with ⟨hb2, hbnot⟩
      refine ⟨b, hb2, (pairSlack_eq_zero_iff_no_anom f a b).mpr ?_⟩
      intro T hT ⟨haT, hbT⟩
      change T ∈ anom at hT
      rw [← hAun, Finset.mem_union] at hT
      rcases hT with hT3 | hT5
      · rw [hA3eq, Finset.mem_insert, Finset.mem_singleton] at hT3
        rcases hT3 with rfl | rfl
        · exact Finset.disjoint_left.mp hD12 hbT hb2
        · exact Finset.disjoint_left.mp hD12 ha1 haT
      · exact hbnot (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT5, haT⟩, Finset.mem_inter.mpr ⟨hbT, hb2⟩⟩)
    -- Choose `σ : Fin 14 → Fin 14` sending each `a ∈ T₁` to its clean-pair partner `b ∈ T₂`!
    let σ : Fin 14 → Fin 14 := fun a => if h : a ∈ T₁ then (hex_miss a h).choose else a
    have hσ_mem : ∀ a ∈ T₁, σ a ∈ T₂ := fun a ha => by simp only [σ, dif_pos ha]; exact (hex_miss a ha).choose_spec.1
    have hσ_cl : ∀ a ∈ T₁, pairSlack f a (σ a) = 0 := fun a ha => by simp only [σ, dif_pos ha]; exact (hex_miss a ha).choose_spec.2
    have hσ_inj : Set.InjOn σ (T₁ : Set (Fin 14)) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      by_contra hne
      have hb2 : σ a₁ ∈ T₂ := hσ_mem a₁ ha₁
      have hba1 : σ a₁ ≠ a₁ := fun h => Finset.disjoint_left.mp hD12 ha₁ (h ▸ hb2)
      have hba2 : σ a₁ ≠ a₂ := fun h => Finset.disjoint_left.mp hD12 ha₂ (h ▸ hb2)
      have hcl1 : pairSlack f (σ a₁) a₁ = 0 := by rw [pairSlack_comm]; exact hσ_cl a₁ ha₁
      have hcl2 : pairSlack f (σ a₁) a₂ = 0 := by rw [pairSlack_comm, hEq]; exact hσ_cl a₂ ha₂
      exact hbranchB (σ a₁) a₁ a₂ hba1 hba2 hne
        (Finset.mem_filter.mp (hall_sub_I T₂ hT2A hb2)).2
        (Finset.mem_filter.mp (hall_sub_I T₁ hT1A ha₁)).2
        (Finset.mem_filter.mp (hall_sub_I T₁ hT1A ha₂)).2 ⟨hcl1, hcl2⟩
    have hσ_miss : ∀ a ∈ T₁, ∀ P ∈ A5, ¬ (a ∈ P ∧ σ a ∈ P) := fun a ha P hP =>
      (pairSlack_eq_zero_iff_no_anom f a (σ a)).mp (hσ_cl a ha) P (Finset.mem_filter.mp hP).1
    have huniq_pair : ∀ P₁ ∈ A5, ∀ P₂ ∈ A5, ∀ a ∈ T₁, ∀ b ∈ T₂,
        a ∈ P₁ → b ∈ P₁ → a ∈ P₂ → b ∈ P₂ → P₁ = P₂ := by
      intro P₁ hP1m P₂ hP2m a ha1 b hb2 haP1 hbP1 haP2 hbP2
      by_contra hne
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hD12 ha1 (h ▸ hb2)
      have hdj := (hx_tight a (Finset.mem_union_left _ ha1)).1 P₁
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP1m).1, haP1⟩) P₂
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP2m).1, haP2⟩) hne
      exact Finset.disjoint_left.mp hdj (Finset.mem_erase.mpr ⟨hab.symm, hbP1⟩) (Finset.mem_erase.mpr ⟨hab.symm, hbP2⟩)
    -- Every `w ∈ W` lies in 3 sets of `A5` (since `w ∉ T₁ ∪ T₂`) and has NO clean pair with `T₁ ∪ T₂`!
    have hw_deg : ∀ w ∈ W, (A5.filter (fun P => w ∈ P)).card = 3 := by
      intro w hw
      have hwI : w ∈ I := (Finset.mem_sdiff.mp hw).1
      have hw1 : w ∉ T₁ := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
      have hw2 : w ∉ T₂ := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
      have hflt : A5.filter (fun P => w ∈ P) = anom.filter (fun P => w ∈ P) := by
        ext P; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hP5, hwP⟩; exact ⟨(Finset.mem_filter.mp hP5).1, hwP⟩
        · rintro ⟨hPA, hwP⟩; rw [← hAun, Finset.mem_union] at hPA
          rcases hPA with h3 | h5
          · rw [hA3eq, Finset.mem_insert, Finset.mem_singleton] at h3
            rcases h3 with rfl | rfl
            · exact absurd hwP hw1
            · exact absurd hwP hw2
          · exact ⟨h5, hwP⟩
      rw [hflt]; exact hdeg_eq3 w hwI
    have hσ_surj : ∀ b ∈ T₂, ∃ a ∈ T₁, σ a = b := by
      have himg : T₁.image σ = T₂ := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact hσ_mem a ha
        · rw [Finset.card_image_of_injOn hσ_inj, hT1c, hT2c]
      intro b hb; rw [← himg] at hb; exact Finset.mem_image.mp hb
    have hw_cov1 : ∀ w ∈ W, ∀ a ∈ T₁, ∃ P ∈ A5, w ∈ P ∧ a ∈ P := by
      intro w hw a ha1
      have hps_ne0 : pairSlack f a w ≠ 0 := by
        intro hcl
        have hb2 : σ a ∈ T₂ := hσ_mem a ha1
        have hab : a ≠ σ a := fun h => Finset.disjoint_left.mp hD12 ha1 (h ▸ hb2)
        have haw : a ≠ w := fun h => Finset.disjoint_left.mp hD1W ha1 (h ▸ hw)
        have hbw : σ a ≠ w := fun h => Finset.disjoint_left.mp hD2W hb2 (h ▸ hw)
        exact hbranchB a (σ a) w hab haw hbw
          (Finset.mem_filter.mp (hall_sub_I T₁ hT1A ha1)).2
          (Finset.mem_filter.mp (hall_sub_I T₂ hT2A hb2)).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2 ⟨hσ_cl a ha1, hcl⟩
      have hex : ∃ T ∈ anom, a ∈ T ∧ w ∈ T := by
        by_contra hnone; push_neg at hnone
        exact hps_ne0 ((pairSlack_eq_zero_iff_no_anom f a w).mpr (fun T hT ⟨ha, hw'⟩ => hnone T hT ha hw'))
      obtain ⟨T, hTA, haT, hwT⟩ := hex
      rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · exfalso; rw [hA3eq, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hwT)
        · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hwT)
      · exact ⟨T, h5, hwT, haT⟩
    have hw_cov2 : ∀ w ∈ W, ∀ b ∈ T₂, ∃ P ∈ A5, w ∈ P ∧ b ∈ P := by
      intro w hw b hb2
      obtain ⟨a, ha1, rfl⟩ := hσ_surj b hb2
      have hps_ne0 : pairSlack f (σ a) w ≠ 0 := by
        intro hcl
        have hba : σ a ≠ a := fun h => Finset.disjoint_left.mp hD12 ha1 (h ▸ hb2)
        have hbw : σ a ≠ w := fun h => Finset.disjoint_left.mp hD2W hb2 (h ▸ hw)
        have haw : a ≠ w := fun h => Finset.disjoint_left.mp hD1W ha1 (h ▸ hw)
        have hcl1 : pairSlack f (σ a) a = 0 := by rw [pairSlack_comm]; exact hσ_cl a ha1
        exact hbranchB (σ a) a w hba hbw haw
          (Finset.mem_filter.mp (hall_sub_I T₂ hT2A hb2)).2
          (Finset.mem_filter.mp (hall_sub_I T₁ hT1A ha1)).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2 ⟨hcl1, hcl⟩
      have hex : ∃ T ∈ anom, σ a ∈ T ∧ w ∈ T := by
        by_contra hnone; push_neg at hnone
        exact hps_ne0 ((pairSlack_eq_zero_iff_no_anom f (σ a) w).mpr (fun T hT ⟨hb, hw'⟩ => hnone T hT hb hw'))
      obtain ⟨T, hTA, hbT, hwT⟩ := hex
      rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · exfalso; rw [hA3eq, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hwT)
        · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hwT)
      · exact ⟨T, h5, hwT, hbT⟩
    -- Invoke our shared `C_6` derangement lemma -> `w₀ ∈ W` has 3 clean-pair partners `u₁, u₂, u₃ ∈ W` -> contradiction!
    obtain ⟨w₀, hw₀W, u₁, hu1W, u₂, hu2W, _, _, hw01, hw02, _, hu12, _, _, hno1, hno2, _⟩ :=
      c6_derangement_three_uncovered_partners T₁ T₂ W A5 hT1c hT2c hW6 hD12 hD1W hD2W hA5card
        hP1 hP2 hPW3 σ hσ_mem hσ_inj hσ_miss huniq_pair hw_deg hw_cov1 hw_cov2
    have hcl1 : pairSlack f w₀ u₁ = 0 := (pairSlack_eq_zero_iff_no_anom f w₀ u₁).mpr (fun T hTA ⟨h1', h2'⟩ => by
      change T ∈ anom at hTA
      rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · rw [hA3eq, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_union_left _ h1')
        · exact (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_union_right _ h1')
      · exact hno1 T h5 ⟨h1', h2'⟩)
    have hcl2 : pairSlack f w₀ u₂ = 0 := (pairSlack_eq_zero_iff_no_anom f w₀ u₂).mpr (fun T hTA ⟨h1', h2'⟩ => by
      change T ∈ anom at hTA
      rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · rw [hA3eq, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_union_left _ h1')
        · exact (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_union_right _ h1')
      · exact hno2 T h5 ⟨h1', h2'⟩)
    exact hbranchB w₀ u₁ u₂ hw01 hw02 hu12
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₀W).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu1W).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu2W).1).2 ⟨hcl1, hcl2⟩
  refine ⟨hanom8, hall_r2, hirred, hn1_zero, hp_zero, hn3_le1, hn3_add_q, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn3_le1 with h0' | h1'
  · exact Or.inl ⟨h0', by rw [h0'] at hn3_add_q; dsimp only [anom] at hn3_add_q; omega⟩
  · exact Or.inr ⟨h1', by rw [h1'] at hn3_add_q; dsimp only [anom] at hn3_add_q; omega⟩

/-! ### Part 3: FAC Branch B Unique Spectrum `(0, 0, 8)`, Exact Counts & `N_2^I ≥ 47` -/

/-- **Unique FAC Branch B Spectrum & Isolated `R_{ij} = 2` Partner Lower Bounds (`M4`)**:
Under explicit **Full Anomaly Coverage** (`∀ v : Fin 14, ∃ T ∈ anom, v ∈ T`) in `S_2(f) = 90`
Branch B:
1. `(n_3, p, q) = (1, 0, 7)` is refuted combinatorially via the `C_6` derangement lemma, locking
   the unique anomaly spectrum type **`(n_1, n_3, p, q) = (0, 0, 8)`**.
2. Exact global Fourier coefficient counts:
   - Deg 1: `10 × (+1)`, `4 × (+2)` (all in `{1, 2}`);
   - Deg 3: `108 × (-1)` (all in `{-1, 0}`);
   - Deg 5: `8 × (-1)`, `114 × (+1)` (all in `{-1, 0, 1}`), exact **`|C_5^odd| = 122`**.
3. Isolated `R_{ij} = 2` partner lower bounds:
   - **`47 ≤ N_2^I`** (at least `47` unordered isolated pairs with `pairSlack f i j = 2`),
   - **at least `10` isolated coordinates** each have **at least `8` isolated `R_{ij} = 2` partners**. -/
theorem s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      layerTrueCard f 2 = 90 →
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        defectDeg f i = 0 → defectDeg f j = 0 → defectDeg f k = 0 →
        ¬ (pairSlack f i j = 0 ∧ pairSlack f i k = 0)) →
      (∀ v : Fin 14, ∃ T ∈ subsetsLe5.filter (fun T => coeffSlack f T ≠ 0), v ∈ T) →
      let I : Finset (Fin 14) := Finset.univ.filter (fun k => defectDeg f k = 0)
      let anom : Finset (Finset (Fin 14)) := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
      let S1 := Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))
      let S3 := Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))
      let S5 := Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))
      (anom.filter (fun T => T.card = 1)).card = 0 ∧
      (anom.filter (fun T => T.card = 3)).card = 0 ∧
      (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card = 0 ∧
      (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card = 8 ∧
      (S1.filter (fun T => zCoeff f T = 1)).card = 10 ∧
      (S1.filter (fun T => zCoeff f T = 2)).card = 4 ∧
      (S3.filter (fun T => zCoeff f T = -1)).card = 108 ∧
      (S5.filter (fun T => zCoeff f T = -1)).card = 8 ∧
      (S5.filter (fun T => zCoeff f T = 1)).card = 114 ∧
      (S5.filter (fun T => Odd (zCoeff f T))).card = 122 ∧
      47 ≤ ((Finset.powersetCard 2 I).filter (fun e =>
        ∃ i j, e = {i, j} ∧ i ≠ j ∧ pairSlack f i j = 2)).card ∧
      10 ≤ (I.filter (fun i =>
        8 ≤ ((I.erase i).filter (fun j => pairSlack f i j = 2)).card)).card := by
  classical
  intro f hdeg h0 h1 hsd hs2 hbranchB hFAC
  dsimp only
  let I : Finset (Fin 14) := Finset.univ.filter (fun k => defectDeg f k = 0)
  let D : Finset (Fin 14) := Finset.univ.filter (fun k => defectDeg f k ≠ 0)
  let anom : Finset (Finset (Fin 14)) := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
  have hI12 : I.card = 12 := (s2_eq_90_isolated_card_local f hs2).1
  have hD2 : D.card = 2 := (s2_eq_90_isolated_card_local f hs2).2
  have hID_disj : Disjoint I D := by
    rw [Finset.disjoint_left]; intro k h1' h2'
    exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1').2
  have hID_un : I ∪ D = Finset.univ := by
    ext k; simp only [I, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hk : defectDeg f k = 0
    · exact Or.inl hk
    · exact Or.inr hk
  obtain ⟨hanom8, hall_r2, _, hn1_0, hp_0, hn3_le1, hn3_add_q, _⟩ :=
    s2_eq_90_branchB_irreducibility_and_unconditional_bounds_raw f hdeg h0 h1 hsd hs2 hbranchB
  change anom.card = 8 at hanom8
  change ∀ T ∈ anom, coeffSlack f T = 2 at hall_r2
  change (anom.filter (fun T => T.card = 1)).card = 0 at hn1_0
  change (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card = 0 at hp_0
  change (anom.filter (fun T => T.card = 3)).card ≤ 1 at hn3_le1
  change (anom.filter (fun T => T.card = 3)).card +
      (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card = 8 at hn3_add_q
  -- Helper: every `i ∈ I` covers `≥ 10` isolated partners and lies in `≥ 3` sets of `anom`!
  have hcov_ge10 : ∀ i ∈ I, 10 ≤ ((I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T)).card := by
    intro i hi
    have hcl_le1 : ((I.erase i).filter (fun j => pairSlack f i j = 0)).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hgt
      have hj' := Finset.mem_filter.mp hj; have hk' := Finset.mem_filter.mp hk
      exact hbranchB i j k (Finset.mem_erase.mp hj'.1).1.symm (Finset.mem_erase.mp hk'.1).1.symm hjk
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_erase.mp hj'.1).2).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hk'.1).2).2 ⟨hj'.2, hk'.2⟩
    have hpart : ((I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T)).card +
        ((I.erase i).filter (fun j => pairSlack f i j = 0)).card = (I.erase i).card := by
      have hcompl : (I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T) =
          (I.erase i).filter (fun j => ¬ pairSlack f i j = 0) := by
        ext j; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, T, hT, hiT, hjT⟩
          exact ⟨hj, fun h0' => (pairSlack_eq_zero_iff_no_anom f i j).mp h0' T hT ⟨hiT, hjT⟩⟩
        · rintro ⟨hj, hne0⟩
          refine ⟨hj, ?_⟩
          by_contra hnone; apply hne0
          rw [pairSlack_eq_zero_iff_no_anom]
          intro T hT ⟨hiT, hjT⟩; exact hnone ⟨T, hT, hiT, hjT⟩
      rw [hcompl]
      have hd : Disjoint ((I.erase i).filter (fun j => ¬ pairSlack f i j = 0))
          ((I.erase i).filter (fun j => pairSlack f i j = 0)) := by
        rw [Finset.disjoint_left]; intro x h1' h2'; exact (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
      have hu : (I.erase i).filter (fun j => ¬ pairSlack f i j = 0) ∪
          (I.erase i).filter (fun j => pairSlack f i j = 0) = I.erase i := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; by_cases hp : pairSlack f i x = 0
          · exact Or.inr ⟨hx, hp⟩
          · exact Or.inl ⟨hx, hp⟩
      rw [← Finset.card_union_of_disjoint hd, hu]
    rw [Finset.card_erase_of_mem hi, hI12] at hpart; omega
  have hdeg_ge3 : ∀ i ∈ I, 3 ≤ (anom.filter (fun T => i ∈ T)).card := by
    intro i hi
    have hsub : (I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T) ⊆
        (anom.filter (fun T => i ∈ T)).biUnion (fun T => T.erase i) := by
      intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjer, T, hTA, hiT, hjT⟩
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hTA, hiT⟩,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjer).1, hjT⟩⟩
    have hle := le_trans (hcov_ge10 i hi) (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
    have hb : ∑ T ∈ anom.filter (fun T => i ∈ T), (T.erase i).card ≤
        ∑ _T ∈ anom.filter (fun T => i ∈ T), 4 := Finset.sum_le_sum (fun T hT => by
          have hm := Finset.mem_filter.mp hT
          have h5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm.1).1).2
          rw [Finset.card_erase_of_mem hm.2]; omega)
    rw [Finset.sum_const, smul_eq_mul] at hb; omega
  have hsumI_ge36 : 36 ≤ ∑ T ∈ anom, (T ∩ I).card := by
    have hdc : ∑ i ∈ I, (anom.filter (fun T => i ∈ T)).card = ∑ T ∈ anom, (T ∩ I).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      have hflt : I.filter (fun i => i ∈ T) = T ∩ I := by
        ext i; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [← Finset.card_filter, hflt]
    rw [← hdc]; calc 36 = ∑ _i ∈ I, 3 := by rw [Finset.sum_const, smul_eq_mul, hI12]
      _ ≤ _ := Finset.sum_le_sum hdeg_ge3
  have hsumD_ge2 : 2 ≤ ∑ T ∈ anom, (T ∩ D).card := by
    have hdc : ∑ d ∈ D, (anom.filter (fun T => d ∈ T)).card = ∑ T ∈ anom, (T ∩ D).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      have hflt : D.filter (fun d => d ∈ T) = T ∩ D := by
        ext d; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [← Finset.card_filter, hflt]
    rw [← hdc]; calc 2 = ∑ _d ∈ D, 1 := by rw [Finset.sum_const, smul_eq_mul, hD2]
      _ ≤ _ := Finset.sum_le_sum (fun d _ => by
          obtain ⟨T, hTA, hdT⟩ := hFAC d
          exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTA, hdT⟩⟩)
  have hsplit_ID : ∀ T : Finset (Fin 14), (T ∩ I).card + (T ∩ D).card = T.card := by
    intro T
    have hd : Disjoint (T ∩ I) (T ∩ D) := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hID_disj
    have hu : (T ∩ I) ∪ (T ∩ D) = T := by rw [← Finset.inter_union_distrib_left, hID_un, Finset.inter_univ]
    rw [← Finset.card_union_of_disjoint hd, hu]
  -- Step 1: Under FAC, refute `n_3 = 1` via `c6_derangement_three_uncovered_partners`!
  have hn3_zero : (anom.filter (fun T => T.card = 3)).card = 0 := by
    by_contra hne
    have hn3_eq1 : (anom.filter (fun T => T.card = 3)).card = 1 := by omega
    have hq_eq7 : (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card = 7 := by omega
    let A3 := anom.filter (fun T => T.card = 3)
    let A5all := anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)
    have hAdisj : Disjoint A3 A5all := by
      rw [Finset.disjoint_left]; intro T h1' h2'
      have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2.1; omega
    have hAun : A3 ∪ A5all = anom := by
      ext T; simp only [A3, A5all, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hT
        have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
        have hcs : coeffSlack f T ≠ 0 := (Finset.mem_filter.mp hT).2
        have hodd : T.card = 1 ∨ T.card = 3 ∨ T.card = 5 := by
          rcases Nat.even_or_odd T.card with hev | ⟨m, hm⟩
          · exfalso; have hz0 := zCoeff_eq_zero_of_self_dual_even f hdeg hsd hT5 hev
            apply hcs; unfold coeffSlack; rcases hev with ⟨k, hk⟩
            have : T.card = 0 ∨ T.card = 2 ∨ T.card = 4 := by omega
            rcases this with h | h | h <;> simp [h, hz0]
          · omega
        rcases hodd with h1' | h3' | h5'
        · exfalso; have hm : T ∈ anom.filter (fun T => T.card = 1) := Finset.mem_filter.mpr ⟨hT, h1'⟩
          rw [Finset.card_eq_zero] at hn1_0; rw [hn1_0] at hm; exact Finset.notMem_empty T hm
        · exact Or.inl ⟨hT, h3'⟩
        · have hr2 := hall_r2 T hT
          simp [coeffSlack, h5'] at hr2
          have hz_or : zCoeff f T = -1 ∨ zCoeff f T = 2 := by
            have : (zCoeff f T + 1) * (zCoeff f T - 2) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
          rcases hz_or with hm1 | h2
          · exact Or.inr ⟨hT, h5', hm1⟩
          · exfalso; have hm : T ∈ anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2) := Finset.mem_filter.mpr ⟨hT, h5', h2⟩
            rw [Finset.card_eq_zero] at hp_0; rw [hp_0] at hm; exact Finset.notMem_empty T hm
    obtain ⟨T₀, hA3eq⟩ := Finset.card_eq_one.mp hn3_eq1
    change A3 = {T₀} at hA3eq
    have hT0m : T₀ ∈ A3 := hA3eq ▸ Finset.mem_singleton_self T₀
    have hT0A : T₀ ∈ anom := (Finset.mem_filter.mp hT0m).1
    have hT0c : T₀.card = 3 := (Finset.mem_filter.mp hT0m).2
    -- Total size `∑_{T ∈ anom} |T| = 3 + 35 = 38`, forcing `∑ |T ∩ I| = 36` and `∑ |T ∩ D| = 2`!
    have hsum38 : ∑ T ∈ anom, T.card = 38 := by
      rw [← hAun, Finset.sum_union hAdisj, hA3eq, Finset.sum_singleton, hT0c]
      rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2.1), Finset.sum_const, smul_eq_mul, hq_eq7]
    have hsum_add : (∑ T ∈ anom, (T ∩ I).card) + (∑ T ∈ anom, (T ∩ D).card) = 38 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun T _ => hsplit_ID T), hsum38]
    have hsumI36 : ∑ T ∈ anom, (T ∩ I).card = 36 := by omega
    have hsumD2 : ∑ T ∈ anom, (T ∩ D).card = 2 := by omega
    -- Hence EVERY `i ∈ I` has `deg_{anom}(i) = 3`!
    have hdeg_eq3 : ∀ i ∈ I, (anom.filter (fun T => i ∈ T)).card = 3 := by
      have hdc : ∑ i ∈ I, (anom.filter (fun T => i ∈ T)).card = 36 := by
        rw [← hsumI36]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _
        have hflt : I.filter (fun i => i ∈ T) = T ∩ I := by
          ext i; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
        rw [← Finset.card_filter, hflt]
      intro i hi; by_contra hne
      have hgt : 3 < (anom.filter (fun T => i ∈ T)).card := lt_of_le_of_ne (hdeg_ge3 i hi) (Ne.symm hne)
      have hlt : 36 < ∑ j ∈ I, (anom.filter (fun T => j ∈ T)).card := by
        calc 36 = ∑ _j ∈ I, 3 := by rw [Finset.sum_const, smul_eq_mul, hI12]
          _ < ∑ j ∈ I, (anom.filter (fun T => j ∈ T)).card := Finset.sum_lt_sum hdeg_ge3 ⟨i, hi, hgt⟩
      omega
    -- For every `a ∈ T₀ ∩ I`: its 3 sets in `anom` (`T₀` + 2 in `A5all`) must cover `≥ 10` partners in `I`,
    -- forcing `T₀ ⊆ I`, both 5-sets at `a` wholly inside `I`, and pairwise disjoint remainders!
    have ha_tight : ∀ a ∈ T₀, a ∈ I →
        T₀ ⊆ I ∧
        (∀ P ∈ anom.filter (fun T => a ∈ T), P ⊆ I) ∧
        (∀ U ∈ anom.filter (fun T => a ∈ T), ∀ V ∈ anom.filter (fun T => a ∈ T),
          U ≠ V → Disjoint (U.erase a) (V.erase a)) ∧
        (A5all.filter (fun P => a ∈ P)).card = 2 ∧
        ((I.erase a).filter (fun j => ∃ T ∈ anom, a ∈ T ∧ j ∈ T)).card = 10 := by
      intro a haT0 haI
      have hSa3 : (anom.filter (fun T => a ∈ T)).card = 3 := hdeg_eq3 a haI
      have hT0in : T₀ ∈ anom.filter (fun T => a ∈ T) := Finset.mem_filter.mpr ⟨hT0A, haT0⟩
      have hA5a : (A5all.filter (fun P => a ∈ P)).card = 2 := by
        have hflt : (anom.filter (fun T => a ∈ T)).erase T₀ = A5all.filter (fun P => a ∈ P) := by
          ext P; simp only [Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hne, hPA, haP⟩; rw [← hAun, Finset.mem_union] at hPA
            rcases hPA with h3 | h5
            · rw [hA3eq, Finset.mem_singleton] at h3; exact absurd h3 hne
            · exact ⟨h5, haP⟩
          · rintro ⟨h5, haP⟩
            refine ⟨?_, (Finset.mem_filter.mp h5).1, haP⟩
            intro hEq; rw [hEq] at h5; have := (Finset.mem_filter.mp h5).2.1; omega
        rw [← hflt, Finset.card_erase_of_mem hT0in, hSa3]
      have hbi_eq : (I.erase a).filter (fun j => ∃ T ∈ anom, a ∈ T ∧ j ∈ T) =
          (anom.filter (fun T => a ∈ T)).biUnion (fun T => (T ∩ I).erase a) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hja, hjI⟩, T, hTA, haT, hjT⟩; exact ⟨T, ⟨hTA, haT⟩, hja, hjT, hjI⟩
        · rintro ⟨T, ⟨hTA, haT⟩, hja, hjT, hjI⟩; exact ⟨⟨hja, hjI⟩, T, hTA, haT, hjT⟩
      have hsum_le10 : ∑ T ∈ anom.filter (fun T => a ∈ T), ((T ∩ I).erase a).card ≤ 10 := by
        have hadd := Finset.add_sum_erase (anom.filter (fun T => a ∈ T)) (fun T => ((T ∩ I).erase a).card) hT0in
        have hflt : (anom.filter (fun T => a ∈ T)).erase T₀ = A5all.filter (fun P => a ∈ P) := by
          ext P; simp only [Finset.mem_erase, Finset.mem_filter]; constructor
          · rintro ⟨hne, hPA, haP⟩; rw [← hAun, Finset.mem_union] at hPA
            rcases hPA with h3 | h5
            · rw [hA3eq, Finset.mem_singleton] at h3; exact absurd h3 hne
            · exact ⟨h5, haP⟩
          · rintro ⟨h5, haP⟩; refine ⟨fun hEq => by rw [hEq] at h5; have := (Finset.mem_filter.mp h5).2.1; omega,
              (Finset.mem_filter.mp h5).1, haP⟩
        rw [hflt] at hadd
        have h0le : ((T₀ ∩ I).erase a).card ≤ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haT0, haI⟩)]
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T₀) (s₂ := I)); omega
        have h5le : ∑ P ∈ A5all.filter (fun P => a ∈ P), ((P ∩ I).erase a).card ≤ 8 := by
          calc ∑ P ∈ A5all.filter (fun P => a ∈ P), ((P ∩ I).erase a).card
              ≤ ∑ _P ∈ A5all.filter (fun P => a ∈ P), 4 := Finset.sum_le_sum (fun P hP => by
                  rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hP).2, haI⟩)]
                  have h5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
                  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := P) (s₂ := I)); omega)
            _ = 8 := by rw [Finset.sum_const, smul_eq_mul, hA5a]
        omega
      have hge10 := hcov_ge10 a haI
      have hbi_le := Finset.card_biUnion_le (s := anom.filter (fun T => a ∈ T)) (t := fun T => (T ∩ I).erase a)
      rw [← hbi_eq] at hbi_le
      have hsum_eq10 : ∑ T ∈ anom.filter (fun T => a ∈ T), ((T ∩ I).erase a).card = 10 := by omega
      have hall_I : ∀ P ∈ anom.filter (fun T => a ∈ T), P ⊆ I := by
        intro P hPm
        have hP_card_eq : (P ∩ I).card = P.card := by
          by_contra hne
          have hlt : (P ∩ I).card < P.card := lt_of_le_of_ne (Finset.card_le_card Finset.inter_subset_left) hne
          have hlt_er : ((P ∩ I).erase a).card < (P.erase a).card := by
            have hpos : 1 ≤ (P ∩ I).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hPm).2, haI⟩⟩
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hPm).2, haI⟩),
                Finset.card_erase_of_mem (Finset.mem_filter.mp hPm).2]; omega
          have hsum_full : ∑ T ∈ anom.filter (fun T => a ∈ T), (T.erase a).card = 10 := by
            have hadd := Finset.add_sum_erase (anom.filter (fun T => a ∈ T)) (fun T => (T.erase a).card) hT0in
            have hflt : (anom.filter (fun T => a ∈ T)).erase T₀ = A5all.filter (fun P => a ∈ P) := by
              ext Q; simp only [Finset.mem_erase, Finset.mem_filter]; constructor
              · rintro ⟨hne, hQA, haQ⟩; rw [← hAun, Finset.mem_union] at hQA
                rcases hQA with h3 | h5
                · rw [hA3eq, Finset.mem_singleton] at h3; exact absurd h3 hne
                · exact ⟨h5, haQ⟩
              · rintro ⟨h5, haQ⟩; refine ⟨fun hEq => by rw [hEq] at h5; have := (Finset.mem_filter.mp h5).2.1; omega,
                  (Finset.mem_filter.mp h5).1, haQ⟩
            rw [hflt, Finset.card_erase_of_mem haT0, hT0c] at hadd
            have s5 : ∑ Q ∈ A5all.filter (fun P => a ∈ P), (Q.erase a).card = 8 := by
              have hv : ∀ Q ∈ A5all.filter (fun P => a ∈ P), (Q.erase a).card = 4 := fun Q hQ => by
                rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hQ).2,
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.1]
              rw [Finset.sum_congr rfl hv, Finset.sum_const, smul_eq_mul, hA5a]
            omega
          have hls := Finset.sum_lt_sum (s := anom.filter (fun T => a ∈ T))
            (f := fun T => ((T ∩ I).erase a).card) (g := fun T => (T.erase a).card)
            (fun T hT => Finset.card_le_card (Finset.erase_subset_erase a Finset.inter_subset_left))
            ⟨P, hPm, hlt_er⟩
          omega
        have hPIeq : P ∩ I = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq hP_card_eq.symm)
        rw [← hPIeq]; exact Finset.inter_subset_right
      refine ⟨hall_I T₀ hT0in, hall_I, ?_, hA5a, by omega⟩
      intro U hU V hV hUV
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨y, hyU, hyV⟩ := hnd
      have hyI : y ∈ I := hall_I U hU (Finset.mem_erase.mp hyU).2
      have hyU' : y ∈ (U ∩ I).erase a := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyU).1, Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hyU).2, hyI⟩⟩
      have hyV' : y ∈ (V ∩ I).erase a := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyV).1, Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hyV).2, hyI⟩⟩
      have hsub1 : (anom.filter (fun T => a ∈ T)).biUnion (fun T => (T ∩ I).erase a) =
          ((U ∩ I).erase a) ∪ ((anom.filter (fun T => a ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase a) := by
        conv_lhs => rw [← Finset.insert_erase hU]
        rw [Finset.biUnion_insert]
      have hy_in2 : y ∈ ((anom.filter (fun T => a ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase a) :=
        Finset.mem_biUnion.mpr ⟨V, Finset.mem_erase.mpr ⟨hUV.symm, hV⟩, hyV'⟩
      have hinter_pos : 0 < (((U ∩ I).erase a) ∩ ((anom.filter (fun T => a ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase a)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyU', hy_in2⟩⟩
      have hcu := Finset.card_union_add_card_inter ((U ∩ I).erase a)
        (((anom.filter (fun T => a ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase a))
      rw [← hsub1, ← hbi_eq] at hcu
      have hle2 := Finset.card_biUnion_le (s := (anom.filter (fun T => a ∈ T)).erase U) (t := fun T => (T ∩ I).erase a)
      have hsum_er := Finset.add_sum_erase (anom.filter (fun T => a ∈ T)) (fun T => ((T ∩ I).erase a).card) hU
      omega
    -- `T₀ ∩ I` is nonempty (since `|T₀| = 3 > 2 = |D|`), hence `T₀ ⊆ I`!
    have hT0_sub_I : T₀ ⊆ I := by
      have hne : (T₀ ∩ I).Nonempty := by
        rw [← Finset.card_pos]
        have := hsplit_ID T₀
        have hleD : (T₀ ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨a, ha⟩ := hne
      exact (ha_tight a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2).1
    -- The `6` five-sets hitting `T₀` are pairwise distinct and all lie in `I`; the remaining `7`-th five-set `P₇` avoids `T₀` and contains `D`!
    let A5_I := A5all.filter (fun P => (P ∩ T₀).Nonempty)
    have hA5I_inter1 : ∀ P ∈ A5_I, (P ∩ T₀).card = 1 := by
      intro P hP
      have hne := (Finset.mem_filter.mp hP).2
      have hge1 : 1 ≤ (P ∩ T₀).card := Finset.card_pos.mpr hne
      have hle1 : (P ∩ T₀).card ≤ 1 := by
        by_contra hgt; push_neg at hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
        have hx0 := (Finset.mem_inter.mp hx).2; have hy0 := (Finset.mem_inter.mp hy).2
        have hxP := (Finset.mem_inter.mp hx).1; have hyP := (Finset.mem_inter.mp hy).1
        have hPA : P ∈ anom := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
        have hPne : P ≠ T₀ := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1; rw [h, hT0c] at this; omega
        have hdj := (ha_tight x hx0 (hT0_sub_I hx0)).2.2.1 P
          (Finset.mem_filter.mpr ⟨hPA, hxP⟩) T₀ (Finset.mem_filter.mpr ⟨hT0A, hx0⟩) hPne
        exact Finset.disjoint_left.mp hdj (Finset.mem_erase.mpr ⟨hxy.symm, hyP⟩) (Finset.mem_erase.mpr ⟨hxy.symm, hy0⟩)
      omega
    have hA5I_card : A5_I.card = 6 := by
      have h1 : ∑ P ∈ A5_I, (P ∩ T₀).card = A5_I.card := by
        rw [Finset.sum_congr rfl hA5I_inter1, Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ P ∈ A5_I, (P ∩ T₀).card = ∑ a ∈ T₀, (A5all.filter (fun P => a ∈ P)).card := by
        have h3 : ∑ P ∈ A5_I, (P ∩ T₀).card = ∑ P ∈ A5all, (P ∩ T₀).card := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro P _ hnot; simp only [A5_I, Finset.mem_filter, not_and] at hnot
          have hemp : ¬ (P ∩ T₀).Nonempty := fun h => hnot (by assumption) h
          rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp]; simp
        rw [h3]
        have hr : ∀ P ∈ A5all, (P ∩ T₀).card = ∑ a ∈ T₀, if a ∈ P then 1 else 0 := by
          intro P _
          have hflt : T₀.filter (fun a => a ∈ P) = P ∩ T₀ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
          rw [← Finset.card_filter, hflt]
        rw [Finset.sum_congr rfl hr, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _; rw [Finset.card_filter]
      rw [← h1, h2, Finset.sum_congr rfl (fun a ha => (ha_tight a ha (hT0_sub_I ha)).2.2.2.1),
          Finset.sum_const, smul_eq_mul, hT0c]
    have hA5I_sub_I : ∀ P ∈ A5_I, P ⊆ I := by
      intro P hP
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hP).2
      have haP := (Finset.mem_inter.mp ha).1; have ha0 := (Finset.mem_inter.mp ha).2
      exact (ha_tight a ha0 (hT0_sub_I ha0)).2.1 P
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1, haP⟩)
    -- The unique 7th five-set `P₇ ∈ A5all \ A5_I` satisfies `D ⊆ P₇` and `|P₇ ∩ I| = 3` and `Disjoint P₇ T₀`!
    have hrem1 : (A5all \ A5_I).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hq_eq7, hA5I_card]
    obtain ⟨P₇, hP7Eq⟩ := Finset.card_eq_one.mp hrem1
    have hP7m : P₇ ∈ A5all \ A5_I := hP7Eq ▸ Finset.mem_singleton_self P₇
    have hP7A5 : P₇ ∈ A5all := (Finset.mem_sdiff.mp hP7m).1
    have hP7A : P₇ ∈ anom := (Finset.mem_filter.mp hP7A5).1
    have hP7c : P₇.card = 5 := (Finset.mem_filter.mp hP7A5).2.1
    have hP7_disj_T0 : Disjoint P₇ T₀ := by
      have hnot := (Finset.mem_sdiff.mp hP7m).2
      simp only [A5_I, Finset.mem_filter, not_and] at hnot
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp (hnot hP7A5))
    have hP7_D : (P₇ ∩ D).card = 2 := by
      have hother0 : ∀ T ∈ anom.erase P₇, (T ∩ D).card = 0 := by
        intro T hT
        have hTA : T ∈ anom := (Finset.mem_erase.mp hT).2
        have hTne : T ≠ P₇ := (Finset.mem_erase.mp hT).1
        have hTI : T ⊆ I := by
          rw [← hAun, Finset.mem_union] at hTA
          rcases hTA with h3 | h5
          · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3]; exact hT0_sub_I
          · by_cases hm : T ∈ A5_I
            · exact hA5I_sub_I T hm
            · exfalso; have : T ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
              rw [hP7Eq, Finset.mem_singleton] at this; exact hTne this
        have hd : Disjoint T D := Disjoint.mono_left hTI hID_disj
        rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
      have hadd := Finset.add_sum_erase anom (fun T => (T ∩ D).card) hP7A
      rw [Finset.sum_eq_zero hother0, add_zero, hsumD2] at hadd; exact hadd
    let T₂ := P₇ ∩ I
    have hT2c : T₂.card = 3 := by dsimp only [T₂]; have := hsplit_ID P₇; omega
    have hD12 : Disjoint T₀ T₂ := Disjoint.mono_right Finset.inter_subset_left hP7_disj_T0.symm
    -- Every `b ∈ T₂ = P₇ ∩ I` lies in ONLY `2` sets of `A5_I` (since `b ∉ T₀` and `b ∈ P₇` and `deg(b) = 3`),
    -- so `b` covers at most `2` vertices of `T₀` (`|T₀| = 3`) -> `b` misses some `a ∈ T₀` (`pairSlack f a b = 0`)!
    -- Conversely, every `a ∈ T₀` has a UNIQUE clean-pair partner `b_a ∈ I \ T₀` (since `a` covers `10` of `11`)!
    have ha_clean : ∀ a ∈ T₀, ∃ b ∈ I, b ≠ a ∧ pairSlack f a b = 0 := by
      intro a ha0
      have haI := hT0_sub_I ha0
      have hcov10 := (ha_tight a ha0 haI).2.2.2.2
      have hcl1 : ((I.erase a).filter (fun j => pairSlack f a j = 0)).card = 1 := by
        have hpart : ((I.erase a).filter (fun j => ∃ T ∈ anom, a ∈ T ∧ j ∈ T)).card +
            ((I.erase a).filter (fun j => pairSlack f a j = 0)).card = (I.erase a).card := by
          have hcompl : (I.erase a).filter (fun j => ∃ T ∈ anom, a ∈ T ∧ j ∈ T) =
              (I.erase a).filter (fun j => ¬ pairSlack f a j = 0) := by
            ext j; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hj, T, hT, haT, hjT⟩
              exact ⟨hj, fun h0' => (pairSlack_eq_zero_iff_no_anom f a j).mp h0' T hT ⟨haT, hjT⟩⟩
            · rintro ⟨hj, hne0⟩
              refine ⟨hj, ?_⟩
              by_contra hnone; apply hne0
              rw [pairSlack_eq_zero_iff_no_anom]
              intro T hT ⟨haT, hjT⟩; exact hnone ⟨T, hT, haT, hjT⟩
          rw [hcompl]
          have hd : Disjoint ((I.erase a).filter (fun j => ¬ pairSlack f a j = 0))
              ((I.erase a).filter (fun j => pairSlack f a j = 0)) := by
            rw [Finset.disjoint_left]; intro x h1' h2'; exact (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
          have hu : (I.erase a).filter (fun j => ¬ pairSlack f a j = 0) ∪
              (I.erase a).filter (fun j => pairSlack f a j = 0) = I.erase a := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx; by_cases hp : pairSlack f a x = 0
              · exact Or.inr ⟨hx, hp⟩
              · exact Or.inl ⟨hx, hp⟩
          rw [← Finset.card_union_of_disjoint hd, hu]
        rw [Finset.card_erase_of_mem haI, hI12, hcov10] at hpart; omega
      obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hcl1
      have hbm := Finset.mem_filter.mp (hbEq ▸ Finset.mem_singleton_self b)
      exact ⟨b, (Finset.mem_erase.mp hbm.1).2, (Finset.mem_erase.mp hbm.1).1, hbm.2⟩
    have hb_misses_a : ∀ b ∈ T₂, ∃ a ∈ T₀, pairSlack f a b = 0 := by
      intro b hb2
      have hbI : b ∈ I := (Finset.mem_inter.mp hb2).2
      have hbP7 : b ∈ P₇ := (Finset.mem_inter.mp hb2).1
      have hb_notT0 : b ∉ T₀ := Finset.disjoint_right.mp hD12 hb2
      have hb_A5I : (A5_I.filter (fun P => b ∈ P)).card = 2 := by
        have hflt : (anom.filter (fun T => b ∈ T)).erase P₇ = A5_I.filter (fun P => b ∈ P) := by
          ext P; simp only [Finset.mem_erase, Finset.mem_filter]; constructor
          · rintro ⟨hne, hPA, hbP⟩; rw [← hAun, Finset.mem_union] at hPA
            rcases hPA with h3 | h5
            · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at hbP; exact absurd hbP hb_notT0
            · by_cases hm : P ∈ A5_I
              · exact ⟨hm, hbP⟩
              · exfalso; have : P ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
                rw [hP7Eq, Finset.mem_singleton] at this; exact hne this
          · rintro ⟨hPm, hbP⟩
            have hPne : P ≠ P₇ := fun h => by rw [h] at hPm; exact (Finset.mem_sdiff.mp hP7m).2 hPm
            exact ⟨hPne, (Finset.mem_filter.mp (Finset.mem_filter.mp hPm).1).1, hbP⟩
        rw [← hflt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hP7A, hbP7⟩), hdeg_eq3 b hbI]
      let covT0 := (A5_I.filter (fun P => b ∈ P)).biUnion (fun P => P ∩ T₀)
      have hle2 : covT0.card ≤ 2 := by
        calc covT0.card ≤ ∑ P ∈ A5_I.filter (fun P => b ∈ P), (P ∩ T₀).card := Finset.card_biUnion_le
          _ = ∑ _P ∈ A5_I.filter (fun P => b ∈ P), 1 := Finset.sum_congr rfl (fun P hP => hA5I_inter1 P (Finset.mem_filter.mp hP).1)
          _ = 2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hb_A5I]
      have hsdiff_ne : (T₀ \ covT0).Nonempty := by
        rw [← Finset.card_pos]
        have hle := Finset.card_sdiff_add_card_inter T₀ covT0
        have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := T₀) (s₂ := covT0))
        omega
      obtain ⟨a, ha⟩ := hsdiff_ne
      rcases Finset.mem_sdiff.mp ha with ⟨ha0, hanot⟩
      refine ⟨a, ha0, (pairSlack_eq_zero_iff_no_anom f a b).mpr ?_⟩
      intro T hTA ⟨haT, hbT⟩
      change T ∈ anom at hTA
      rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at hbT; exact hb_notT0 hbT
      · by_cases hm : T ∈ A5_I
        · exact hanot (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hm, hbT⟩, Finset.mem_inter.mpr ⟨haT, ha0⟩⟩)
        · have : T ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
          rw [hP7Eq, Finset.mem_singleton] at this; rw [this] at haT
          exact Finset.disjoint_left.mp hP7_disj_T0 haT ha0
    -- Build bijection `σ : T₀ ≃ T₂` (since clean pairs are a matching and `|T₀| = |T₂| = 3`!)
    let τ : Fin 14 → Fin 14 := fun b => if h : b ∈ T₂ then (hb_misses_a b h).choose else b
    have hτ_mem : ∀ b ∈ T₂, τ b ∈ T₀ := fun b hb => by simp only [τ, dif_pos hb]; exact (hb_misses_a b hb).choose_spec.1
    have hτ_cl : ∀ b ∈ T₂, pairSlack f (τ b) b = 0 := fun b hb => by simp only [τ, dif_pos hb]; exact (hb_misses_a b hb).choose_spec.2
    have hτ_inj : Set.InjOn τ (T₂ : Set (Fin 14)) := by
      intro b₁ hb1 b₂ hb2 hEq; by_contra hne
      have ha0 : τ b₁ ∈ T₀ := hτ_mem b₁ hb1
      have hab1 : τ b₁ ≠ b₁ := fun h => Finset.disjoint_left.mp hD12 ha0 (by rw [h]; exact hb1)
      have hab2 : τ b₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hD12 ha0 (by rw [h]; exact hb2)
      exact hbranchB (τ b₁) b₁ b₂ hab1 hab2 hne
        (Finset.mem_filter.mp (hT0_sub_I ha0)).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb2).2).2 ⟨hτ_cl b₁ hb1, hEq ▸ hτ_cl b₂ hb2⟩
    have hτ_surj : ∀ a ∈ T₀, ∃ b ∈ T₂, τ b = a := by
      have himg : T₂.image τ = T₀ := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩; exact hτ_mem b hb
        · rw [Finset.card_image_of_injOn hτ_inj, hT2c, hT0c]
      intro a ha; rw [← himg] at ha; exact Finset.mem_image.mp ha
    let σ : Fin 14 → Fin 14 := fun a => if h : a ∈ T₀ then (hτ_surj a h).choose else a
    have hσ_mem : ∀ a ∈ T₀, σ a ∈ T₂ := fun a ha => by simp only [σ, dif_pos ha]; exact (hτ_surj a ha).choose_spec.1
    have hσ_cl : ∀ a ∈ T₀, pairSlack f a (σ a) = 0 := fun a ha => by
      simp only [σ, dif_pos ha]
      have hspec := (hτ_surj a ha).choose_spec
      simpa [hspec.2] using hτ_cl _ hspec.1
    have hσ_inj : Set.InjOn σ (T₀ : Set (Fin 14)) := by
      intro a₁ ha1 a₂ ha2 hEq
      have ha1' : a₁ ∈ T₀ := ha1
      have ha2' : a₂ ∈ T₀ := ha2
      have h1' : τ (σ a₁) = a₁ := by dsimp only [σ]; rw [dif_pos ha1']; exact (hτ_surj a₁ ha1').choose_spec.2
      have h2' : τ (σ a₂) = a₂ := by dsimp only [σ]; rw [dif_pos ha2']; exact (hτ_surj a₂ ha2').choose_spec.2
      rw [← h1', ← h2', hEq]
    -- Every `b ∈ T₂` has `P₇` (`2` isolated partners) + `2` sets of `A5_I` (`4 + 4`), so pairwise disjoint remainders!
    have hb_tight : ∀ b ∈ T₂,
        (∀ U ∈ anom.filter (fun T => b ∈ T), ∀ V ∈ anom.filter (fun T => b ∈ T),
          U ≠ V → Disjoint ((U ∩ I).erase b) ((V ∩ I).erase b)) ∧
        (A5_I.filter (fun P => b ∈ P)).card = 2 := by
      intro b hb2
      have hbI : b ∈ I := (Finset.mem_inter.mp hb2).2
      have hbP7 : b ∈ P₇ := (Finset.mem_inter.mp hb2).1
      have hb_notT0 : b ∉ T₀ := Finset.disjoint_right.mp hD12 hb2
      have hb_A5I : (A5_I.filter (fun P => b ∈ P)).card = 2 := by
        have hflt : (anom.filter (fun T => b ∈ T)).erase P₇ = A5_I.filter (fun P => b ∈ P) := by
          ext P; simp only [Finset.mem_erase, Finset.mem_filter]; constructor
          · rintro ⟨hne, hPA, hbP⟩; rw [← hAun, Finset.mem_union] at hPA
            rcases hPA with h3 | h5
            · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at hbP; exact absurd hbP hb_notT0
            · by_cases hm : P ∈ A5_I
              · exact ⟨hm, hbP⟩
              · exfalso; have : P ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
                rw [hP7Eq, Finset.mem_singleton] at this; exact hne this
          · rintro ⟨hPm, hbP⟩
            exact ⟨fun h => by rw [h] at hPm; exact (Finset.mem_sdiff.mp hP7m).2 hPm,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hPm).1).1, hbP⟩
        rw [← hflt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hP7A, hbP7⟩), hdeg_eq3 b hbI]
      have hbi_eq : (I.erase b).filter (fun j => ∃ T ∈ anom, b ∈ T ∧ j ∈ T) =
          (anom.filter (fun T => b ∈ T)).biUnion (fun T => (T ∩ I).erase b) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hjb, hjI⟩, T, hTA, hbT, hjT⟩; exact ⟨T, ⟨hTA, hbT⟩, hjb, hjT, hjI⟩
        · rintro ⟨T, ⟨hTA, hbT⟩, hjb, hjT, hjI⟩; exact ⟨⟨hjb, hjI⟩, T, hTA, hbT, hjT⟩
      have hsum10 : ∑ T ∈ anom.filter (fun T => b ∈ T), ((T ∩ I).erase b).card = 10 := by
        have hadd := Finset.add_sum_erase (anom.filter (fun T => b ∈ T)) (fun T => ((T ∩ I).erase b).card)
          (Finset.mem_filter.mpr ⟨hP7A, hbP7⟩)
        have hflt : (anom.filter (fun T => b ∈ T)).erase P₇ = A5_I.filter (fun P => b ∈ P) := by
          ext P; simp only [Finset.mem_erase, Finset.mem_filter]; constructor
          · rintro ⟨hne, hPA, hbP⟩; rw [← hAun, Finset.mem_union] at hPA
            rcases hPA with h3 | h5
            · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at hbP; exact absurd hbP hb_notT0
            · by_cases hm : P ∈ A5_I
              · exact ⟨hm, hbP⟩
              · exfalso; have : P ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
                rw [hP7Eq, Finset.mem_singleton] at this; exact hne this
          · rintro ⟨hPm, hbP⟩
            exact ⟨fun h => by rw [h] at hPm; exact (Finset.mem_sdiff.mp hP7m).2 hPm,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hPm).1).1, hbP⟩
        rw [hflt, Finset.card_erase_of_mem hb2, hT2c] at hadd
        have s5 : ∑ P ∈ A5_I.filter (fun P => b ∈ P), ((P ∩ I).erase b).card = 8 := by
          have hv : ∀ P ∈ A5_I.filter (fun P => b ∈ P), ((P ∩ I).erase b).card = 4 := by
            intro P hP
            have hPI : P ∩ I = P := Finset.inter_eq_left.mpr (hA5I_sub_I P (Finset.mem_filter.mp hP).1)
            rw [hPI, Finset.card_erase_of_mem (Finset.mem_filter.mp hP).2,
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).2.1]
          rw [Finset.sum_congr rfl hv, Finset.sum_const, smul_eq_mul, hb_A5I]
        omega
      refine ⟨?_, hb_A5I⟩
      intro U hU V hV hUV
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨y, hyU, hyV⟩ := hnd
      have hge10 := hcov_ge10 b hbI
      have hsub1 : (anom.filter (fun T => b ∈ T)).biUnion (fun T => (T ∩ I).erase b) =
          ((U ∩ I).erase b) ∪ ((anom.filter (fun T => b ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase b) := by
        conv_lhs => rw [← Finset.insert_erase hU]
        rw [Finset.biUnion_insert]
      have hy_in2 : y ∈ ((anom.filter (fun T => b ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase b) :=
        Finset.mem_biUnion.mpr ⟨V, Finset.mem_erase.mpr ⟨hUV.symm, hV⟩, hyV⟩
      have hinter_pos : 0 < (((U ∩ I).erase b) ∩ ((anom.filter (fun T => b ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase b)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyU, hy_in2⟩⟩
      have hcu := Finset.card_union_add_card_inter ((U ∩ I).erase b)
        (((anom.filter (fun T => b ∈ T)).erase U).biUnion (fun T => (T ∩ I).erase b))
      rw [← hsub1, ← hbi_eq] at hcu
      have hle2 := Finset.card_biUnion_le (s := (anom.filter (fun T => b ∈ T)).erase U) (t := fun T => (T ∩ I).erase b)
      have hsum_er := Finset.add_sum_erase (anom.filter (fun T => b ∈ T)) (fun T => ((T ∩ I).erase b).card) hU
      omega
    -- Hence `|P ∩ T₂| = 1` and `|P ∩ W| = 3` for all `P ∈ A5_I`!
    have hP2_le1 : ∀ P ∈ A5_I, (P ∩ T₂).card ≤ 1 := by
      intro P hP; by_contra hgt; push_neg at hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      have hx2 := (Finset.mem_inter.mp hx).2; have hy2 := (Finset.mem_inter.mp hy).2
      have hxP := (Finset.mem_inter.mp hx).1; have hyP := (Finset.mem_inter.mp hy).1
      have hPA : P ∈ anom := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
      have hPne : P ≠ P₇ := fun h => by rw [h] at hP; exact (Finset.mem_sdiff.mp hP7m).2 hP
      have hdj := (hb_tight x hx2).1 P (Finset.mem_filter.mpr ⟨hPA, hxP⟩) P₇
        (Finset.mem_filter.mpr ⟨hP7A, (Finset.mem_inter.mp hx2).1⟩) hPne
      exact Finset.disjoint_left.mp hdj
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_inter.mpr ⟨hyP, (Finset.mem_inter.mp hy2).2⟩⟩)
        (Finset.mem_erase.mpr ⟨hxy.symm, hy2⟩)
    have hP2 : ∀ P ∈ A5_I, (P ∩ T₂).card = 1 := by
      have hdc : ∑ P ∈ A5_I, (P ∩ T₂).card = 6 := by
        have h1 : ∑ P ∈ A5_I, (P ∩ T₂).card = ∑ b ∈ T₂, (A5_I.filter (fun P => b ∈ P)).card := by
          have hr : ∀ P ∈ A5_I, (P ∩ T₂).card = ∑ b ∈ T₂, if b ∈ P then 1 else 0 := by
            intro P _
            have hflt : T₂.filter (fun b => b ∈ P) = P ∩ T₂ := by
              ext b; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
            rw [← Finset.card_filter, hflt]
          rw [Finset.sum_congr rfl hr, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _; rw [Finset.card_filter]
        rw [h1, Finset.sum_congr rfl (fun b hb => (hb_tight b hb).2), Finset.sum_const, smul_eq_mul, hT2c]
      intro P hP; by_contra hne
      have hlt : (P ∩ T₂).card < 1 := lt_of_le_of_ne (hP2_le1 P hP) hne
      have hls := Finset.sum_lt_sum hP2_le1 ⟨P, hP, hlt⟩
      rw [Finset.sum_const, smul_eq_mul, hA5I_card] at hls; omega
    let W := I \ (T₀ ∪ T₂)
    have hUsubI : T₀ ∪ T₂ ⊆ I := Finset.union_subset hT0_sub_I Finset.inter_subset_right
    have hW6 : W.card = 6 := by
      rw [Finset.card_sdiff_of_subset hUsubI, hI12, Finset.card_union_of_disjoint hD12, hT0c, hT2c]
    have hD1W : Disjoint T₀ W := Finset.disjoint_left.mpr (fun x h1' hW' => (Finset.mem_sdiff.mp hW').2 (Finset.mem_union_left _ h1'))
    have hD2W : Disjoint T₂ W := Finset.disjoint_left.mpr (fun x h2' hW' => (Finset.mem_sdiff.mp hW').2 (Finset.mem_union_right _ h2'))
    have hPW3 : ∀ P ∈ A5_I, (P ∩ W).card = 3 := by
      intro P hP
      have hPI := hA5I_sub_I P hP
      have hsplit : (P ∩ T₀) ∪ (P ∩ T₂) ∪ (P ∩ W) = P := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, W, Finset.mem_sdiff]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hxP; by_cases h1' : x ∈ T₀
          · exact Or.inl (Or.inl ⟨hxP, h1'⟩)
          · by_cases h2' : x ∈ T₂
            · exact Or.inl (Or.inr ⟨hxP, h2'⟩)
            · exact Or.inr ⟨hxP, hPI hxP, by simp [h1', h2']⟩
      have hd12 : Disjoint (P ∩ T₀) (P ∩ T₂) := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hD12
      have hd12W : Disjoint ((P ∩ T₀) ∪ (P ∩ T₂)) (P ∩ W) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hD1W,
               Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hD2W⟩
      have hc := Finset.card_union_of_disjoint hd12W
      rw [hsplit, Finset.card_union_of_disjoint hd12, hA5I_inter1 P hP, hP2 P hP,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1] at hc
      omega
    have hσ_miss : ∀ a ∈ T₀, ∀ P ∈ A5_I, ¬ (a ∈ P ∧ σ a ∈ P) := fun a ha P hP =>
      (pairSlack_eq_zero_iff_no_anom f a (σ a)).mp (hσ_cl a ha) P (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
    have huniq_pair : ∀ P₁ ∈ A5_I, ∀ P₂ ∈ A5_I, ∀ a ∈ T₀, ∀ b ∈ T₂,
        a ∈ P₁ → b ∈ P₁ → a ∈ P₂ → b ∈ P₂ → P₁ = P₂ := by
      intro P₁ hP1m P₂ hP2m a ha0 b hb2 haP1 hbP1 haP2 hbP2; by_contra hne
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hD12 ha0 (h ▸ hb2)
      have hdj := (ha_tight a ha0 (hT0_sub_I ha0)).2.2.1 P₁
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hP1m).1).1, haP1⟩) P₂
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hP2m).1).1, haP2⟩) hne
      exact Finset.disjoint_left.mp hdj (Finset.mem_erase.mpr ⟨hab.symm, hbP1⟩) (Finset.mem_erase.mpr ⟨hab.symm, hbP2⟩)
    have hw_deg : ∀ w ∈ W, (A5_I.filter (fun P => w ∈ P)).card = 3 := by
      intro w hw
      have hwI : w ∈ I := (Finset.mem_sdiff.mp hw).1
      have hw0 : w ∉ T₀ := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
      have hwP7 : w ∉ P₇ := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hwI⟩))
      have hflt : A5_I.filter (fun P => w ∈ P) = anom.filter (fun P => w ∈ P) := by
        ext P; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hPm, hwP⟩; exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hPm).1).1, hwP⟩
        · rintro ⟨hPA, hwP⟩; rw [← hAun, Finset.mem_union] at hPA
          rcases hPA with h3 | h5
          · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at hwP; exact absurd hwP hw0
          · by_cases hm : P ∈ A5_I
            · exact ⟨hm, hwP⟩
            · exfalso; have : P ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
              rw [hP7Eq, Finset.mem_singleton] at this; rw [this] at hwP; exact hwP7 hwP
      rw [hflt]; exact hdeg_eq3 w hwI
    have hw_cov1 : ∀ w ∈ W, ∀ a ∈ T₀, ∃ P ∈ A5_I, w ∈ P ∧ a ∈ P := by
      intro w hw a ha0
      have hps_ne0 : pairSlack f a w ≠ 0 := by
        intro hcl; have hb2 := hσ_mem a ha0
        exact hbranchB a (σ a) w
          (fun h => Finset.disjoint_left.mp hD12 ha0 (h ▸ hb2))
          (fun h => Finset.disjoint_left.mp hD1W ha0 (h ▸ hw))
          (fun h => Finset.disjoint_left.mp hD2W hb2 (h ▸ hw))
          (Finset.mem_filter.mp (hT0_sub_I ha0)).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hb2).2).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2 ⟨hσ_cl a ha0, hcl⟩
      have hex : ∃ T ∈ anom, a ∈ T ∧ w ∈ T := by
        by_contra hnone; push_neg at hnone
        exact hps_ne0 ((pairSlack_eq_zero_iff_no_anom f a w).mpr (fun T hT ⟨ha, hw'⟩ => hnone T hT ha hw'))
      obtain ⟨T, hTA, haT, hwT⟩ := hex; rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at hwT
        exact absurd hwT (fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h))
      · by_cases hm : T ∈ A5_I
        · exact ⟨T, hm, hwT, haT⟩
        · exfalso; have : T ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
          rw [hP7Eq, Finset.mem_singleton] at this; rw [this] at haT
          exact Finset.disjoint_left.mp hP7_disj_T0 haT ha0
    have hw_cov2 : ∀ w ∈ W, ∀ b ∈ T₂, ∃ P ∈ A5_I, w ∈ P ∧ b ∈ P := by
      intro w hw b hb2
      have ha0 := hτ_mem b hb2
      have hps_ne0 : pairSlack f b w ≠ 0 := by
        intro hcl
        have hcl1 : pairSlack f b (τ b) = 0 := by rw [pairSlack_comm]; exact hτ_cl b hb2
        exact hbranchB b (τ b) w
          (fun h => Finset.disjoint_left.mp hD12 ha0 (h ▸ hb2))
          (fun h => Finset.disjoint_left.mp hD2W hb2 (h ▸ hw))
          (fun h => Finset.disjoint_left.mp hD1W ha0 (h ▸ hw))
          (Finset.mem_filter.mp (Finset.mem_inter.mp hb2).2).2
          (Finset.mem_filter.mp (hT0_sub_I ha0)).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2 ⟨hcl1, hcl⟩
      have hex : ∃ T ∈ anom, b ∈ T ∧ w ∈ T := by
        by_contra hnone; push_neg at hnone
        exact hps_ne0 ((pairSlack_eq_zero_iff_no_anom f b w).mpr (fun T hT ⟨hb, hw'⟩ => hnone T hT hb hw'))
      obtain ⟨T, hTA, hbT, hwT⟩ := hex; rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at hwT
        exact absurd hwT (fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h))
      · by_cases hm : T ∈ A5_I
        · exact ⟨T, hm, hwT, hbT⟩
        · exfalso; have : T ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
          rw [hP7Eq, Finset.mem_singleton] at this; rw [this] at hwT
          exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwT, (Finset.mem_sdiff.mp hw).1⟩))
    obtain ⟨w₀, hw₀W, u₁, hu1W, u₂, hu2W, _, _, hw01, hw02, _, hu12, _, _, hno1, hno2, _⟩ :=
      c6_derangement_three_uncovered_partners T₀ T₂ W A5_I hT0c hT2c hW6 hD12 hD1W hD2W hA5I_card
        hA5I_inter1 hP2 hPW3 σ hσ_mem hσ_inj hσ_miss huniq_pair hw_deg hw_cov1 hw_cov2
    have hcl_W : ∀ u ∈ W, (∀ P ∈ A5_I, ¬ (w₀ ∈ P ∧ u ∈ P)) → pairSlack f w₀ u = 0 := by
      intro u huW hno
      refine (pairSlack_eq_zero_iff_no_anom f w₀ u).mpr (fun T hTA ⟨h1', h2'⟩ => ?_)
      change T ∈ anom at hTA
      rw [← hAun, Finset.mem_union] at hTA
      rcases hTA with h3 | h5
      · rw [hA3eq, Finset.mem_singleton] at h3; rw [h3] at h1'
        exact (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_union_left _ h1')
      · by_cases hm : T ∈ A5_I
        · exact hno T hm ⟨h1', h2'⟩
        · have : T ∈ A5all \ A5_I := Finset.mem_sdiff.mpr ⟨h5, hm⟩
          rw [hP7Eq, Finset.mem_singleton] at this; rw [this] at h1'
          exact (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1', (Finset.mem_sdiff.mp hw₀W).1⟩))
    exact hbranchB w₀ u₁ u₂ hw01 hw02 hu12
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₀W).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu1W).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu2W).1).2 ⟨hcl_W u₁ hu1W hno1, hcl_W u₂ hu2W hno2⟩
  -- Now `(n_1, n_3, p, q) = (0, 0, 0, 8)`!
  have hq8 : (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card = 8 := by omega
  have hanom_all5 : ∀ T ∈ anom, T.card = 5 ∧ zCoeff f T = -1 := by
    intro T hT
    have hsub : anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1) = anom :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    rw [← hsub] at hT; exact (Finset.mem_filter.mp hT).2
  -- Step 2: Exact Fourier coefficient counts (`10*(+1), 4*(+2), 108*(-1), 8*(-1), 114*(+1), |C_5^odd| = 122`)!
  let S1 := Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))
  let S3 := Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))
  let S5 := Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))
  have hA0_zero : layerA f 0 = 0 := by
    rw [layerA_zero]
    exact zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by simp) ⟨0, rfl⟩
  have hS13_zero : layerTrueCard f 13 = 0 := by
    unfold layerTrueCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hw13, hfx⟩
    have hcomp_wt : (Finset.univ.filter (fun i : Fin 14 => (!x i) = true)).card = 1 := by
      have hd : Disjoint (Finset.univ.filter (fun i : Fin 14 => (!x i) = true))
          (Finset.univ.filter (fun i : Fin 14 => x i = true)) := by
        rw [Finset.disjoint_left]; intro i ha hb
        have h1' := (Finset.mem_filter.mp ha).2; have h2' := (Finset.mem_filter.mp hb).2
        rw [h2'] at h1'; cases h1'
      have hu : Finset.univ.filter (fun i : Fin 14 => (!x i) = true) ∪
          Finset.univ.filter (fun i : Fin 14 => x i = true) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases x i <;> simp
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin, hw13] at hc; omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcomp_wt
    have hcx : (fun j => !x j) = (fun j => decide (j = k)) := by
      funext j
      have hm : j ∈ Finset.univ.filter (fun i : Fin 14 => (!x i) = true) ↔ j = k := by
        rw [hk, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      cases hxj : !x j
      · have hne : j ≠ k := fun h => by rw [← hm] at h; rw [hxj] at h; cases h
        simp [hne]
      · simp [hm.mp hxj]
    have hft := hsd x; rw [hcx, h1 k, hfx] at hft; cases hft
  have hA_vals := moment_identities_deg5_dim14 f hdeg h0 h1
  dsimp only at hA_vals
  have hA1 : ∑ T ∈ S1, zCoeff f T = 18 := by
    have := hA_vals.1; rw [hs2, hA0_zero, hS13_zero] at this; unfold layerA at this
    change ∑ T ∈ S1, zCoeff f T = _ at this; omega
  have hA3 : ∑ T ∈ S3, zCoeff f T = -108 := by
    have := hA_vals.2.2.1; rw [hs2, hA0_zero] at this; unfold layerA at this
    change ∑ T ∈ S3, zCoeff f T = _ at this; omega
  have hA5 : ∑ T ∈ S5, zCoeff f T = 106 := by
    have := hA_vals.2.2.2.2; rw [hs2, hA0_zero, hS13_zero] at this; unfold layerA at this
    change ∑ T ∈ S5, zCoeff f T = _ at this; omega
  have hS1_rng : ∀ T ∈ S1, zCoeff f T = 1 ∨ zCoeff f T = 2 := by
    intro T hT
    have hT1 : T.card = 1 := (Finset.mem_powersetCard.mp hT).2
    have hcs0 : coeffSlack f T = 0 := by
      by_contra hne
      have hTA : T ∈ anom := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hne⟩
      have := (hanom_all5 T hTA).1; omega
    unfold coeffSlack at hcs0; simp only [hT1] at hcs0
    rcases mul_eq_zero.mp hcs0 with h | h <;> [left; right] <;> omega
  have hS1_card : S1.card = 14 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hS1_1_2 : (S1.filter (fun T => zCoeff f T = 1)).card = 10 ∧ (S1.filter (fun T => zCoeff f T = 2)).card = 4 := by
    have hd : Disjoint (S1.filter (fun T => zCoeff f T = 1)) (S1.filter (fun T => zCoeff f T = 2)) := by
      rw [Finset.disjoint_left]; intro T h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hu : S1.filter (fun T => zCoeff f T = 1) ∪ S1.filter (fun T => zCoeff f T = 2) = S1 := by
      ext T; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hS1_rng T h with h1' | h2' <;> [left; right] <;> exact ⟨h, by assumption⟩
    have hc := Finset.card_union_of_disjoint hd; rw [hu, hS1_card] at hc
    have hsum := hA1; rw [← hu, Finset.sum_union hd] at hsum
    rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
    omega
  have hS3_rng : ∀ T ∈ S3, zCoeff f T = -1 ∨ zCoeff f T = 0 := by
    intro T hT
    have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
    have hcs0 : coeffSlack f T = 0 := by
      by_contra hne
      have hTA : T ∈ anom := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hne⟩
      have := (hanom_all5 T hTA).1; omega
    unfold coeffSlack at hcs0; simp only [hT3] at hcs0
    rcases mul_eq_zero.mp hcs0 with h | h <;> [right; left] <;> omega
  have hS3_108 : (S3.filter (fun T => zCoeff f T = -1)).card = 108 := by
    have hd : Disjoint (S3.filter (fun T => zCoeff f T = -1)) (S3.filter (fun T => zCoeff f T = 0)) := by
      rw [Finset.disjoint_left]; intro T h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hu : S3.filter (fun T => zCoeff f T = -1) ∪ S3.filter (fun T => zCoeff f T = 0) = S3 := by
      ext T; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hS3_rng T h with h1' | h2' <;> [left; right] <;> exact ⟨h, by assumption⟩
    have hsum := hA3; rw [← hu, Finset.sum_union hd] at hsum
    rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
    omega
  have hS5_rng : ∀ T ∈ S5, zCoeff f T = -1 ∨ zCoeff f T = 0 ∨ zCoeff f T = 1 := by
    intro T hT
    have hT5 : T.card = 5 := (Finset.mem_powersetCard.mp hT).2
    by_cases hcs : coeffSlack f T = 0
    · unfold coeffSlack at hcs; simp only [hT5] at hcs
      rcases mul_eq_zero.mp hcs with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by omega))
    · have hTA : T ∈ anom := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hcs⟩
      exact Or.inl (hanom_all5 T hTA).2
  have hS5_neg8 : (S5.filter (fun T => zCoeff f T = -1)).card = 8 := by
    have heq : S5.filter (fun T => zCoeff f T = -1) = anom := by
      ext T; simp only [S5, anom, subsetsLe5, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_univ]
      constructor
      · rintro ⟨hT5, hzm1⟩; refine ⟨by omega, ?_⟩; unfold coeffSlack; simp only [hT5, hzm1]; norm_num
      · intro hTA; exact hanom_all5 T (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTA.1⟩, hTA.2⟩)
    rw [heq, hanom8]
  have hS5_pos114 : (S5.filter (fun T => zCoeff f T = 1)).card = 114 := by
    let Fneg := S5.filter (fun T => zCoeff f T = -1)
    let Fzero := S5.filter (fun T => zCoeff f T = 0)
    let Fpos := S5.filter (fun T => zCoeff f T = 1)
    have hd1 : Disjoint Fneg Fzero := by rw [Finset.disjoint_left]; intro T h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hd2 : Disjoint (Fneg ∪ Fzero) Fpos := by
      rw [Finset.disjoint_union_left]; constructor
      · rw [Finset.disjoint_left]; intro T h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
      · rw [Finset.disjoint_left]; intro T h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hu : (Fneg ∪ Fzero) ∪ Fpos = S5 := by
      ext T; simp only [Fneg, Fzero, Fpos, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases hS5_rng T h with hm1 | hz | hp1
        · exact Or.inl (Or.inl ⟨h, hm1⟩)
        · exact Or.inl (Or.inr ⟨h, hz⟩)
        · exact Or.inr ⟨h, hp1⟩
    have hsum := hA5; rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1] at hsum
    rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
    change Fneg.card = 8 at hS5_neg8
    dsimp only [Fneg, Fzero, Fpos] at hsum hS5_neg8
    omega
  have hS5_odd122 : (S5.filter (fun T => Odd (zCoeff f T))).card = 122 := by
    have hd : Disjoint (S5.filter (fun T => zCoeff f T = -1)) (S5.filter (fun T => zCoeff f T = 1)) := by
      rw [Finset.disjoint_left]; intro T h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hu : S5.filter (fun T => zCoeff f T = -1) ∪ S5.filter (fun T => zCoeff f T = 1) =
        S5.filter (fun T => Odd (zCoeff f T)) := by
      ext T; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, h1'⟩ | ⟨h, h2'⟩)
        · exact ⟨h, h1' ▸ ⟨-1, by norm_num⟩⟩
        · exact ⟨h, h2' ▸ ⟨0, by norm_num⟩⟩
      · rintro ⟨h, hodd⟩; rcases hS5_rng T h with hm1 | hz | hp1
        · exact Or.inl ⟨h, hm1⟩
        · exfalso; rw [hz] at hodd; rcases hodd with ⟨k, hk⟩; omega
        · exact Or.inr ⟨h, hp1⟩
    rw [← hu, Finset.card_union_of_disjoint hd, hS5_neg8, hS5_pos114]
  -- Step 3: Isolated `R_{ij} = 2` partner bounds: `N_2^I ≥ 47` and `≥ 10` isolated coords with `≥ 8` `R_{ij} = 2` partners!
  have hsumI_le38 : ∑ T ∈ anom, (T ∩ I).card ≤ 38 := by
    have h40 : ∑ T ∈ anom, T.card = 40 := by
      rw [Finset.sum_congr rfl (fun T hT => (hanom_all5 T hT).1), Finset.sum_const, smul_eq_mul, hanom8]
    have hadd : (∑ T ∈ anom, (T ∩ I).card) + (∑ T ∈ anom, (T ∩ D).card) = 40 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun T _ => hsplit_ID T), h40]
    omega
  -- For any `i ≠ j` in `I`, `pairSlack f i j = 2 * |{T ∈ anom : {i, j} ⊆ T}|`!
  have hps_eq_2cnt : ∀ i j : Fin 14, pairSlack f i j =
      2 * ((anom.filter (fun T => i ∈ T ∧ j ∈ T)).card : ℤ) := by
    intro i j; unfold pairSlack
    have hsub : ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), coeffSlack f T =
        ∑ T ∈ anom.filter (fun T => i ∈ T ∧ j ∈ T), coeffSlack f T := by
      symm; apply Finset.sum_subset
      · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTA, hi, hj⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hTA).1, hi, hj⟩
      · intro T hT hnot; by_contra hcs
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, hcs⟩,
          (Finset.mem_filter.mp hT).2⟩)
    rw [hsub, Finset.sum_congr rfl (fun T hT => hall_r2 T (Finset.mem_filter.mp hT).1),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound `L = ∑_{T ∈ anom} C(|T ∩ I|, 2) ≤ 73` using convexity: for `x ∈ [0, 5]`, `2 * C(x, 2) ≤ 7*x - 15`?
  -- Wait: check `2*C(x,2) = x*(x-1)`:
  --   x=5: 20, 7*5-15 = 20 (tight!)
  --   x=3: 6,  7*3-15 = 6  (tight!)
  --   x=4: 12, 7*4-15 = 13 (>= 12!)
  --   x=2: 2,  7*2-15 = -1 (fail! Wait: in `anom`, `|T ∩ D| ≤ |D| = 2`, so `|T ∩ I| = 5 - |T ∩ D| ≥ 3` ALWAYS!!)
  -- OH!! `|T ∩ I| ∈ {3, 4, 5}` ALWAYS!! So `2 * C(|T ∩ I|, 2) ≤ 7 * |T ∩ I| - 15` IS EXACTLY TIGHT AT `3` AND `5`!
  -- Sum over `8` blocks: `2 * L ≤ 7 * 38 - 8 * 15 = 266 - 120 = 146` => **`L ≤ 73` IN 3 LINES!!**
  let PI := Finset.powersetCard 2 I
  let N2set := PI.filter (fun e => ∃ i j, e = {i, j} ∧ i ≠ j ∧ pairSlack f i j = 2)
  have hL_le73 : ∑ T ∈ anom, Nat.choose (T ∩ I).card 2 ≤ 73 := by
    have hterm : ∀ T ∈ anom, 2 * Nat.choose (T ∩ I).card 2 + 15 ≤ 7 * (T ∩ I).card := by
      intro T hT
      have hT5 := (hanom_all5 T hT).1
      have hsp := hsplit_ID T
      have hTD : (T ∩ D).card ≤ 2 := hD2 ▸ Finset.card_le_card Finset.inter_subset_right
      have hlo : 3 ≤ (T ∩ I).card := by omega
      have hhi : (T ∩ I).card ≤ 5 := by omega
      interval_cases h : (T ∩ I).card <;> decide
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hanom8] at hsum
    omega
  -- Count covered pairs in `PI`: `|PI| = 66`, uncovered pairs form a matching (so `≤ 6`), hence `≥ 60` covered!
  have hN0_le6 : (PI.filter (fun e => ∀ T ∈ anom, ¬ (e ⊆ T))).card ≤ 6 := by
    let U0 := PI.filter (fun e => ∀ T ∈ anom, ¬ (e ⊆ T))
    have h2U0 : 2 * U0.card ≤ I.card := by
      have h1 : 2 * U0.card = ∑ e ∈ U0, e.card := by
        rw [Finset.sum_congr rfl (fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2),
            Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ e ∈ U0, e.card = ∑ i ∈ I, (U0.filter (fun e => i ∈ e)).card := by
        have hr : ∀ e ∈ U0, e.card = ∑ i ∈ I, if i ∈ e then 1 else 0 := by
          intro e he
          have heI : e ⊆ I := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
          have hflt : I.filter (fun i => i ∈ e) = e := by
            ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨heI h, h⟩⟩
          rw [← Finset.card_filter, hflt]
        rw [Finset.sum_congr rfl hr, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _; rw [Finset.card_filter]
      have hdeg_le1 : ∀ i ∈ I, (U0.filter (fun e => i ∈ e)).card ≤ 1 := by
        intro i hi; by_contra hgt; push_neg at hgt
        obtain ⟨e₁, he1, e₂, he2, he12⟩ := Finset.one_lt_card.mp hgt
        have h1m := Finset.mem_filter.mp he1; have h2m := Finset.mem_filter.mp he2
        have he1c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1m.1).1).2
        have he2c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2m.1).1).2
        have he1I := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1m.1).1).1
        have he2I := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2m.1).1).1
        obtain ⟨j, hjEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h1m.2, he1c] : (e₁.erase i).card = 1)
        obtain ⟨k, hkEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h2m.2, he2c] : (e₂.erase i).card = 1)
        have hje1 : j ∈ e₁.erase i := hjEq ▸ Finset.mem_singleton_self j
        have hke2 : k ∈ e₂.erase i := hkEq ▸ Finset.mem_singleton_self k
        have he1_eq : e₁ = {i, j} := by
          rw [← Finset.insert_erase h1m.2, hjEq]
        have he2_eq : e₂ = {i, k} := by
          rw [← Finset.insert_erase h2m.2, hkEq]
        have hjk : j ≠ k := fun h => he12 (by rw [he1_eq, he2_eq, h])
        have hcl1 : pairSlack f i j = 0 := (pairSlack_eq_zero_iff_no_anom f i j).mpr (fun T hTA ⟨hiT, hjT⟩ =>
          (Finset.mem_filter.mp h1m.1).2 T hTA (by rw [he1_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption))
        have hcl2 : pairSlack f i k = 0 := (pairSlack_eq_zero_iff_no_anom f i k).mpr (fun T hTA ⟨hiT, hkT⟩ =>
          (Finset.mem_filter.mp h2m.1).2 T hTA (by rw [he2_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption))
        exact hbranchB i j k (Finset.mem_erase.mp hje1).1.symm (Finset.mem_erase.mp hke2).1.symm hjk
          (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp (he1I (Finset.mem_erase.mp hje1).2)).2
          (Finset.mem_filter.mp (he2I (Finset.mem_erase.mp hke2).2)).2 ⟨hcl1, hcl2⟩
      rw [h1, h2]; exact le_trans (Finset.sum_le_sum hdeg_le1) (by simp)
    dsimp only [U0] at h2U0
    omega
  have hN2_ge47 : 47 ≤ N2set.card := by
    let covP := PI.filter (fun e => ∃ T ∈ anom, e ⊆ T)
    have hPI66 : PI.card = 66 := by rw [Finset.card_powersetCard, hI12]; decide
    have hcov60 : 60 ≤ covP.card := by
      have hd : Disjoint covP (PI.filter (fun e => ∀ T ∈ anom, ¬ (e ⊆ T))) := by
        rw [Finset.disjoint_left]; intro e h1' h2'
        obtain ⟨T, hTA, hsub⟩ := (Finset.mem_filter.mp h1').2
        exact (Finset.mem_filter.mp h2').2 T hTA hsub
      have hu : covP ∪ PI.filter (fun e => ∀ T ∈ anom, ¬ (e ⊆ T)) = PI := by
        ext e; simp only [covP, Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hx : ∃ T ∈ anom, e ⊆ T
          · exact Or.inl ⟨h, hx⟩
          · push_neg at hx; exact Or.inr ⟨h, hx⟩
      have := Finset.card_union_of_disjoint hd; rw [hu, hPI66] at this; omega
    -- `N2set = PI.filter (fun e => (anom.filter (e ⊆ ·)).card = 1)`
    have hN2_eq : N2set = PI.filter (fun e => (anom.filter (fun T => e ⊆ T)).card = 1) := by
      ext e; simp only [N2set, Finset.mem_filter]; constructor
      · rintro ⟨hePI, i, j, rfl, hij, hps2⟩
        refine ⟨hePI, ?_⟩
        have hflt : anom.filter (fun T => ({i, j} : Finset (Fin 14)) ⊆ T) = anom.filter (fun T => i ∈ T ∧ j ∈ T) := by
          ext T; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hT, hs⟩; exact ⟨hT, hs (Finset.mem_insert_self i {j}), hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
          · rintro ⟨hT, hi, hj⟩; exact ⟨hT, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
        rw [hflt]; have := hps_eq_2cnt i j; omega
      · rintro ⟨hePI, hc1⟩
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hePI).2
        refine ⟨hePI, i, j, rfl, hij, ?_⟩
        have hflt : anom.filter (fun T => ({i, j} : Finset (Fin 14)) ⊆ T) = anom.filter (fun T => i ∈ T ∧ j ∈ T) := by
          ext T; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hT, hs⟩; exact ⟨hT, hs (Finset.mem_insert_self i {j}), hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
          · rintro ⟨hT, hi, hj⟩; exact ⟨hT, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
        rw [hps_eq_2cnt i j, ← hflt, hc1]; norm_num
    -- Double count: `∑_{e ∈ covP} deg(e) = ∑_{T ∈ anom} C(|T ∩ I|, 2) ≤ 73`,
    -- while `∑_{e ∈ covP} deg(e) ≥ 2 * |covP| - |N2set|`!
    have hdc_L : ∑ e ∈ covP, (anom.filter (fun T => e ⊆ T)).card = ∑ T ∈ anom, Nat.choose (T ∩ I).card 2 := by
      have h1 : ∑ e ∈ covP, (anom.filter (fun T => e ⊆ T)).card = ∑ e ∈ PI, (anom.filter (fun T => e ⊆ T)).card := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro e he hnot; simp only [covP, Finset.mem_filter, not_and] at hnot
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro T hTA hsub; exact hnot he ⟨T, hTA, hsub⟩
      rw [h1]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      rw [← Finset.card_filter]
      have hflt : PI.filter (fun e => e ⊆ T) = Finset.powersetCard 2 (T ∩ I) := by
        ext e; simp only [PI, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨heI, he2⟩, heT⟩; exact ⟨Finset.subset_inter heT heI, he2⟩
        · rintro ⟨heTI, he2⟩; exact ⟨⟨Finset.Subset.trans heTI Finset.inter_subset_right, he2⟩,
            Finset.Subset.trans heTI Finset.inter_subset_left⟩
      rw [hflt, Finset.card_powersetCard]
    have hlb : 2 * covP.card ≤ N2set.card + ∑ e ∈ covP, (anom.filter (fun T => e ⊆ T)).card := by
      have hterm : ∀ e ∈ covP, 2 ≤ (if e ∈ N2set then 1 else 0) + (anom.filter (fun T => e ⊆ T)).card := by
        intro e he
        obtain ⟨T, hTA, hsub⟩ := (Finset.mem_filter.mp he).2
        have hpos : 1 ≤ (anom.filter (fun T => e ⊆ T)).card := Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTA, hsub⟩⟩
        rw [hN2_eq]; by_cases hc1 : (anom.filter (fun T => e ⊆ T)).card = 1
        · have hm : e ∈ PI.filter (fun e => (anom.filter (fun T => e ⊆ T)).card = 1) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hc1⟩
          rw [if_pos hm, hc1]
        · have hnot : e ∉ PI.filter (fun e => (anom.filter (fun T => e ⊆ T)).card = 1) :=
            fun h => hc1 (Finset.mem_filter.mp h).2
          rw [if_neg hnot]; omega
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.card_filter] at hs
      have hsubN : N2set ⊆ covP := by
        rw [hN2_eq]; intro e he; rcases Finset.mem_filter.mp he with ⟨hePI, hc1⟩
        obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < (anom.filter (fun T => e ⊆ T)).card)
        exact Finset.mem_filter.mpr ⟨hePI, T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
      have hfltN : covP.filter (fun e => e ∈ N2set) = N2set := by
        ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsubN h
      rw [hfltN] at hs; omega
    omega
  -- Step 4: At least `10` isolated coordinates have `deg_{anom}(i) = 3`, and EVERY such `i` has `≥ 8` `R_{ij} = 2` partners!
  have h10_deg3 : 10 ≤ (I.filter (fun i => (anom.filter (fun T => i ∈ T)).card = 3)).card := by
    let I3 := I.filter (fun i => (anom.filter (fun T => i ∈ T)).card = 3)
    let I4 := I.filter (fun i => ¬ (anom.filter (fun T => i ∈ T)).card = 3)
    have hd : Disjoint I3 I4 := by
      rw [Finset.disjoint_left]; intro i h1' h2'; exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1').2
    have hu : I3 ∪ I4 = I := by
      ext i; simp only [I3, I4, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h3 : (anom.filter (fun T => i ∈ T)).card = 3
        · exact Or.inl ⟨h, h3⟩
        · exact Or.inr ⟨h, h3⟩
    have hc := Finset.card_union_of_disjoint hd; rw [hu, hI12] at hc
    have hdc : ∑ i ∈ I, (anom.filter (fun T => i ∈ T)).card = ∑ T ∈ anom, (T ∩ I).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      have hflt : I.filter (fun i => i ∈ T) = T ∩ I := by
        ext i; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [← Finset.card_filter, hflt]
    have hdc' : (∑ i ∈ I3, (anom.filter (fun T => i ∈ T)).card) +
        (∑ i ∈ I4, (anom.filter (fun T => i ∈ T)).card) = ∑ T ∈ anom, (T ∩ I).card := by
      rw [← Finset.sum_union hd, hu]; exact hdc
    have s3 : ∑ i ∈ I3, (anom.filter (fun T => i ∈ T)).card = 3 * I3.card := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have s4 : 4 * I4.card ≤ ∑ i ∈ I4, (anom.filter (fun T => i ∈ T)).card := by
      calc 4 * I4.card = ∑ _i ∈ I4, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun i hi => by
            have hge := hdeg_ge3 i (Finset.mem_filter.mp hi).1
            have hne := (Finset.mem_filter.mp hi).2; omega)
    change 10 ≤ I3.card
    omega
  have h10_ge8 : 10 ≤ (I.filter (fun i => 8 ≤ ((I.erase i).filter (fun j => pairSlack f i j = 2)).card)).card := by
    refine le_trans h10_deg3 (Finset.card_le_card ?_)
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hdeg3⟩
    refine Finset.mem_filter.mpr ⟨hiI, ?_⟩
    let covi := (I.erase i).filter (fun j => ∃ T ∈ anom, i ∈ T ∧ j ∈ T)
    let r2i := (I.erase i).filter (fun j => pairSlack f i j = 2)
    have hcov10 := hcov_ge10 i hiI
    -- Sum of incidences `∑_{j ∈ covi} |{T ∈ anom : i ∈ T ∧ j ∈ T}| ≤ 3 * 4 = 12`!
    have hsum_le12 : ∑ j ∈ covi, (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card ≤ 12 := by
      have h1 : ∑ j ∈ covi, (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card ≤
          ∑ j ∈ I.erase i, (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 : ∑ j ∈ I.erase i, (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card =
          ∑ T ∈ anom.filter (fun T => i ∈ T), ((T ∩ I).erase i).card := by
        have hr : ∀ j ∈ I.erase i, (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card =
            ∑ T ∈ anom.filter (fun T => i ∈ T), if j ∈ T then 1 else 0 := by
          intro j _
          have hflt : (anom.filter (fun T => i ∈ T)).filter (fun T => j ∈ T) =
              anom.filter (fun T => i ∈ T ∧ j ∈ T) := by
            ext T; simp only [Finset.mem_filter, and_assoc]
          rw [← Finset.card_filter, hflt]
        rw [Finset.sum_congr rfl hr, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _
        have hflt : (I.erase i).filter (fun j => j ∈ T) = (T ∩ I).erase i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
          exact ⟨fun ⟨⟨hne, hjI⟩, hjT⟩ => ⟨hne, hjT, hjI⟩, fun ⟨hne, hjT, hjI⟩ => ⟨⟨hne, hjI⟩, hjT⟩⟩
        rw [← Finset.card_filter, hflt]
      have h3 : ∑ T ∈ anom.filter (fun T => i ∈ T), ((T ∩ I).erase i).card ≤ 12 := by
        calc ∑ T ∈ anom.filter (fun T => i ∈ T), ((T ∩ I).erase i).card
            ≤ ∑ _T ∈ anom.filter (fun T => i ∈ T), 4 := Finset.sum_le_sum (fun T hT => by
                have hTm := Finset.mem_filter.mp hT
                have h5 := (hanom_all5 T hTm.1).1
                rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hTm.2, hiI⟩)]
                have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := I)); omega)
          _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hdeg3]
      omega
    have hlb : 2 * covi.card ≤ r2i.card + ∑ j ∈ covi, (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card := by
      have hterm : ∀ j ∈ covi, 2 ≤ (if j ∈ r2i then 1 else 0) + (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card := by
        intro j hj
        obtain ⟨T, hTA, hiT, hjT⟩ := (Finset.mem_filter.mp hj).2
        have hpos : 1 ≤ (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card :=
          Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTA, hiT, hjT⟩⟩
        by_cases hc1 : (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card = 1
        · have hm : j ∈ r2i := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, by rw [hps_eq_2cnt i j, hc1]; norm_num⟩
          rw [if_pos hm, hc1]
        · rw [if_neg (fun hm => by have := (Finset.mem_filter.mp hm).2; rw [hps_eq_2cnt i j] at this; omega)]; omega
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.card_filter] at hs
      have hsubr : r2i ⊆ covi := by
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjer, hps2⟩
        have hpos : 0 < (anom.filter (fun T => i ∈ T ∧ j ∈ T)).card := by rw [hps_eq_2cnt i j] at hps2; omega
        obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
        exact Finset.mem_filter.mpr ⟨hjer, T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
      have hfltr : covi.filter (fun j => j ∈ r2i) = r2i := by
        ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsubr h
      rw [hfltr] at hs; omega
    dsimp only [covi, r2i] at hsum_le12 hlb
    omega
  exact ⟨hn1_0, hn3_zero, hp_0, hq8, hS1_1_2.1, hS1_1_2.2, hS3_108, hS5_neg8, hS5_pos114,
    hS5_odd122, hN2_ge47, h10_ge8⟩

/-! ### Part 4: Exact Fourier Booleanity Convolution & Mod-2 Parity (Universal `(14, 5)`) -/

/-- **Exact Fourier Booleanity Convolution & Mod-2 Parity (`M4`)**:
For every degree-`≤ 5` Boolean function `f : {0,1}^{14} → {0,1}` and every nonempty `U ⊆ Fin 14`:
1. **Exact integer convolution**: `∑_{T ∈ subsetsLe5} z_T · (if |T ∆ U| ≤ 5 then z_{T ∆ U} else 0) = 0`.
2. **Mod-2 unordered-pair parity**: the number of unordered pairs `{A, B}` of odd-coefficient
   supports (`|A| ≤ 5, |B| ≤ 5, Odd (z_A), Odd (z_B)`) with `A ∆ B = U` is **even**.
3. **Weight-10 exact & mod-2 specialization (`|U| = 10`)**:
   - Exact signed sum over disjoint 5-sets: `∑_{A ⊆ U, |A| = 5} z_A · z_{U \ A} = 0`.
   - Mod-2 unordered-pair parity: the number of unordered disjoint partitions `{A, B}` of `U`
     into two odd degree-5 supports (`|A| = |B| = 5, A ⊔ B = U`) is **even**.
   - **Hitting-Set Intersecting Corollary**: if `∀ A ⊆ U, |A| = 5 → 0 ≤ z_A` (e.g., `[14] \ U`
     hits all negative degree-5 anomalies), then NO disjoint 5-sets `A ⊔ B = U` can both have
     nonzero `z_A, z_B`. -/
theorem fourier_booleanity_convolution_exact_and_mod2_parity_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      ∀ U : Finset (Fin 14), U ≠ ∅ →
        let oddSupp := subsetsLe5.filter (fun T => Odd (zCoeff f T))
        let oddPairsU := (Finset.powersetCard 2 oddSupp).filter (fun P =>
          ∃ A B, P = {A, B} ∧ A ≠ B ∧ symmDiff A B = U)
        (∑ T ∈ subsetsLe5,
          zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0)) = 0 ∧
        Even oddPairsU.card ∧
        (U.card = 10 →
          let S5U := Finset.powersetCard 5 U
          let odd5U := S5U.filter (fun A => Odd (zCoeff f A))
          let odd5PairsU := (Finset.powersetCard 2 odd5U).filter (fun P =>
            ∃ A B, P = {A, B} ∧ Disjoint A B ∧ A ∪ B = U)
          (∑ A ∈ S5U, zCoeff f A * zCoeff f (U \ A)) = 0 ∧
          Even odd5PairsU.card ∧
          ((∀ A ∈ S5U, 0 ≤ zCoeff f A) →
            ∀ A ∈ S5U, zCoeff f A = 0 ∨ zCoeff f (U \ A) = 0)) := by
  classical
  intro f hdeg U hUne
  dsimp only
  -- Step 1: Exact integer convolution from `∑ x, (16 * hInt f x)^2 * walshSign U x = 0`!
  have hconv_exact :
      ∑ T ∈ subsetsLe5,
        zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0) = 0 := by
    have hlhs0 : ∑ x : Fin 14 → Bool, (16 * hInt f x) * (16 * hInt f x) * walshSign U x = 0 := by
      have hsq : ∀ x : Fin 14 → Bool,
          (16 * hInt f x) * (16 * hInt f x) * walshSign U x = 256 * walshSign U x := by
        intro x
        have h1 : (hInt f x) ^ 2 = 1 := hInt_sq f x
        calc (16 * hInt f x) * (16 * hInt f x) * walshSign U x
            = 256 * (hInt f x) ^ 2 * walshSign U x := by ring
          _ = 256 * walshSign U x := by rw [h1, mul_one]
      simp_rw [hsq, ← Finset.mul_sum, sum_walshSign, if_neg hUne, mul_zero]
    have hexp : ∀ x : Fin 14 → Bool,
        16 * hInt f x = ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T x := fun x =>
      walsh_expansion_deg5_dim14 f hdeg x
    have hcalc :
        ∑ x : Fin 14 → Bool, (16 * hInt f x) * (16 * hInt f x) * walshSign U x =
        (2 : ℤ) ^ 14 * ∑ T ∈ subsetsLe5,
          zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0) := by
      have hinner : ∀ T₁ ∈ subsetsLe5,
          ∑ x : Fin 14 → Bool, ∑ T₂ ∈ subsetsLe5,
            zCoeff f T₁ * walshSign T₁ x * (zCoeff f T₂ * walshSign T₂ x) * walshSign U x =
          (2 : ℤ) ^ 14 * (zCoeff f T₁ * (if symmDiff T₁ U ∈ subsetsLe5 then zCoeff f (symmDiff T₁ U) else 0)) := by
        intro T₁ _
        rw [Finset.sum_comm]
        have hT2 : ∀ T₂ ∈ subsetsLe5,
            ∑ x : Fin 14 → Bool,
              zCoeff f T₁ * walshSign T₁ x * (zCoeff f T₂ * walshSign T₂ x) * walshSign U x =
            zCoeff f T₁ * zCoeff f T₂ * (if T₂ = symmDiff T₁ U then (2 : ℤ) ^ 14 else 0) := by
          intro T₂ _
          have hrew : ∀ x : Fin 14 → Bool,
              zCoeff f T₁ * walshSign T₁ x * (zCoeff f T₂ * walshSign T₂ x) * walshSign U x =
              zCoeff f T₁ * zCoeff f T₂ * (walshSign T₂ x * walshSign (symmDiff T₁ U) x) := by
            intro x; rw [← walshSign_mul T₁ U x]; ring
          simp_rw [hrew, ← Finset.mul_sum, sum_walshSign_mul]
        rw [Finset.sum_congr rfl hT2]
        by_cases hm : symmDiff T₁ U ∈ subsetsLe5
        · rw [if_pos hm, Finset.sum_eq_single (symmDiff T₁ U)]
          · simp; ring
          · intro T₂ _ hne; simp [hne]
          · intro hn; exact absurd hm hn
        · rw [if_neg hm, mul_zero, mul_zero]
          apply Finset.sum_eq_zero; intro T₂ hT₂
          have hne : T₂ ≠ symmDiff T₁ U := fun h => hm (h ▸ hT₂)
          simp [hne]
      calc
        ∑ x : Fin 14 → Bool, (16 * hInt f x) * (16 * hInt f x) * walshSign U x
            = ∑ x : Fin 14 → Bool, ∑ T₁ ∈ subsetsLe5, ∑ T₂ ∈ subsetsLe5,
                zCoeff f T₁ * walshSign T₁ x * (zCoeff f T₂ * walshSign T₂ x) * walshSign U x := by
              apply Finset.sum_congr rfl; intro x _
              rw [hexp x, Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro T₁ _
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ T₁ ∈ subsetsLe5, ∑ x : Fin 14 → Bool, ∑ T₂ ∈ subsetsLe5,
              zCoeff f T₁ * walshSign T₁ x * (zCoeff f T₂ * walshSign T₂ x) * walshSign U x :=
            Finset.sum_comm
        _ = ∑ T₁ ∈ subsetsLe5,
              (2 : ℤ) ^ 14 * (zCoeff f T₁ * (if symmDiff T₁ U ∈ subsetsLe5 then zCoeff f (symmDiff T₁ U) else 0)) :=
            Finset.sum_congr rfl hinner
        _ = (2 : ℤ) ^ 14 * ∑ T₁ ∈ subsetsLe5,
              zCoeff f T₁ * (if symmDiff T₁ U ∈ subsetsLe5 then zCoeff f (symmDiff T₁ U) else 0) := by
            rw [Finset.mul_sum]
    rw [hcalc] at hlhs0
    have h2ne : ((2 : ℤ) ^ 14) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hlhs0).resolve_left h2ne
  -- Step 2: Mod-2 unordered-pair parity!
  -- Every unordered pair `P = {A, B}` with `A ∆ B = U` has `A ≠ B` (since `U ≠ ∅`),
  -- so `∑_{T ∈ subsetsLe5, T ∆ U ∈ subsetsLe5} z_T · z_{T ∆ U} = 2 * ∑_{P ∈ AllPairsU} prod(P)`!
  -- Taking `mod 2` on `∑_{P ∈ AllPairsU} prod(P) = 0` gives `Even oddPairsU.card`!
  let oddSupp := subsetsLe5.filter (fun T => Odd (zCoeff f T))
  let oddPairsU := (Finset.powersetCard 2 oddSupp).filter (fun P =>
    ∃ A B, P = {A, B} ∧ A ≠ B ∧ symmDiff A B = U)
  have hsd_ne : ∀ T : Finset (Fin 14), symmDiff T U ≠ T := by
    intro T hEq; apply hUne
    have : symmDiff T (symmDiff T U) = symmDiff T T := congrArg (symmDiff T) hEq
    simpa [symmDiff_assoc] using this
  have hsd_inv : ∀ T : Finset (Fin 14), symmDiff (symmDiff T U) U = T := by
    intro T; simp [symmDiff_assoc]
  have hodd_even : Even oddPairsU.card := by
    -- Consider the exact set of all unordered pairs `AllPairsU`:
    let validT := subsetsLe5.filter (fun T => symmDiff T U ∈ subsetsLe5)
    let AllPairsU := validT.image (fun T => ({T, symmDiff T U} : Finset (Finset (Fin 14))))
    -- Define `pairProd P` as the product `z_A * z_B` for `P = {A, B}`:
    -- Better: `∏ T ∈ P, zCoeff f T`! For `P = {T, T ∆ U}` with `T ≠ T ∆ U`, `∏ X ∈ P, z X = z T * z (T ∆ U)`!
    have hsum_all : ∑ T ∈ validT, zCoeff f T * zCoeff f (symmDiff T U) = 0 := by
      have hrew : ∑ T ∈ subsetsLe5,
          zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0) =
          ∑ T ∈ validT, zCoeff f T * zCoeff f (symmDiff T U) := by
        calc
          ∑ T ∈ subsetsLe5, zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0)
              = ∑ T ∈ validT, zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0) := by
                symm; apply Finset.sum_subset (Finset.filter_subset _ _)
                intro T hT hnot
                have hn : symmDiff T U ∉ subsetsLe5 := fun h => hnot (Finset.mem_filter.mpr ⟨hT, h⟩)
                simp [hn]
          _ = ∑ T ∈ validT, zCoeff f T * zCoeff f (symmDiff T U) :=
              Finset.sum_congr rfl (fun T hT => by simp [(Finset.mem_filter.mp hT).2])
      rw [← hrew]; exact hconv_exact
    have h2prod : 2 * ∑ P ∈ AllPairsU, (∏ A ∈ P, zCoeff f A) = 0 := by
      rw [← hsum_all]
      have hfib : ∑ T ∈ validT, zCoeff f T * zCoeff f (symmDiff T U) =
          ∑ P ∈ AllPairsU, ∑ T ∈ validT.filter (fun T => ({T, symmDiff T U} : Finset (Finset (Fin 14))) = P),
            zCoeff f T * zCoeff f (symmDiff T U) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun T => ({T, symmDiff T U} : Finset (Finset (Fin 14))))
          (fun T hT => Finset.mem_image.mpr ⟨T, hT, rfl⟩) _).symm
      rw [hfib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro P hP
      rcases Finset.mem_image.mp hP with ⟨T₀, hT0v, rfl⟩
      have hT0s : T₀ ∈ subsetsLe5 := (Finset.mem_filter.mp hT0v).1
      have hT0u : symmDiff T₀ U ∈ subsetsLe5 := (Finset.mem_filter.mp hT0v).2
      have hT0u_v : symmDiff T₀ U ∈ validT := Finset.mem_filter.mpr ⟨hT0u, by rw [hsd_inv]; exact hT0s⟩
      have hne0 : T₀ ≠ symmDiff T₀ U := (hsd_ne T₀).symm
      have hflt_eq : validT.filter (fun T => ({T, symmDiff T U} : Finset (Finset (Fin 14))) = {T₀, symmDiff T₀ U}) =
          {T₀, symmDiff T₀ U} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro ⟨_, hEq⟩
          have : T ∈ ({T₀, symmDiff T₀ U} : Finset (Finset (Fin 14))) := hEq ▸ Finset.mem_insert_self T _
          simpa using this
        · rintro (rfl | rfl)
          · exact ⟨hT0v, rfl⟩
          · exact ⟨hT0u_v, by rw [hsd_inv, Finset.pair_comm]⟩
      rw [hflt_eq, Finset.sum_pair hne0, Finset.prod_pair hne0, hsd_inv]; ring
    have hprod_sum0 : ∑ P ∈ AllPairsU, (∏ A ∈ P, zCoeff f A) = 0 := by omega
    -- Show `oddPairsU = AllPairsU.filter (fun P => Odd (∏ A ∈ P, zCoeff f A))`!
    have hodd_eq : oddPairsU = AllPairsU.filter (fun P => Odd (∏ A ∈ P, zCoeff f A)) := by
      ext P; simp only [oddPairsU, AllPairsU, validT, oddSupp, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hPsub, _⟩, A, B, rfl, hAB, hsdAB⟩
        have hAm := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self A {B}))
        have hBm := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
        have hBeq : B = symmDiff A U := by
          ext x; simp only [← hsdAB, Finset.mem_symmDiff]; tauto
        refine ⟨⟨A, ⟨hAm.1, hBeq ▸ hBm.1⟩, by rw [hBeq]⟩, ?_⟩
        rw [Finset.prod_pair hAB]; exact hAm.2.mul hBm.2
      · rintro ⟨⟨A, ⟨hAs, hAus⟩, rfl⟩, hoddP⟩
        have hneA : A ≠ symmDiff A U := (hsd_ne A).symm
        rw [Finset.prod_pair hneA] at hoddP
        have hoddA : Odd (zCoeff f A) := by
          rcases Int.even_or_odd (zCoeff f A) with he | ho
          · exfalso; rcases he with ⟨k, hk⟩; rcases hoddP with ⟨m, hm⟩
            have hlin : 2 * (k * zCoeff f (symmDiff A U)) = 2 * m + 1 := by rw [hk] at hm; linarith
            omega
          · exact ho
        have hoddB : Odd (zCoeff f (symmDiff A U)) := by
          rcases Int.even_or_odd (zCoeff f (symmDiff A U)) with he | ho
          · exfalso; rcases he with ⟨k, hk⟩; rcases hoddP with ⟨m, hm⟩
            have hlin : 2 * (zCoeff f A * k) = 2 * m + 1 := by rw [hk] at hm; linarith
            omega
          · exact ho
        refine ⟨⟨?_, Finset.card_pair hneA⟩, A, symmDiff A U, rfl, hneA, ?_⟩
        · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hAs, hoddA⟩
          · exact Finset.mem_filter.mpr ⟨hAus, hoddB⟩
        · ext x; simp only [Finset.mem_symmDiff]; tauto
    -- `0 ≡ ∑_{P ∈ AllPairsU} (∏ A ∈ P, z A) ≡ ∑_{P ∈ oddPairsU} 1 = oddPairsU.card (mod 2)`!
    have hmod : (oddPairsU.card : ℤ) % 2 = 0 := by
      have hsum_mod : (∑ P ∈ AllPairsU, (∏ A ∈ P, zCoeff f A)) % 2 = (oddPairsU.card : ℤ) % 2 := by
        rw [hodd_eq, Finset.card_filter, Nat.cast_sum]
        have heq_mod : ∀ S : Finset (Finset (Finset (Fin 14))),
            (∑ P ∈ S, (∏ A ∈ P, zCoeff f A)) % 2 =
            (∑ P ∈ S, (if Odd (∏ A ∈ P, zCoeff f A) then (1 : ℤ) else 0)) % 2 := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert P s hPs ih =>
            rw [Finset.sum_insert hPs, Finset.sum_insert hPs, Int.add_emod, Int.add_emod, ih]
            rcases Int.even_or_odd (∏ A ∈ P, zCoeff f A) with he | ho
            · have hno : ¬ Odd (∏ A ∈ P, zCoeff f A) := fun h => by
                rcases he with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
              rw [if_neg hno]; rcases he with ⟨k, hk⟩; rw [hk]; omega
            · rw [if_pos ho]; rcases ho with ⟨m, hm⟩; rw [hm]; omega
        simpa using heq_mod AllPairsU
      rw [hprod_sum0] at hsum_mod; omega
    exact Nat.even_iff.mpr (by omega)
  -- Step 3: Weight-10 specialization (`U.card = 10`)!
  refine ⟨hconv_exact, hodd_even, ?_⟩
  intro hU10
  let S5U := Finset.powersetCard 5 U
  let odd5U := S5U.filter (fun A => Odd (zCoeff f A))
  let odd5PairsU := (Finset.powersetCard 2 odd5U).filter (fun P =>
    ∃ A B, P = {A, B} ∧ Disjoint A B ∧ A ∪ B = U)
  -- Helper: when `|U| = 10`, `T ∈ subsetsLe5 ∧ symmDiff T U ∈ subsetsLe5 ↔ T ∈ S5U`, and `symmDiff T U = U \ T`!
  have h10_iff : ∀ T : Finset (Fin 14),
      (T ∈ subsetsLe5 ∧ symmDiff T U ∈ subsetsLe5) ↔ T ∈ S5U := by
    intro T; simp only [subsetsLe5, S5U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hT5, hTU5⟩
      have hcard_sd : (symmDiff T U).card = (T \ U).card + (U \ T).card := by
        rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hUsp : (U \ T).card + (U ∩ T).card = 10 := by rw [Finset.card_sdiff_add_card_inter, hU10]
      have hTsp : (T \ U).card + (T ∩ U).card = T.card := Finset.card_sdiff_add_card_inter T U
      have hic : (T ∩ U).card = (U ∩ T).card := by rw [Finset.inter_comm]
      have hTU0 : (T \ U).card = 0 := by omega
      have hTsubU : T ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hTU0)
      have hTcard5 : T.card = 5 := by
        have : (U ∩ T).card = T.card := by rw [Finset.inter_eq_right.mpr hTsubU]
        omega
      exact ⟨hTsubU, hTcard5⟩
    · rintro ⟨hTsubU, hT5⟩
      have hsd_eq : symmDiff T U = U \ T := by
        rw [symmDiff_def, Finset.sup_eq_union, Finset.sdiff_eq_empty_iff_subset.mpr hTsubU, Finset.empty_union]
      rw [hsd_eq, Finset.card_sdiff_of_subset hTsubU, hU10, hT5]; omega
  have hsd_sdiff : ∀ A ∈ S5U, symmDiff A U = U \ A := by
    intro A hA; have hsub := (Finset.mem_powersetCard.mp hA).1
    rw [symmDiff_def, Finset.sup_eq_union, Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.empty_union]
  have hsum10 : ∑ A ∈ S5U, zCoeff f A * zCoeff f (U \ A) = 0 := by
    have hrew : ∑ T ∈ subsetsLe5,
        zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0) =
        ∑ A ∈ S5U, zCoeff f A * zCoeff f (U \ A) := by
      have hsub : S5U ⊆ subsetsLe5 := fun A hA => ((h10_iff A).mpr hA).1
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro A hA
        have hm : symmDiff A U ∈ subsetsLe5 := ((h10_iff A).mpr hA).2
        rw [if_pos hm, hsd_sdiff A hA]
      · intro T hT hnot
        have hnm : symmDiff T U ∉ subsetsLe5 := fun h => hnot ((h10_iff T).mp ⟨hT, h⟩)
        simp [hnm]
    rw [← hrew]; exact hconv_exact
  have hodd5_eq : odd5PairsU = oddPairsU := by
    ext P; simp only [odd5PairsU, oddPairsU, odd5U, oddSupp, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hP2⟩, A, B, rfl, hdj, hun⟩
      have hAm := Finset.mem_filter.mp (hsub (Finset.mem_insert_self A {B}))
      have hBm := Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
      have hABne : A ≠ B := by
        intro hEq; subst hEq
        have hAe : A = ∅ := disjoint_self.mp hdj
        have hAc := (Finset.mem_powersetCard.mp hAm.1).2
        rw [hAe, Finset.card_empty] at hAc; omega
      have hsdAB : symmDiff A B = U := by
        rw [symmDiff_def, Finset.sup_eq_union, Finset.sdiff_eq_self_of_disjoint hdj,
            Finset.sdiff_eq_self_of_disjoint hdj.symm, hun]
      refine ⟨⟨?_, hP2⟩, A, B, rfl, hABne, hsdAB⟩
      intro X hX; rcases Finset.mem_filter.mp (hsub hX) with ⟨hXS, hXo⟩
      exact Finset.mem_filter.mpr ⟨((h10_iff X).mpr hXS).1, hXo⟩
    · rintro ⟨⟨hsub, hP2⟩, A, B, rfl, hAB, hsdAB⟩
      have hAm := Finset.mem_filter.mp (hsub (Finset.mem_insert_self A {B}))
      have hBm := Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
      have hBeq : B = symmDiff A U := by
        ext x; simp only [← hsdAB, Finset.mem_symmDiff]; tauto
      have hAS : A ∈ S5U := (h10_iff A).mp ⟨hAm.1, hBeq ▸ hBm.1⟩
      have hBeq2 : B = U \ A := by rw [hBeq, hsd_sdiff A hAS]
      have hBS : B ∈ S5U := Finset.mem_powersetCard.mpr ⟨by rw [hBeq2]; exact Finset.sdiff_subset,
        by rw [hBeq2, Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hAS).1, hU10, (Finset.mem_powersetCard.mp hAS).2]⟩
      refine ⟨⟨?_, hP2⟩, A, B, rfl, by rw [hBeq2]; exact Finset.disjoint_sdiff,
        by rw [hBeq2, Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hAS).1]⟩
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAS, hAm.2⟩
      · exact Finset.mem_filter.mpr ⟨hBS, hBm.2⟩
  refine ⟨hsum10, ?_, ?_⟩
  · change Even odd5PairsU.card; rw [hodd5_eq]; exact hodd_even
  intro hnn A hA
  have hUA : U \ A ∈ S5U := Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
    by rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1, hU10, (Finset.mem_powersetCard.mp hA).2]⟩
  have hterm_nn : ∀ X ∈ S5U, 0 ≤ zCoeff f X * zCoeff f (U \ X) := fun X hX =>
    mul_nonneg (hnn X hX) (hnn (U \ X) (Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
      by rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hX).1, hU10, (Finset.mem_powersetCard.mp hX).2]⟩))
  have hprod0 : zCoeff f A * zCoeff f (U \ A) = 0 := by
    have hle := Finset.single_le_sum hterm_nn hA
    have hge := hterm_nn A hA
    omega
  exact mul_eq_zero.mp hprod0

end DegreeSensitivity
