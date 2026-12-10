module

public import DegreeSensitivity.SelfDualHomology

@[expose] public section

/-!
# Clean Coordinate Pair Rigidity, Covering Number `C(12, 5, 2) ≥ 9`, and the Euler Characteristic Derivative Identity

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of the Tier-5 Track A theorems:

1. **Self-Contained Covering Bound `C(12, 5, 2) ≥ 9`** (`covering_12_5_2_ge_9`):
   No 8 subsets of `Fin 12` of cardinality `≤ 5` can cover all unordered pairs of `Fin 12`.
   Proved directly by a 15-line single-block averaging obstruction (no external citation, no
   partition explosion): every element has degree `≥ 3`, so letting `H = {x | d_x ≥ 4}` gives
   `∑_b |B_b ∩ H| ≤ 16`, guaranteeing a block `B` with `h = |B ∩ H| ≤ 2`, which violates
   `3h ≤ a_LH + r * h ≤ 2h^2 - 4h + 5 + (h - 2) * a_LL < 3h`.

2. **Clean Coordinate Pair Existence on `S_2 = 90`** (`s2_eq_90_exists_isolated_clean_pair`):
   Every pointwise self-dual normalized `(14, 5)` Boolean function with `S_2(f) = 90` (`e = 1`,
   `R = 16`, `≤ 8` anomalous odd Fourier coefficients, `12` isolated vertices) admits a pair of
   distinct isolated coordinates `i ≠ j` with `pairSlack f i j = 0`.

3. **Low-Anomaly Coordinate Pair Existence on `S_2 = 91`** (`s2_eq_91_exists_low_anomaly_pair`):
   Every pointwise self-dual normalized `(14, 5)` Boolean function with `S_2(f) = 91` (`e = 0`,
   `R = 28`) satisfies `∑_{i < j} R_{ij} ≤ 10 * R = 280`, forcing either a pair with `R_{ij} ≤ 2`,
   and if all 91 pairs have `R_{ij} ≥ 2`, then at least 42 unordered pairs satisfy `R_{ij} = 2`.

4. **Clean Pair 2-Manifold Structure & Euler Characteristic Derivative Identity**
   (`clean_pair_euler_derivative_identity`):
   For any isolated clean pair `i ≠ j` (`defectDeg f i = 0`, `defectDeg f j = 0`,
   `pairSlack f i j = 0`), the active 2-dimensional simplicial complex `K` on `[14] \ {i, j}`
   satisfies:
   - `F(K).card = 8 + Q(K).card`,
   - every vertex `v ∈ V(K)` has triangle degree `d_K(v) ∈ {4, 5}` (`5` iff `v ∈ Q(K)`),
   - every active edge `e ∈ E(K)` lies in **exactly 2** triangles of `F(K)`,
   - Euler characteristic `(V(K).card : ℤ) - E(K).card + F(K).card = 2`,
   - **Euler Characteristic Derivative Identity**: for every `S : Finset (Fin 14)` disjoint from
     `{i, j}`,
       `4 * (h(1_S) - h(1_S ⊕ e_i) - h(1_S ⊕ e_j) + h(1_S ⊕ e_i ⊕ e_j)) = 8 - 8 * χ(K[S])`,
     and consequently **`-1 ≤ χ(K[S]) ∧ χ(K[S]) ≤ 3`**!
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Self-Contained Elementary Proof of `C(12, 5, 2) ≥ 9` -/

/-- No 8 subsets of `Fin 12` of size `≤ 5` can cover all pairs of distinct elements of `Fin 12`.
Proved by a direct single-block averaging obstruction (no external references). -/
theorem covering_12_5_2_ge_9_proof (B : Fin 8 → Finset (Fin 12))
    (hcard : ∀ b : Fin 8, (B b).card ≤ 5)
    (hcov : ∀ x y : Fin 12, x ≠ y → ∃ b : Fin 8, x ∈ B b ∧ y ∈ B b) : False := by
  classical
  -- Pad each block `B b` to exact cardinality 5 while preserving coverage
  have hex_pad : ∀ b : Fin 8, ∃ B' : Finset (Fin 12), B b ⊆ B' ∧ B'.card = 5 := by
    intro b
    have hle : 5 - (B b).card ≤ (Finset.univ \ B b).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := hcard b; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨B b ∪ E, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint (B b) E :=
      Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
    rw [Finset.card_union_of_disjoint hdisj, hEcard]
    have := hcard b; omega
  choose C hBC hC5 using hex_pad
  have hCcov : ∀ x y : Fin 12, x ≠ y → ∃ b : Fin 8, x ∈ C b ∧ y ∈ C b := by
    intro x y hxy
    obtain ⟨b, hx, hy⟩ := hcov x y hxy
    exact ⟨b, hBC b hx, hBC b hy⟩
  -- Degree `d x = #{b | x ∈ C b}`
  let deg : Fin 12 → ℕ := fun x => (Finset.univ.filter (fun b : Fin 8 => x ∈ C b)).card
  have hdeg_ge3 : ∀ x : Fin 12, 3 ≤ deg x := by
    intro x
    -- Every `y ≠ x` lies in `(C b).erase x` for some `b` with `x ∈ C b`
    have hsub : (Finset.univ.erase x : Finset (Fin 12)) ⊆
        (Finset.univ.filter (fun b : Fin 8 => x ∈ C b)).biUnion (fun b => (C b).erase x) := by
      intro y hy
      have hyx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      obtain ⟨b, hxb, hyb⟩ := hCcov x y hyx
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩,
        Finset.mem_erase.mpr ⟨hyx.symm, hyb⟩⟩
    have h11 : 11 ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin 8 => x ∈ C b), ((C b).erase x).card := by
      calc 11 = (Finset.univ.erase x : Finset (Fin 12)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
        _ ≤ ((Finset.univ.filter (fun b : Fin 8 => x ∈ C b)).biUnion (fun b => (C b).erase x)).card :=
            Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
    have h4 : ∑ b ∈ Finset.univ.filter (fun b : Fin 8 => x ∈ C b), ((C b).erase x).card = 4 * deg x := by
      have hterm : ∀ b ∈ Finset.univ.filter (fun b : Fin 8 => x ∈ C b), ((C b).erase x).card = 4 := by
        intro b hb
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2, hC5 b]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring
    omega
  -- Total degree sum `∑ x, deg x = 40`
  have hsum_deg : ∑ x : Fin 12, deg x = 40 := by
    calc ∑ x : Fin 12, deg x
        = ∑ x : Fin 12, ∑ b : Fin 8, if x ∈ C b then 1 else 0 := by
          apply Finset.sum_congr rfl; intro x _; simp [deg]
      _ = ∑ b : Fin 8, ∑ x : Fin 12, if x ∈ C b then 1 else 0 := Finset.sum_comm
      _ = ∑ b : Fin 8, (C b).card := by
          apply Finset.sum_congr rfl; intro b _
          rw [← Finset.card_filter]
          congr 1; ext x; simp
      _ = 40 := by simp [hC5]
  -- High-degree points `H = {x | 4 ≤ deg x}` and low-degree points `L = {x | deg x = 3}`
  let H : Finset (Fin 12) := Finset.univ.filter (fun x => 4 ≤ deg x)
  have hH_sum : ∑ x ∈ H, deg x ≤ 16 := by
    have h1 : ∑ x ∈ H, (deg x - 3) ≤ 4 := by
      have hall : ∑ x : Fin 12, (deg x - 3) = 4 := by
        have hadd : ∑ x : Fin 12, ((deg x - 3) + 3) = 40 := by
          rw [← hsum_deg]; apply Finset.sum_congr rfl; intro x _; have := hdeg_ge3 x; omega
        rw [Finset.sum_add_distrib] at hadd
        simp at hadd; omega
      rw [← hall]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hHcard : H.card ≤ 4 := by
      have hge1 : H.card ≤ ∑ x ∈ H, (deg x - 3) := by
        calc H.card = ∑ _ ∈ H, 1 := by simp
          _ ≤ ∑ x ∈ H, (deg x - 3) := Finset.sum_le_sum (fun x hx => by
              have := (Finset.mem_filter.mp hx).2; omega)
      omega
    have hsplit : ∑ x ∈ H, deg x = (∑ x ∈ H, (deg x - 3)) + 3 * H.card := by
      have hterm : ∀ x ∈ H, deg x = (deg x - 3) + 3 := by
        intro x hx; have := (Finset.mem_filter.mp hx).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
    omega
  -- Hence `∑ b : Fin 8, (C b ∩ H).card ≤ 16`, so some block `b₀` has `h = (C b₀ ∩ H).card ≤ 2`!
  have hblock_sum : ∑ b : Fin 8, (C b ∩ H).card ≤ 16 := by
    have heq : ∑ b : Fin 8, (C b ∩ H).card = ∑ x ∈ H, deg x := by
      calc ∑ b : Fin 8, (C b ∩ H).card
          = ∑ b : Fin 8, ∑ x ∈ H, if x ∈ C b then 1 else 0 := by
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.card_filter]
            congr 1; ext x; simp [and_comm]
        _ = ∑ x ∈ H, ∑ b : Fin 8, if x ∈ C b then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ H, deg x := by
            apply Finset.sum_congr rfl; intro x _; simp [deg]
    rw [heq]; exact hH_sum
  have hex_b0 : ∃ b0 : Fin 8, (C b0 ∩ H).card ≤ 2 := by
    by_contra hno
    push_neg at hno
    have h24 : 24 ≤ ∑ b : Fin 8, (C b ∩ H).card := by
      calc 24 = ∑ _ : Fin 8, 3 := by simp
        _ ≤ ∑ b : Fin 8, (C b ∩ H).card := Finset.sum_le_sum (fun b _ => hno b)
    omega
  obtain ⟨b0, hb0_le2⟩ := hex_b0
  -- Key property of any degree-3 point `x ∈ C b0 \ H`:
  -- Its 3 blocks cover 11 other points with `3 * 4 = 12` slots, so the 2 other blocks `b₁, b₂`
  -- containing `x` satisfy:
  --   `((C b0 ∩ C b1).card - 1) + ((C b0 ∩ C b2).card - 1) ≤ 1`!
  -- In particular, for `B_other = {b ≠ b0 | x ∈ C b}` (card = 2):
  --   `∑ b ∈ B_other, (C b0 ∩ C b).card ≤ 3` (so one has intersection size 1, the other size ≤ 2)!
  have hlow_inter : ∀ x ∈ C b0 \ H,
      ∑ b ∈ (Finset.univ.erase b0).filter (fun b => x ∈ C b), ((C b0 ∩ C b).card - 1) ≤ 1 := by
    intro x hx
    have hxb0 : x ∈ C b0 := (Finset.mem_sdiff.mp hx).1
    have hxnH : x ∉ H := (Finset.mem_sdiff.mp hx).2
    have hdeg3 : deg x = 3 := by
      have hge := hdeg_ge3 x
      have hlt : ¬ 4 ≤ deg x := fun h => hxnH (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      omega
    let Sx := Finset.univ.filter (fun b : Fin 8 => x ∈ C b)
    have hSx_card : Sx.card = 3 := hdeg3
    have hb0Sx : b0 ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ b0, hxb0⟩
    -- All 11 vertices `y ≠ x` are covered by `⋃_{b ∈ Sx} (C b \ {x})`
    -- Count total excess: `∑_{b ∈ Sx} |(C b).erase x| = 12`, while `|(⋃_{b ∈ Sx} (C b).erase x)| = 11`!
    -- Therefore `∑_{y ≠ x} (#{b ∈ Sx | y ∈ C b} - 1) = 12 - 11 = 1`!
    have hexcess1 :
        ∑ y ∈ (Finset.univ.erase x : Finset (Fin 12)),
          ((Sx.filter (fun b => y ∈ C b)).card - 1) = 1 := by
      have hcov_ge1 : ∀ y ∈ (Finset.univ.erase x : Finset (Fin 12)),
          1 ≤ (Sx.filter (fun b => y ∈ C b)).card := by
        intro y hy
        obtain ⟨b, hxb, hyb⟩ := hCcov x y (Finset.ne_of_mem_erase hy).symm
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩, hyb⟩⟩
      have hsum_mult :
          ∑ y ∈ (Finset.univ.erase x : Finset (Fin 12)), (Sx.filter (fun b => y ∈ C b)).card = 12 := by
        calc ∑ y ∈ Finset.univ.erase x, (Sx.filter (fun b => y ∈ C b)).card
            = ∑ y ∈ Finset.univ.erase x, ∑ b ∈ Sx, if y ∈ C b then 1 else 0 := by
              apply Finset.sum_congr rfl; intro y _; simp
          _ = ∑ b ∈ Sx, ∑ y ∈ Finset.univ.erase x, if y ∈ C b then 1 else 0 := Finset.sum_comm
          _ = ∑ b ∈ Sx, ((C b).erase x).card := by
              apply Finset.sum_congr rfl; intro b _
              rw [← Finset.card_filter]
              congr 1; ext y; simp [and_comm]
          _ = ∑ b ∈ Sx, 4 := by
              apply Finset.sum_congr rfl; intro b hb
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2, hC5 b]
          _ = 12 := by rw [Finset.sum_const, hSx_card]; norm_num
      have hadd :
          ∑ y ∈ (Finset.univ.erase x : Finset (Fin 12)),
            (((Sx.filter (fun b => y ∈ C b)).card - 1) + 1) =
          ∑ y ∈ (Finset.univ.erase x : Finset (Fin 12)),
            (Sx.filter (fun b => y ∈ C b)).card := by
        apply Finset.sum_congr rfl
        intro y hy; have := hcov_ge1 y hy; omega
      rw [hsum_mult, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
      have h11 : (Finset.univ.erase x : Finset (Fin 12)).card = 11 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      rw [h11] at hadd
      omega
    -- On the other hand, every `y ∈ (C b0 ∩ C b).erase x` (for `b ∈ Sx.erase b0`) contributes to
    -- `(Sx.filter (y ∈ C ·)).card - 1` because `b0 ∈ Sx` ALSO contains `y`!
    have hle_ex :
        ∑ b ∈ (Finset.univ.erase b0).filter (fun b => x ∈ C b), ((C b0 ∩ C b).card - 1) ≤
        ∑ y ∈ (Finset.univ.erase x : Finset (Fin 12)),
          ((Sx.filter (fun b => y ∈ C b)).card - 1) := by
      have hfilt_eq : (Finset.univ.erase b0).filter (fun b => x ∈ C b) = Sx.erase b0 := by
        ext b; simp [Sx, and_comm]
      rw [hfilt_eq]
      calc ∑ b ∈ Sx.erase b0, ((C b0 ∩ C b).card - 1)
          = ∑ b ∈ Sx.erase b0, ((C b0 ∩ C b).erase x).card := by
            apply Finset.sum_congr rfl; intro b hb
            have hxb : x ∈ C b0 ∩ C b :=
              Finset.mem_inter.mpr ⟨hxb0, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩
            rw [Finset.card_erase_of_mem hxb]
        _ = ∑ b ∈ Sx.erase b0, ∑ y ∈ Finset.univ.erase x, if y ∈ C b0 ∩ C b then 1 else 0 := by
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.card_filter]
            congr 1; ext y; simp [and_comm]
        _ = ∑ y ∈ Finset.univ.erase x, ∑ b ∈ Sx.erase b0, if y ∈ C b0 ∩ C b then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ y ∈ Finset.univ.erase x, ((Sx.filter (fun b => y ∈ C b)).card - 1) := by
            apply Finset.sum_le_sum; intro y _
            by_cases hyb0 : y ∈ C b0
            · have hsub : (Sx.erase b0).filter (fun b => y ∈ C b) =
                  (Sx.filter (fun b => y ∈ C b)).erase b0 := by
                ext b; simp [and_comm, and_left_comm]
              have hmem : b0 ∈ Sx.filter (fun b => y ∈ C b) :=
                Finset.mem_filter.mpr ⟨hb0Sx, hyb0⟩
              have hlhs : (∑ b ∈ Sx.erase b0, if y ∈ C b0 ∩ C b then 1 else 0) =
                  ((Sx.erase b0).filter (fun b => y ∈ C b)).card := by
                rw [← Finset.card_filter]; congr 1; ext b; simp [hyb0]
              rw [hlhs, hsub, Finset.card_erase_of_mem hmem]
            · have hlhs : (∑ b ∈ Sx.erase b0, if y ∈ C b0 ∩ C b then 1 else 0) = 0 := by
                apply Finset.sum_eq_zero; intro b _; simp [hyb0]
              rw [hlhs]; exact Nat.zero_le _
    omega
  -- Now classify the 7 blocks `b ∈ Finset.univ.erase b0` by whether `C b` meets `L0 = C b0 \ H`!
  let L0 : Finset (Fin 12) := C b0 \ H
  let H0 : Finset (Fin 12) := C b0 ∩ H
  set h := H0.card
  set l := L0.card
  have hhl : h + l = 5 := by
    have := Finset.card_inter_add_card_sdiff (C b0) H
    rw [hC5 b0] at this; exact this
  -- For every `b ≠ b0` meeting `L0` at some `x ∈ L0`:
  -- `|C b0 ∩ C b| ≤ 2` (since `(C b0 ∩ C b).card - 1 ≤ 1` by `hlow_inter`)!
  have hmeetL_le2 : ∀ b ∈ Finset.univ.erase b0, ∀ x ∈ L0, x ∈ C b → (C b0 ∩ C b).card ≤ 2 := by
    intro b hb x hx hxb
    have hsum := hlow_inter x hx
    have hmem : b ∈ (Finset.univ.erase b0).filter (fun b' => x ∈ C b') :=
      Finset.mem_filter.mpr ⟨hb, hxb⟩
    have hle : (C b0 ∩ C b).card - 1 ≤
        ∑ b' ∈ (Finset.univ.erase b0).filter (fun b' => x ∈ C b'), ((C b0 ∩ C b').card - 1) :=
      Finset.single_le_sum (f := fun b' => (C b0 ∩ C b').card - 1) (fun _ _ => Nat.zero_le _) hmem
    omega
  -- Partition `Finset.univ.erase b0` (card 7) into:
  --   `A1` = blocks meeting `L0` with `|C b0 ∩ C b| = 1` (hence disjoint from `H0`!)
  --   `ALH` = blocks meeting `L0` with `|C b0 ∩ C b| = 2` and meeting `H0` (1 in L0, 1 in H0!)
  --   `ALL` = blocks meeting `L0` with `|C b0 ∩ C b| = 2` and disjoint from `H0` (2 in L0, 0 in H0!)
  --   `R` = blocks disjoint from `L0` (at most `h` in `H0`!)
  let O := Finset.univ.erase b0
  let A1 := O.filter (fun b => (C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 0)
  let ALH := O.filter (fun b => (C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 1)
  let ALL := O.filter (fun b => (C b ∩ L0).card = 2 ∧ (C b ∩ H0).card = 0)
  let R := O.filter (fun b => (C b ∩ L0).card = 0)
  -- Every `b ∈ O` falls into exactly one of `A1, ALH, ALL, R`!
  have hsplit_O : ∀ b ∈ O,
      (C b ∩ L0).card + (C b ∩ H0).card = (C b0 ∩ C b).card := by
    intro b _
    have hpart : C b0 ∩ C b = (C b ∩ L0) ∪ (C b ∩ H0) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, L0, H0, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hxH : x ∈ H
        · exact Or.inr ⟨h2, h1, hxH⟩
        · exact Or.inl ⟨h2, h1, hxH⟩
      · rintro (⟨h2, h1, _⟩ | ⟨h2, h1, _⟩) <;> exact ⟨h1, h2⟩
    have hdisj : Disjoint (C b ∩ L0) (C b ∩ H0) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_inter.mp h1).2
      have h2' := (Finset.mem_inter.mp h2).2
      exact (Finset.mem_sdiff.mp h1').2 (Finset.mem_inter.mp h2').2
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hcard_O : A1.card + ALH.card + ALL.card + R.card = 7 := by
    have hU : O = A1 ∪ ALH ∪ ALL ∪ R := by
      ext b
      simp only [Finset.mem_union, A1, ALH, ALL, R, Finset.mem_filter]
      constructor
      · intro hb
        by_cases h0 : (C b ∩ L0).card = 0
        · exact Or.inr ⟨hb, h0⟩
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hxL : x ∈ L0 := (Finset.mem_inter.mp hx).2
          have hxb : x ∈ C b := (Finset.mem_inter.mp hx).1
          have hle2 := hmeetL_le2 b hb x hxL hxb
          have hsum := hsplit_O b hb
          have hpos : 1 ≤ (C b ∩ L0).card := Nat.pos_of_ne_zero h0
          have hcases : ((C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 0) ∨
              ((C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 1) ∨
              ((C b ∩ L0).card = 2 ∧ (C b ∩ H0).card = 0) := by omega
          rcases hcases with h1 | h2 | h3
          · exact Or.inl (Or.inl (Or.inl ⟨hb, h1⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hb, h2⟩))
          · exact Or.inl (Or.inr ⟨hb, h3⟩)
      · rintro (((h | h) | h) | h) <;> exact h.1
    have hd1 : Disjoint A1 ALH := by
      rw [Finset.disjoint_left]; intro b h1 h2; simp only [A1, ALH, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (A1 ∪ ALH) ALL := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_union, A1, ALH, ALL, Finset.mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
    have hd3 : Disjoint (A1 ∪ ALH ∪ ALL) R := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_union, A1, ALH, ALL, R, Finset.mem_filter] at h1 h2
      rcases h1 with (h1 | h1) | h1 <;> omega
    have hO7 : O.card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b0), Finset.card_univ, Fintype.card_fin]
    rw [hU, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1] at hO7
    exact hO7
  -- Identity 1: `A1.card + ALH.card + 2 * ALL.card = 2 * l` (total incidences of `L0` in `O`)
  have hid1 : A1.card + ALH.card + 2 * ALL.card = 2 * l := by
    have hL_inc : ∑ b ∈ O, (C b ∩ L0).card = 2 * l := by
      calc ∑ b ∈ O, (C b ∩ L0).card
          = ∑ b ∈ O, ∑ x ∈ L0, if x ∈ C b then 1 else 0 := by
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
        _ = ∑ x ∈ L0, ∑ b ∈ O, if x ∈ C b then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ L0, 2 := by
            apply Finset.sum_congr rfl; intro x hx
            have hxb0 : x ∈ C b0 := (Finset.mem_sdiff.mp hx).1
            have hxnH : x ∉ H := (Finset.mem_sdiff.mp hx).2
            have hdeg3 : deg x = 3 := by
              have hge := hdeg_ge3 x
              have hlt : ¬ 4 ≤ deg x := fun h => hxnH (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
              omega
            have hsub : (O.filter (fun b => x ∈ C b)) =
                (Finset.univ.filter (fun b => x ∈ C b)).erase b0 := by
              ext b; simp [O, and_comm]
            rw [← Finset.card_filter, hsub,
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b0, hxb0⟩)]
            exact congrArg (· - 1) hdeg3
        _ = 2 * l := by rw [Finset.sum_const, smul_eq_mul]; ring
    -- Split `∑ b ∈ O, (C b ∩ L0).card` across `A1 ∪ ALH ∪ ALL ∪ R`
    have hU : O = A1 ∪ ALH ∪ ALL ∪ R := by
      ext b; simp only [Finset.mem_union, A1, ALH, ALL, R, Finset.mem_filter]
      constructor
      · intro hb
        by_cases h0 : (C b ∩ L0).card = 0
        · exact Or.inr ⟨hb, h0⟩
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hle2 := hmeetL_le2 b hb x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
          have hsum := hsplit_O b hb
          have hpos : 1 ≤ (C b ∩ L0).card := Nat.pos_of_ne_zero h0
          have hcases : ((C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 0) ∨
              ((C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 1) ∨
              ((C b ∩ L0).card = 2 ∧ (C b ∩ H0).card = 0) := by omega
          rcases hcases with h1 | h2 | h3
          · exact Or.inl (Or.inl (Or.inl ⟨hb, h1⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hb, h2⟩))
          · exact Or.inl (Or.inr ⟨hb, h3⟩)
      · rintro (((h | h) | h) | h) <;> exact h.1
    have hd1 : Disjoint A1 ALH := by
      rw [Finset.disjoint_left]; intro b h1 h2; simp only [A1, ALH, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (A1 ∪ ALH) ALL := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_union, A1, ALH, ALL, Finset.mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
    have hd3 : Disjoint (A1 ∪ ALH ∪ ALL) R := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_union, A1, ALH, ALL, R, Finset.mem_filter] at h1 h2
      rcases h1 with (h1 | h1) | h1 <;> omega
    rw [hU, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1] at hL_inc
    have sA1 : ∑ b ∈ A1, (C b ∩ L0).card = A1.card := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2.1)]; simp
    have sALH : ∑ b ∈ ALH, (C b ∩ L0).card = ALH.card := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2.1)]; simp
    have sALL : ∑ b ∈ ALL, (C b ∩ L0).card = 2 * ALL.card := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2.1), Finset.sum_const, smul_eq_mul]; ring
    have sR : ∑ b ∈ R, (C b ∩ L0).card = 0 := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2)]; simp
    omega
  -- Inequality 2: `ALH.card + 2 * ALL.card ≤ l` (sum of `hlow_inter` over `x ∈ L0`!)
  have hineq2 : ALH.card + 2 * ALL.card ≤ l := by
    have hsum_low : ∑ x ∈ L0,
        ∑ b ∈ O.filter (fun b => x ∈ C b), ((C b0 ∩ C b).card - 1) ≤ l := by
      calc _ ≤ ∑ _ ∈ L0, 1 := Finset.sum_le_sum (fun x hx => hlow_inter x hx)
        _ = l := by simp [l]
    have hswap :
        ∑ x ∈ L0, ∑ b ∈ O.filter (fun b => x ∈ C b), ((C b0 ∩ C b).card - 1) =
        ∑ b ∈ O, (C b ∩ L0).card * ((C b0 ∩ C b).card - 1) := by
      calc _ = ∑ x ∈ L0, ∑ b ∈ O, if x ∈ C b then ((C b0 ∩ C b).card - 1) else 0 := by
            apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_filter]
        _ = ∑ b ∈ O, ∑ x ∈ L0, if x ∈ C b then ((C b0 ∩ C b).card - 1) else 0 := Finset.sum_comm
        _ = ∑ b ∈ O, (C b ∩ L0).card * ((C b0 ∩ C b).card - 1) := by
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            congr 2; ext x; simp [and_comm]
    rw [hswap] at hsum_low
    -- Restrict sum to `ALH ∪ ALL ⊆ O`
    have hdisj : Disjoint ALH ALL := by
      rw [Finset.disjoint_left]; intro b h1 h2; simp only [ALH, ALL, Finset.mem_filter] at h1 h2; omega
    have hsub : ALH ∪ ALL ⊆ O := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun b => (C b ∩ L0).card * ((C b0 ∩ C b).card - 1)) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj] at hle
    have sALH : ∑ b ∈ ALH, (C b ∩ L0).card * ((C b0 ∩ C b).card - 1) = ALH.card := by
      have hterm : ∀ b ∈ ALH, (C b ∩ L0).card * ((C b0 ∩ C b).card - 1) = 1 := by
        intro b hb
        have hsp := hsplit_O b (Finset.mem_filter.mp hb).1
        have h1 := (Finset.mem_filter.mp hb).2.1
        have h2 := (Finset.mem_filter.mp hb).2.2
        have h3 : (C b0 ∩ C b).card = 2 := by omega
        rw [h1, h3]
      rw [Finset.sum_congr rfl hterm]; simp
    have sALL : ∑ b ∈ ALL, (C b ∩ L0).card * ((C b0 ∩ C b).card - 1) = 2 * ALL.card := by
      have hterm : ∀ b ∈ ALL, (C b ∩ L0).card * ((C b0 ∩ C b).card - 1) = 2 := by
        intro b hb
        have hsp := hsplit_O b (Finset.mem_filter.mp hb).1
        have h1 := (Finset.mem_filter.mp hb).2.1
        have h2 := (Finset.mem_filter.mp hb).2.2
        have h3 : (C b0 ∩ C b).card = 2 := by omega
        rw [h1, h3]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring
    omega
  -- Inequality 3: `3 * h ≤ ALH.card + R.card * h` (total incidences of `H0` in `O`!)
  have hineq3 : 3 * h ≤ ALH.card + R.card * h := by
    have hH_ge : 3 * h ≤ ∑ b ∈ O, (C b ∩ H0).card := by
      calc 3 * h = ∑ _ ∈ H0, 3 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ x ∈ H0, (deg x - 1) := Finset.sum_le_sum (fun x hx => by
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2; omega)
        _ = ∑ x ∈ H0, ∑ b ∈ O, if x ∈ C b then 1 else 0 := by
            apply Finset.sum_congr rfl; intro x hx
            have hxb0 : x ∈ C b0 := (Finset.mem_inter.mp hx).1
            have hsub : (O.filter (fun b => x ∈ C b)) =
                (Finset.univ.filter (fun b => x ∈ C b)).erase b0 := by
              ext b; simp [O, and_comm]
            rw [← Finset.card_filter, hsub,
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b0, hxb0⟩)]
        _ = ∑ b ∈ O, ∑ x ∈ H0, if x ∈ C b then 1 else 0 := Finset.sum_comm
        _ = ∑ b ∈ O, (C b ∩ H0).card := by
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
    have hU : O = A1 ∪ ALH ∪ ALL ∪ R := by
      ext b; simp only [Finset.mem_union, A1, ALH, ALL, R, Finset.mem_filter]
      constructor
      · intro hb
        by_cases h0 : (C b ∩ L0).card = 0
        · exact Or.inr ⟨hb, h0⟩
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hle2 := hmeetL_le2 b hb x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
          have hsum := hsplit_O b hb
          have hpos : 1 ≤ (C b ∩ L0).card := Nat.pos_of_ne_zero h0
          have hcases : ((C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 0) ∨
              ((C b ∩ L0).card = 1 ∧ (C b ∩ H0).card = 1) ∨
              ((C b ∩ L0).card = 2 ∧ (C b ∩ H0).card = 0) := by omega
          rcases hcases with h1 | h2 | h3
          · exact Or.inl (Or.inl (Or.inl ⟨hb, h1⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hb, h2⟩))
          · exact Or.inl (Or.inr ⟨hb, h3⟩)
      · rintro (((h | h) | h) | h) <;> exact h.1
    have hd1 : Disjoint A1 ALH := by
      rw [Finset.disjoint_left]; intro b h1 h2; simp only [A1, ALH, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (A1 ∪ ALH) ALL := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_union, A1, ALH, ALL, Finset.mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
    have hd3 : Disjoint (A1 ∪ ALH ∪ ALL) R := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_union, A1, ALH, ALL, R, Finset.mem_filter] at h1 h2
      rcases h1 with (h1 | h1) | h1 <;> omega
    rw [hU, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1] at hH_ge
    have sA1 : ∑ b ∈ A1, (C b ∩ H0).card = 0 := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2.2)]; simp
    have sALH : ∑ b ∈ ALH, (C b ∩ H0).card = ALH.card := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2.2)]; simp
    have sALL : ∑ b ∈ ALL, (C b ∩ H0).card = 0 := by
      rw [Finset.sum_congr rfl (fun b hb => (Finset.mem_filter.mp hb).2.2)]; simp
    have sR : ∑ b ∈ R, (C b ∩ H0).card ≤ R.card * h := by
      calc ∑ b ∈ R, (C b ∩ H0).card
          ≤ ∑ _ ∈ R, h := Finset.sum_le_sum (fun b _ => Finset.card_le_card Finset.inter_subset_right)
        _ = R.card * h := by rw [Finset.sum_const, smul_eq_mul]
    omega
  -- Final 1-line arithmetic kill for `h ∈ {0, 1, 2}`!
  have hh_cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases hh_cases with hh | hh | hh <;> rw [hh] at hhl hineq3 <;> omega

/-! ### Part 2: Local Pair Slack, Clean Pair Existence (`S_2 = 90`), and Low-Anomaly Pair (`S_2 = 91`) -/

/-- Individual term `r_T ≥ 0` in the spectral slack `R(f)` (nonnegative even integer). -/
def coeffSlack (f : BooleanFun 14) (T : Finset (Fin 14)) : ℤ :=
  if T.card = 1 then (zCoeff f T - 1) * (zCoeff f T - 2)
  else if T.card = 2 ∨ T.card = 3 then zCoeff f T * (zCoeff f T + 1)
  else if T.card = 4 ∨ T.card = 5 then zCoeff f T * (zCoeff f T - 1)
  else 0

lemma coeffSlack_nonneg (f : BooleanFun 14) (T : Finset (Fin 14)) : 0 ≤ coeffSlack f T := by
  unfold coeffSlack
  split_ifs
  · have := zCoeff f T; nlinarith [sq_nonneg (2 * zCoeff f T - 3)]
  · nlinarith [sq_nonneg (2 * zCoeff f T + 1)]
  · nlinarith [sq_nonneg (2 * zCoeff f T - 1)]
  · rfl

lemma coeffSlack_even (f : BooleanFun 14) (T : Finset (Fin 14)) : Even (coeffSlack f T) := by
  unfold coeffSlack
  split_ifs
  · rcases Int.even_or_odd (zCoeff f T) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (2 * k - 3) + 1, ?_⟩; rw [hk]; ring
    · refine ⟨k * (2 * k - 1), ?_⟩; rw [hk]; ring
  · rcases Int.even_or_odd (zCoeff f T) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (2 * k + 1), ?_⟩; rw [hk]; ring
    · refine ⟨(2 * k + 1) * (k + 1), ?_⟩; rw [hk]; ring
  · rcases Int.even_or_odd (zCoeff f T) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (2 * k - 1), ?_⟩; rw [hk]; ring
    · refine ⟨(2 * k + 1) * k, ?_⟩; rw [hk]; ring
  · exact ⟨0, rfl⟩

lemma coeffSlack_ge_two_of_ne_zero (f : BooleanFun 14) (T : Finset (Fin 14))
    (h : coeffSlack f T ≠ 0) : 2 ≤ coeffSlack f T := by
  obtain ⟨k, hk⟩ := coeffSlack_even f T
  have hnn := coeffSlack_nonneg f T
  omega

/-- Local anomaly budget `R_{ij} = ∑_{T ⊇ {i, j}, |T| ≤ 5} coeffSlack f T` of a coordinate pair. -/
def pairSlack (f : BooleanFun 14) (i j : Fin 14) : ℤ :=
  ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), coeffSlack f T

lemma pairSlack_nonneg (f : BooleanFun 14) (i j : Fin 14) : 0 ≤ pairSlack f i j :=
  Finset.sum_nonneg (fun T _ => coeffSlack_nonneg f T)

lemma pairSlack_even (f : BooleanFun 14) (i j : Fin 14) : Even (pairSlack f i j) := by
  unfold pairSlack
  refine Finset.induction_on (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)) ⟨0, rfl⟩ ?_
  intro a s ha ih
  rw [Finset.sum_insert ha]
  exact (coeffSlack_even f a).add ih

lemma sum_coeffSlack_eq_spectralSlack (f : BooleanFun 14) :
    ∑ T ∈ subsetsLe5, coeffSlack f T = spectralSlack f := by
  rw [sum_subsetsLe5_eq_layers, sum_range_six]
  unfold spectralSlack coeffSlack
  have h0 : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)),
      (if T.card = 1 then (zCoeff f T - 1) * (zCoeff f T - 2)
       else if T.card = 2 ∨ T.card = 3 then zCoeff f T * (zCoeff f T + 1)
       else if T.card = 4 ∨ T.card = 5 then zCoeff f T * (zCoeff f T - 1) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro T hT
    have hc := (Finset.mem_powersetCard.mp hT).2; simp [hc]
  have h1 : ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)),
      (if T.card = 1 then (zCoeff f T - 1) * (zCoeff f T - 2)
       else if T.card = 2 ∨ T.card = 3 then zCoeff f T * (zCoeff f T + 1)
       else if T.card = 4 ∨ T.card = 5 then zCoeff f T * (zCoeff f T - 1) else 0) =
      ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)), (zCoeff f T - 1) * (zCoeff f T - 2) := by
    apply Finset.sum_congr rfl; intro T hT
    have hc := (Finset.mem_powersetCard.mp hT).2; simp [hc]
  have h2 : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      (if T.card = 1 then (zCoeff f T - 1) * (zCoeff f T - 2)
       else if T.card = 2 ∨ T.card = 3 then zCoeff f T * (zCoeff f T + 1)
       else if T.card = 4 ∨ T.card = 5 then zCoeff f T * (zCoeff f T - 1) else 0) =
      ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T + 1) := by
    apply Finset.sum_congr rfl; intro T hT
    have hc := (Finset.mem_powersetCard.mp hT).2; simp [hc]
  have h3 : ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)),
      (if T.card = 1 then (zCoeff f T - 1) * (zCoeff f T - 2)
       else if T.card = 2 ∨ T.card = 3 then zCoeff f T * (zCoeff f T + 1)
       else if T.card = 4 ∨ T.card = 5 then zCoeff f T * (zCoeff f T - 1) else 0) =
      ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T + 1) := by
    apply Finset.sum_congr rfl; intro T hT
    have hc := (Finset.mem_powersetCard.mp hT).2; simp [hc]
  have h4 : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
      (if T.card = 1 then (zCoeff f T - 1) * (zCoeff f T - 2)
       else if T.card = 2 ∨ T.card = 3 then zCoeff f T * (zCoeff f T + 1)
       else if T.card = 4 ∨ T.card = 5 then zCoeff f T * (zCoeff f T - 1) else 0) =
      ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T - 1) := by
    apply Finset.sum_congr rfl; intro T hT
    have hc := (Finset.mem_powersetCard.mp hT).2; simp [hc]
  have h5 : ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)),
      (if T.card = 1 then (zCoeff f T - 1) * (zCoeff f T - 2)
       else if T.card = 2 ∨ T.card = 3 then zCoeff f T * (zCoeff f T + 1)
       else if T.card = 4 ∨ T.card = 5 then zCoeff f T * (zCoeff f T - 1) else 0) =
      ∑ T ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 14)), zCoeff f T * (zCoeff f T - 1) := by
    apply Finset.sum_congr rfl; intro T hT
    have hc := (Finset.mem_powersetCard.mp hT).2; simp [hc]
  rw [h0, h1, h2, h3, h4, h5]; ring

/-- **Clean Coordinate Pair Existence Theorem (`S_2 = 90`)**:
Every pointwise self-dual normalized `(14, 5)` Boolean function with `S_2(f) = 90` (`e = 1`)
admits two distinct isolated coordinates `i ≠ j` (`defectDeg f i = 0`, `defectDeg f j = 0`)
such that `pairSlack f i j = 0` (every Fourier coefficient containing `{i, j}` is standard). -/
theorem s2_eq_90_exists_isolated_clean_pair_proof (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : layerTrueCard f 2 = 90) :
    ∃ i j : Fin 14, i ≠ j ∧ defectDeg f i = 0 ∧ defectDeg f j = 0 ∧ pairSlack f i j = 0 := by
  classical
  -- Step 1: `spectralSlack f = 16`, so `anom = {T ∈ subsetsLe5 | coeffSlack f T ≠ 0}` has `card ≤ 8`
  have hslack : spectralSlack f = 16 := by
    have h := self_dual_slack_eq f hdeg h0 h1 hsd
    rw [hs2] at h; omega
  let anom := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
  have hanom_le8 : anom.card ≤ 8 := by
    have h2c : (2 : ℤ) * anom.card ≤ spectralSlack f := by
      calc (2 : ℤ) * anom.card
          = ∑ _ ∈ anom, (2 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ T ∈ anom, coeffSlack f T := Finset.sum_le_sum (fun T hT =>
            coeffSlack_ge_two_of_ne_zero f T (Finset.mem_filter.mp hT).2)
        _ ≤ ∑ T ∈ subsetsLe5, coeffSlack f T :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun T _ _ => coeffSlack_nonneg f T)
        _ = spectralSlack f := sum_coeffSlack_eq_spectralSlack f
    omega
  -- Step 2: `S_2(f) = 90` means there is a unique defect edge `{u, v}`, so `I = {k | defectDeg f k = 0}`
  -- has cardinality `≥ 12`!
  have hsum_ddeg : ∑ k : Fin 14, defectDeg f k = 2 := by
    -- Sum of defect degrees equals `2 * (91 - S_2(f)) = 2`!
    -- Count ordered pairs `(i, k)` with `i ≠ k` and `f(e_i + e_k) = false`:
    have hord :
        ∑ i : Fin 14, defectDeg f i =
        ∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      unfold defectDeg
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext k; simp [Finset.mem_erase, ne_comm]
      · intro _ _; rfl
    -- Relate ordered false pairs to `91 - layerCount 14 f 2`!
    -- Notice: every `x` of weight 2 has `supp(x) = {i, k}` (`i ≠ k`) corresponding to 2 ordered pairs `(i, k)` and `(k, i)`!
    have hwt2 :
        (∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) =
        2 * (layerTrueCard f 2 : ℤ) := by
      have hcard_eq :
          (Finset.univ.filter (fun p : Fin 14 × Fin 14 =>
            p.1 ≠ p.2 ∧ f (fun j => decide (j = p.1 ∨ j = p.2)) = true)).card =
          2 * layerTrueCard f 2 := by
        unfold layerTrueCard
        -- Partition by `S = {p.1, p.2}` of card 2
        have hbij :
            (Finset.univ.filter (fun p : Fin 14 × Fin 14 =>
              p.1 ≠ p.2 ∧ f (fun j => decide (j = p.1 ∨ j = p.2)) = true)).card =
            ∑ x ∈ Finset.univ.filter (fun x : Fin 14 → Bool =>
                (Finset.univ.filter (fun j => x j = true)).card = 2 ∧ f x = true), 2 := by
          rw [Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to
              (g := fun p : Fin 14 × Fin 14 => fun j : Fin 14 => decide (j = p.1 ∨ j = p.2))
              (t := Finset.univ.filter (fun x : Fin 14 → Bool =>
                (Finset.univ.filter (fun j => x j = true)).card = 2 ∧ f x = true))]
          · apply Finset.sum_congr rfl; intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hx.1
            have hfib : (Finset.univ.filter (fun p : Fin 14 × Fin 14 =>
                p.1 ≠ p.2 ∧ f (fun j => decide (j = p.1 ∨ j = p.2)) = true)).filter
                (fun p => (fun j => decide (j = p.1 ∨ j = p.2)) = x) = {(a, b), (b, a)} := by
              ext ⟨p1, p2⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨hne, _⟩, hfun⟩
                have hsupp : ({p1, p2} : Finset (Fin 14)) = {a, b} := by
                  rw [← hset]; ext j
                  have := congr_fun hfun j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton] at this ⊢
                  rw [← this]; simp
                have hp1 : p1 = a ∨ p1 = b := by
                  have : p1 ∈ ({a, b} : Finset (Fin 14)) := hsupp ▸ Finset.mem_insert_self p1 {p2}
                  simpa using this
                have hp2 : p2 = a ∨ p2 = b := by
                  have : p2 ∈ ({a, b} : Finset (Fin 14)) := hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
                  simpa using this
                rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
                · exact absurd rfl hne
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact absurd rfl hne
              · rintro (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
                · rw [hp1, hp2]
                  have hfun : (fun j : Fin 14 => decide (j = a ∨ j = b)) = x := by
                    funext j
                    have : j ∈ ({a, b} : Finset (Fin 14)) ↔ x j = true := by
                      rw [← hset]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    cases hxj : x j <;> simp_all
                  exact ⟨⟨hab, hfun.symm ▸ hx.2⟩, hfun⟩
                · rw [hp1, hp2]
                  have hfun : (fun j : Fin 14 => decide (j = b ∨ j = a)) = x := by
                    funext j
                    have : j ∈ ({a, b} : Finset (Fin 14)) ↔ x j = true := by
                      rw [← hset]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    cases hxj : x j <;> simp_all [or_comm]
                  exact ⟨⟨hab.symm, hfun.symm ▸ hx.2⟩, hfun⟩
            rw [hfib, Finset.sum_const, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
            norm_num
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            have hsupp : Finset.univ.filter (fun j : Fin 14 => decide (j = p.1 ∨ j = p.2) = true) = {p.1, p.2} := by
              ext j; simp
            rw [hsupp, Finset.card_pair hp.1]
            exact ⟨rfl, hp.2⟩
        rw [hbij, Finset.sum_const, smul_eq_mul, mul_comm]
      have hcast :
          (∑ i : Fin 14, ∑ k : Fin 14,
            if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) =
          ((Finset.univ.filter (fun p : Fin 14 × Fin 14 =>
            p.1 ≠ p.2 ∧ f (fun j => decide (j = p.1 ∨ j = p.2)) = true)).card : ℤ) := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcast, hcard_eq]; push_cast; ring
    have htot :
        (∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) +
        (∑ i : Fin 14, ∑ k : Fin 14,
          if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) = 182 := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin 14,
          (∑ k : Fin 14, if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = false then (1 : ℤ) else 0) +
          (∑ k : Fin 14, if i ≠ k ∧ f (fun j => decide (j = i ∨ j = k)) = true then (1 : ℤ) else 0) = 13 := by
        intro i
        rw [← Finset.sum_add_distrib]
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
    rw [hord]; linarith
  -- Hence at least 12 coordinates have `defectDeg f k = 0`!
  let Iso := Finset.univ.filter (fun k : Fin 14 => defectDeg f k = 0)
  have hIso_ge12 : 12 ≤ Iso.card := by
    have hnon : (Finset.univ \ Iso).card ≤ 2 := by
      have hge1 : ((Finset.univ \ Iso).card : ℤ) ≤ ∑ k ∈ Finset.univ \ Iso, defectDeg f k := by
        calc ((Finset.univ \ Iso).card : ℤ) = ∑ _ ∈ Finset.univ \ Iso, (1 : ℤ) := by simp
          _ ≤ ∑ k ∈ Finset.univ \ Iso, defectDeg f k := Finset.sum_le_sum (fun k hk => by
              have hne : defectDeg f k ≠ 0 := by
                intro h0; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0⟩)
              have hnn : 0 ≤ defectDeg f k := Finset.sum_nonneg (fun _ _ => by split_ifs <;> omega)
              omega)
      have hle2 : ∑ k ∈ Finset.univ \ Iso, defectDeg f k ≤ 2 := by
        rw [← hsum_ddeg]
        exact Finset.sum_le_univ_sum_of_nonneg (fun k =>
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> omega))
      omega
    have hpart := Finset.card_sdiff_of_subset (Finset.subset_univ Iso)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  -- Step 3: Suppose for contradiction every distinct pair in `Iso` has `pairSlack f i j ≠ 0`.
  -- Extract a 12-element subset `Iso12 ⊆ Iso` and transfer `anom` (`≤ 8` sets of size `≤ 5`) to `Fin 12`!
  by_contra hno
  push_neg at hno
  obtain ⟨Iso12, hIso12_sub, hIso12_card⟩ := Finset.exists_subset_card_eq hIso_ge12
  have heq12 : Fintype.card Iso12 = Fintype.card (Fin 12) := by
    rw [Fintype.card_coe, hIso12_card, Fintype.card_fin]
  let e12 : Fin 12 ≃ Iso12 := (Fintype.equivOfCardEq heq12).symm
  -- Embed `anom` (size `≤ 8`) into `Fin 8 → Finset (Fin 12)`
  let embA : Fin anom.card ≃ anom := (Fintype.equivFinOfCardEq (Fintype.card_coe anom)).symm
  let B : Fin 8 → Finset (Fin 12) := fun b =>
    if hb : b.val < anom.card then
      Finset.univ.filter (fun u : Fin 12 => (e12 u : Fin 14) ∈ (embA ⟨b.val, hb⟩ : Finset (Fin 14)))
    else ∅
  have hBcard : ∀ b : Fin 8, (B b).card ≤ 5 := by
    intro b
    by_cases hb : b.val < anom.card
    · simp only [B, dif_pos hb]
      let T : Finset (Fin 14) := embA ⟨b.val, hb⟩
      have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp (embA ⟨b.val, hb⟩).2).1).2
      have hinj : (Finset.univ.filter (fun u : Fin 12 => (e12 u : Fin 14) ∈ T)).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun u => (e12 u : Fin 14)) ?_ ?_
        · intro u hu; exact (Finset.mem_filter.mp hu).2
        · intro u₁ _ u₂ _ hEq
          exact e12.injective (Subtype.ext hEq)
      exact le_trans hinj hT5
    · simp [B, dif_neg hb]
  have hBcov : ∀ x y : Fin 12, x ≠ y → ∃ b : Fin 8, x ∈ B b ∧ y ∈ B b := by
    intro x y hxy
    let i : Fin 14 := (e12 x).val
    let j : Fin 14 := (e12 y).val
    have hij : i ≠ j := fun h => hxy (e12.injective (Subtype.ext h))
    have hi0 : defectDeg f i = 0 := (Finset.mem_filter.mp (hIso12_sub (e12 x).2)).2
    have hj0 : defectDeg f j = 0 := (Finset.mem_filter.mp (hIso12_sub (e12 y).2)).2
    have hps_ne : pairSlack f i j ≠ 0 := hno i j hij hi0 hj0
    -- Therefore there is some `T ∈ subsetsLe5` with `i ∈ T ∧ j ∈ T` and `coeffSlack f T ≠ 0`!
    have hexT : ∃ T ∈ anom, i ∈ T ∧ j ∈ T := by
      by_contra hnone
      push_neg at hnone
      apply hps_ne
      unfold pairSlack
      apply Finset.sum_eq_zero; intro T hT
      have hT5 := (Finset.mem_filter.mp hT).1
      have hTij := (Finset.mem_filter.mp hT).2
      by_contra hcs
      exact hnone T (Finset.mem_filter.mpr ⟨hT5, hcs⟩) hTij.1 hTij.2
    obtain ⟨T, hTanom, hiT, hjT⟩ := hexT
    let idx := embA.symm ⟨T, hTanom⟩
    have hidx8 : idx.val < 8 := lt_of_lt_of_le idx.isLt hanom_le8
    refine ⟨⟨idx.val, hidx8⟩, ?_, ?_⟩
    · simp only [B, dif_pos idx.isLt, Finset.mem_filter, Finset.mem_univ, true_and]
      have hTeq : (embA ⟨idx.val, idx.isLt⟩ : Finset (Fin 14)) = T := by
        have := embA.apply_symm_apply ⟨T, hTanom⟩
        exact congrArg Subtype.val this
      rw [hTeq]; exact hiT
    · simp only [B, dif_pos idx.isLt, Finset.mem_filter, Finset.mem_univ, true_and]
      have hTeq : (embA ⟨idx.val, idx.isLt⟩ : Finset (Fin 14)) = T := by
        have := embA.apply_symm_apply ⟨T, hTanom⟩
        exact congrArg Subtype.val this
      rw [hTeq]; exact hjT
  exact covering_12_5_2_ge_9_proof B hBcard hBcov

/-- **Low-Anomaly Coordinate Pair Theorem (`S_2 = 91`)**:
Every pointwise self-dual normalized `(14, 5)` Boolean function with `S_2(f) = 91` (`e = 0`, `R = 28`)
satisfies:
1. `∑_{i < j} pairSlack f i j ≤ 280`,
2. There exists a distinct pair `i ≠ j` with `pairSlack f i j ≤ 2`,
3. If every distinct pair has `pairSlack f i j ≥ 2`, then at least 42 unordered pairs satisfy
   `pairSlack f i j = 2`. -/
theorem s2_eq_91_exists_low_anomaly_pair_proof (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : layerTrueCard f 2 = 91) :
    (∃ i j : Fin 14, i ≠ j ∧ pairSlack f i j ≤ 2) ∧
    ((∀ i j : Fin 14, i ≠ j → 2 ≤ pairSlack f i j) →
      42 ≤ ((Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter (fun P =>
        ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = 2)).card) := by
  classical
  have hslack : spectralSlack f = 28 := by
    have h := self_dual_slack_eq f hdeg h0 h1 hsd
    rw [hs2] at h; omega
  -- Sum `pairSlack f i j` over all 182 ordered distinct pairs `(i, j)` (`i ≠ j`):
  -- Each `T ∈ subsetsLe5` appears `|T| * (|T| - 1) ≤ 5 * 4 = 20` times!
  have hord_sum :
      ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j ≤ 560 := by
    have hstep1 :
        ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j =
        ∑ T ∈ subsetsLe5,
          ((T.card : ℤ) * ((T.card : ℤ) - 1)) * coeffSlack f T := by
      calc ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j
          = ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i,
              ∑ T ∈ subsetsLe5, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0 := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            unfold pairSlack; rw [Finset.sum_filter]
        _ = ∑ i : Fin 14, ∑ T ∈ subsetsLe5,
              ∑ j ∈ Finset.univ.erase i, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0 := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = ∑ T ∈ subsetsLe5, ∑ i : Fin 14,
              ∑ j ∈ Finset.univ.erase i, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0 := Finset.sum_comm
        _ = ∑ T ∈ subsetsLe5,
              ((T.card : ℤ) * ((T.card : ℤ) - 1)) * coeffSlack f T := by
            apply Finset.sum_congr rfl; intro T _
            have hinner : ∀ i : Fin 14,
                (∑ j ∈ Finset.univ.erase i, if i ∈ T ∧ j ∈ T then coeffSlack f T else 0) =
                if i ∈ T then ((T.card : ℤ) - 1) * coeffSlack f T else 0 := by
              intro i
              by_cases hi : i ∈ T
              · rw [if_pos hi]
                have hfilt : (Finset.univ.erase i).filter (fun j => j ∈ T) = T.erase i := by
                  ext j; simp [Finset.mem_erase]
                calc ∑ j ∈ Finset.univ.erase i, (if i ∈ T ∧ j ∈ T then coeffSlack f T else 0)
                    = ∑ j ∈ (Finset.univ.erase i).filter (fun j => j ∈ T), coeffSlack f T := by
                      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; simp [hi]
                  _ = ((T.erase i).card : ℤ) * coeffSlack f T := by
                      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
                  _ = ((T.card : ℤ) - 1) * coeffSlack f T := by
                      rw [Finset.card_erase_of_mem hi]
                      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
                      rw [Nat.cast_sub hpos]; simp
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
  constructor
  · by_contra hno
    push_neg at hno
    have hge4 : ∀ i : Fin 14, ∀ j ∈ Finset.univ.erase i, 4 ≤ pairSlack f i j := by
      intro i j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hgt2 : 2 < pairSlack f i j := hno i j hij
      obtain ⟨k, hk⟩ := pairSlack_even f i j
      omega
    have h728 : 728 ≤ ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j := by
      calc (728 : ℤ) = ∑ i : Fin 14, ∑ _ ∈ Finset.univ.erase i, (4 : ℤ) := by
            have h13 : ∀ i : Fin 14, ∑ _ ∈ Finset.univ.erase i, (4 : ℤ) = 52 := by
              intro i
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]; norm_num
            simp_rw [h13]; norm_num
        _ ≤ ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => hge4 i j hj))
    omega
  · intro hall2
    -- Let `P2` be unordered pairs `{i, j}` with `pairSlack = 2`, and `P4` the rest (each `≥ 4`)!
    let allPairs := (Finset.univ : Finset (Fin 14)).powersetCard 2
    let P2 := allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → pairSlack f i j = 2)
    have hpair_symm : ∀ i j : Fin 14, pairSlack f i j = pairSlack f j i := by
      intro i j; unfold pairSlack; apply Finset.sum_congr _ (fun _ _ => rfl); ext T; simp [and_comm]
    -- Count ordered pairs `(i, j)` (`i ≠ j`) with `pairSlack f i j = 2`: equals `2 * P2.card`!
    let ord2 := Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2 ∧ pairSlack f p.1 p.2 = 2)
    have hord2_eq : ord2.card = 2 * P2.card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 14 × Fin 14 => ({p.1, p.2} : Finset (Fin 14)))
          (t := P2)]
      · have h2 : ∀ P ∈ P2, ∑ _ ∈ ord2.filter (fun p => ({p.1, p.2} : Finset (Fin 14)) = P), 1 = 2 := by
          intro P hP
          have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
          have hps : pairSlack f a b = 2 := (Finset.mem_filter.mp hP).2 a (by simp) b (by simp) hab
          have hfib : ord2.filter (fun p => ({p.1, p.2} : Finset (Fin 14)) = {a, b}) = {(a, b), (b, a)} := by
            ext ⟨x, y⟩
            simp only [ord2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hne, _⟩, hset⟩
              have hx : x = a ∨ x = b := by
                have : x ∈ ({a, b} : Finset (Fin 14)) := hset ▸ Finset.mem_insert_self x {y}
                simpa using this
              have hy : y = a ∨ y = b := by
                have : y ∈ ({a, b} : Finset (Fin 14)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
                simpa using this
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact absurd rfl hne
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hne
            · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
              · rw [hx, hy]; exact ⟨⟨hab, hps⟩, rfl⟩
              · rw [hx, hy]; exact ⟨⟨hab.symm, (hpair_symm a b).symm.trans hps⟩, Finset.pair_comm b a⟩
          rw [hfib, Finset.sum_const, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
          norm_num
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro p hp
        simp only [ord2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [P2, allPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨Finset.card_pair hp.1, ?_⟩
        intro i hi j hj hij
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij
        · exact hp.2
        · exact (hpair_symm p.1 p.2).symm.trans hp.2
        · exact absurd rfl hij
    -- Every ordered pair not in `ord2` has `pairSlack ≥ 4` (since even and `≥ 2` and `≠ 2`)!
    have hlb : 4 * (182 - (ord2.card : ℤ)) + 2 * (ord2.card : ℤ) ≤
        ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j := by
      have hrew : ∑ i : Fin 14, ∑ j ∈ Finset.univ.erase i, pairSlack f i j =
          ∑ p ∈ Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2), pairSlack f p.1 p.2 := by
        symm
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j; simp [Finset.mem_erase, ne_comm]
      rw [hrew]
      let allOrd := Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 ≠ p.2)
      have hsub : ord2 ⊆ allOrd := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
      have hall182 : allOrd.card = 182 := by
        have : allOrd.card = ∑ i : Fin 14, (Finset.univ.erase i : Finset (Fin 14)).card := by
          rw [Finset.card_eq_sum_ones]; dsimp only [allOrd]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hfilt : Finset.univ.filter (fun j : Fin 14 => i ≠ j) = Finset.univ.erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            exact ne_comm
          rw [hfilt]
        rw [this]
        have h13 : ∀ i : Fin 14, (Finset.univ.erase i : Finset (Fin 14)).card = 13 := by
          intro i; rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp [h13]
      have hpart := Finset.sum_sdiff hsub (f := fun p : Fin 14 × Fin 14 => pairSlack f p.1 p.2)
      have h1 : ∑ p ∈ ord2, pairSlack f p.1 p.2 = 2 * (ord2.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2.2), Finset.sum_const, nsmul_eq_mul]; ring
      have h2 : 4 * ((allOrd \ ord2).card : ℤ) ≤ ∑ p ∈ allOrd \ ord2, pairSlack f p.1 p.2 := by
        calc 4 * ((allOrd \ ord2).card : ℤ)
            = ∑ _ ∈ allOrd \ ord2, (4 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ p ∈ allOrd \ ord2, pairSlack f p.1 p.2 := by
              apply Finset.sum_le_sum; intro p hp
              have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
              have hge2 := hall2 p.1 p.2 hne
              have hne2 : pairSlack f p.1 p.2 ≠ 2 := fun h2' =>
                (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne, h2'⟩)
              obtain ⟨k, hk⟩ := pairSlack_even f p.1 p.2
              omega
      have hcs : ((allOrd \ ord2).card : ℤ) = 182 - (ord2.card : ℤ) := by
        have := Finset.card_sdiff_of_subset hsub
        have hle := Finset.card_le_card hsub
        omega
      linarith
    have hord2_z : (ord2.card : ℤ) = 2 * (P2.card : ℤ) := by exact_mod_cast hord2_eq
    change 42 ≤ P2.card
    omega

/-! ### Part 3: Clean Pair Simplicial 2-Manifold & Euler Characteristic Derivative Identity -/

/-- Active triangles `F(K)` for a clean coordinate pair `{i, j}`: 3-subsets `t` disjoint from `{i, j}`
with `zCoeff f ({i, j} ∪ t) = 1`. -/
def cleanPairTris (f : BooleanFun 14) (i j : Fin 14) : Finset (Finset (Fin 14)) :=
  (Finset.univ : Finset (Fin 14)).powersetCard 3 |>.filter
    (fun t => i ∉ t ∧ j ∉ t ∧ zCoeff f (insert i (insert j t)) = 1)

/-- Weight-5 vertices `Q(K)` for a clean coordinate pair `{i, j}`: `k ∉ {i, j}` with `zCoeff f {i, j, k} = -1`. -/
def cleanPairQ (f : BooleanFun 14) (i j : Fin 14) : Finset (Fin 14) :=
  Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ zCoeff f {i, j, k} = -1)

/-- Active edges `E(K)` of the simplicial complex `K`: 2-subsets `e` contained in some triangle of `F(K)`. -/
def cleanPairEdges (f : BooleanFun 14) (i j : Fin 14) : Finset (Finset (Fin 14)) :=
  (Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter
    (fun e => ∃ t ∈ cleanPairTris f i j, e ⊆ t)

/-- Active vertices `V(K)` of the simplicial complex `K`: vertices belonging to some triangle of `F(K)`. -/
def cleanPairVerts (f : BooleanFun 14) (i j : Fin 14) : Finset (Fin 14) :=
  Finset.univ.filter (fun v => ∃ t ∈ cleanPairTris f i j, v ∈ t)

/-- Induced Euler characteristic `χ(K[S]) = |V(K) ∩ S| - |E(K[S])| + |F(K[S])|` on a vertex subset `S`. -/
def cleanPairInducedEuler (f : BooleanFun 14) (i j : Fin 14) (S : Finset (Fin 14)) : ℤ :=
  ((cleanPairVerts f i j ∩ S).card : ℤ) -
  (((cleanPairEdges f i j).filter (fun e => e ⊆ S)).card : ℤ) +
  (((cleanPairTris f i j).filter (fun t => t ⊆ S)).card : ℤ)

/-- Indicator vector `1_S : Fin 14 → Bool` of a subset `S`. -/
def indVec14 (S : Finset (Fin 14)) : Fin 14 → Bool :=
  fun k => decide (k ∈ S)

private lemma walshSign_indVec14_eq (T S : Finset (Fin 14)) :
    walshSign T (indVec14 S) = (-1 : ℤ) ^ (T ∩ S).card := by
  unfold walshSign indVec14
  have h1 : ∏ k ∈ T, (if decide (k ∈ S) then (-1 : ℤ) else 1) =
      ∏ k ∈ T ∩ S, (-1 : ℤ) := by
    rw [← Finset.prod_filter]
    have hfilt : T.filter (fun k => decide (k ∈ S) = true) = T ∩ S := by ext k; simp
    rw [hfilt]
  rw [h1, Finset.prod_const]

/-- Exact second-order discrete Walsh derivative identity:
`4 * (h(1_S) - h(1_{S∪{i}}) - h(1_{S∪{j}}) + h(1_{S∪{i,j}}))` picks out exactly `T ⊇ {i, j}`! -/
private lemma four_second_deriv_hInt_eq_walsh (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    {i j : Fin 14} (hij : i ≠ j) {S : Finset (Fin 14)} (hiS : i ∉ S) (hjS : j ∉ S) :
    4 * (hInt f (indVec14 S) - hInt f (indVec14 (insert i S)) -
         hInt f (indVec14 (insert j S)) + hInt f (indVec14 (insert i (insert j S)))) =
      ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T),
        zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card := by
  -- Use `16 * hInt f x = ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T x` at all 4 inputs!
  have h4 := fun x => walsh_expansion_deg5_dim14 f hdeg x
  have hcomb :
      4 * (16 * hInt f (indVec14 S) - 16 * hInt f (indVec14 (insert i S)) -
           16 * hInt f (indVec14 (insert j S)) + 16 * hInt f (indVec14 (insert i (insert j S)))) =
      ∑ T ∈ subsetsLe5,
        zCoeff f T * (4 * (walshSign T (indVec14 S) - walshSign T (indVec14 (insert i S)) -
          walshSign T (indVec14 (insert j S)) + walshSign T (indVec14 (insert i (insert j S))))) := by
    rw [h4, h4, h4, h4]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T _; ring
  -- Evaluate the 4-term Walsh combination on every `T`:
  have hwalsh4 : ∀ T : Finset (Fin 14),
      walshSign T (indVec14 S) - walshSign T (indVec14 (insert i S)) -
        walshSign T (indVec14 (insert j S)) + walshSign T (indVec14 (insert i (insert j S))) =
      if i ∈ T ∧ j ∈ T then 4 * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card else 0 := by
    intro T
    rw [walshSign_indVec14_eq, walshSign_indVec14_eq, walshSign_indVec14_eq, walshSign_indVec14_eq]
    have hbase : T ∩ S = (T \ {i, j}) ∩ S := by
      ext k; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hkT, hkS⟩
        refine ⟨⟨hkT, ?_⟩, hkS⟩
        rintro (rfl | rfl)
        · exact hiS hkS
        · exact hjS hkS
      · rintro ⟨⟨hkT, _⟩, hkS⟩; exact ⟨hkT, hkS⟩
    have hTi : (T ∩ insert i S).card = (T ∩ S).card + (if i ∈ T then 1 else 0) := by
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        have hEq : T ∩ insert i S = insert i (T ∩ S) := by
          ext k; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨hkT, rfl | hkS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hkT, hkS⟩
          · rintro (rfl | ⟨hkT, hkS⟩)
            · exact ⟨hi, Or.inl rfl⟩
            · exact ⟨hkT, Or.inr hkS⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h => hiS (Finset.mem_inter.mp h).2)]
      · rw [if_neg hi, add_zero]
        congr 1; ext k; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hkT, rfl | hkS⟩
          · exact absurd hkT hi
          · exact ⟨hkT, hkS⟩
        · rintro ⟨hkT, hkS⟩; exact ⟨hkT, Or.inr hkS⟩
    have hTj : (T ∩ insert j S).card = (T ∩ S).card + (if j ∈ T then 1 else 0) := by
      by_cases hj : j ∈ T
      · rw [if_pos hj]
        have hEq : T ∩ insert j S = insert j (T ∩ S) := by
          ext k; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨hkT, rfl | hkS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hkT, hkS⟩
          · rintro (rfl | ⟨hkT, hkS⟩)
            · exact ⟨hj, Or.inl rfl⟩
            · exact ⟨hkT, Or.inr hkS⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h => hjS (Finset.mem_inter.mp h).2)]
      · rw [if_neg hj, add_zero]
        congr 1; ext k; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hkT, rfl | hkS⟩
          · exact absurd hkT hj
          · exact ⟨hkT, hkS⟩
        · rintro ⟨hkT, hkS⟩; exact ⟨hkT, Or.inr hkS⟩
    have hTij : (T ∩ insert i (insert j S)).card =
        (T ∩ S).card + (if i ∈ T then 1 else 0) + (if j ∈ T then 1 else 0) := by
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        have hEq : T ∩ insert i (insert j S) = insert i (T ∩ insert j S) := by
          ext k; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨hkT, rfl | hkS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hkT, hkS⟩
          · rintro (rfl | ⟨hkT, hkS⟩)
            · exact ⟨hi, Or.inl rfl⟩
            · exact ⟨hkT, Or.inr hkS⟩
        have hnot : i ∉ T ∩ insert j S := fun h => by
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp h).2 with rfl | h'
          · exact hij rfl
          · exact hiS h'
        rw [hEq, Finset.card_insert_of_notMem hnot, hTj]; omega
      · rw [if_neg hi, add_zero]
        have hEq : T ∩ insert i (insert j S) = T ∩ insert j S := by
          ext k; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨hkT, rfl | hkS⟩
            · exact absurd hkT hi
            · exact ⟨hkT, hkS⟩
          · rintro ⟨hkT, hkS⟩; exact ⟨hkT, Or.inr hkS⟩
        rw [hEq, hTj]
    rw [hTi, hTj, hTij, hbase]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · simp only [hi, hj, and_self, ite_true, pow_add, pow_one]; ring
    · simp only [hi, hj, and_false, ite_true, ite_false, add_zero, pow_add, pow_one]; ring
    · simp only [hi, hj, false_and, ite_true, ite_false, add_zero, pow_add, pow_one]; ring
    · simp only [hi, hj, and_self, ite_false, add_zero]; ring
  simp_rw [hwalsh4] at hcomb
  have hfilt :
      ∑ T ∈ subsetsLe5,
        zCoeff f T * (4 * if i ∈ T ∧ j ∈ T then 4 * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card else 0) =
      16 * ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T),
        zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro T _
    split_ifs <;> ring
  rw [hfilt] at hcomb
  linarith

/-- **Clean Pair 2-Manifold Structure & Euler Characteristic Derivative Identity**:
For every pointwise self-dual normalized `(14, 5)` Boolean function `f` and every isolated clean
coordinate pair `i ≠ j` (`defectDeg f i = 0`, `defectDeg f j = 0`, `pairSlack f i j = 0`):
1. `F(K).card = 8 + Q(K).card`,
2. Every vertex `v ∈ V(K)` has triangle degree `d_K(v) = 4 + (if v ∈ Q(K) then 1 else 0)` (in `{4, 5}`),
3. Every active edge `e ∈ E(K)` lies in **exactly 2** triangles of `F(K)`,
4. Euler characteristic `(V(K).card : ℤ) - E(K).card + F(K).card = 2`,
5. **Euler Characteristic Derivative Identity**: for every `S : Finset (Fin 14)` with `i ∉ S, j ∉ S`,
     `4 * (h(1_S) - h(1_{S∪{i}}) - h(1_{S∪{j}}) + h(1_{S∪{i,j}})) = 8 - 8 * χ(K[S])`,
   and consequently **`-1 ≤ χ(K[S]) ∧ χ(K[S]) ≤ 3`**! -/
theorem clean_pair_euler_derivative_identity_proof (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ k : Fin 14, f (fun m => decide (m = k)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    {i j : Fin 14} (hij : i ≠ j)
    (hi0 : defectDeg f i = 0) (hj0 : defectDeg f j = 0)
    (hclean : pairSlack f i j = 0) :
    ((cleanPairTris f i j).card : ℤ) = 8 + (cleanPairQ f i j).card ∧
    (∀ e ∈ cleanPairEdges f i j,
      ((cleanPairTris f i j).filter (fun t => e ⊆ t)).card = 2) ∧
    ((cleanPairVerts f i j).card : ℤ) - (cleanPairEdges f i j).card + (cleanPairTris f i j).card = 2 ∧
    (∀ S : Finset (Fin 14), i ∉ S → j ∉ S →
      4 * (hInt f (indVec14 S) - hInt f (indVec14 (insert i S)) -
           hInt f (indVec14 (insert j S)) + hInt f (indVec14 (insert i (insert j S)))) =
        8 - 8 * cleanPairInducedEuler f i j S ∧
      -1 ≤ cleanPairInducedEuler f i j S ∧ cleanPairInducedEuler f i j S ≤ 3) := by
  classical
  -- Step 1: Extract standard coefficient ranges from `hclean : pairSlack f i j = 0` + self-duality
  have hcs0 : ∀ T ∈ subsetsLe5, i ∈ T → j ∈ T → coeffSlack f T = 0 := by
    intro T hT hiT hjT
    have hmem : T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) :=
      Finset.mem_filter.mpr ⟨hT, hiT, hjT⟩
    have hle := Finset.single_le_sum (fun T' _ => coeffSlack_nonneg f T') hmem
    have hnn := coeffSlack_nonneg f T
    unfold pairSlack at hclean
    omega
  have hz_even : ∀ T ∈ subsetsLe5, Even T.card → zCoeff f T = 0 := by
    intro T hT hev
    exact zCoeff_eq_zero_of_self_dual_even f hdeg hsd (Finset.mem_filter.mp hT).2 hev
  have hz3_std : ∀ k : Fin 14, k ≠ i → k ≠ j →
      zCoeff f {i, j, k} = -1 ∨ zCoeff f {i, j, k} = 0 := by
    intro k hki hkj
    let T : Finset (Fin 14) := {i, j, k}
    have hTcard : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]),
        Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
    have hT5 : T ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩
    have hc0 := hcs0 T hT5 (by simp [T]) (by simp [T])
    unfold coeffSlack at hc0
    simp only [hTcard] at hc0
    change zCoeff f {i, j, k} * (zCoeff f {i, j, k} + 1) = 0 at hc0
    rcases mul_eq_zero.mp hc0 with h | h
    · exact Or.inr h
    · exact Or.inl (by omega)
  have hz5_std : ∀ t : Finset (Fin 14), t.card = 3 → i ∉ t → j ∉ t →
      zCoeff f (insert i (insert j t)) = 0 ∨ zCoeff f (insert i (insert j t)) = 1 := by
    intro t ht hi hj
    let T := insert i (insert j t)
    have hTcard : T.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hi]),
        Finset.card_insert_of_notMem hj, ht]
    have hT5 : T ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩
    have hc0 := hcs0 T hT5 (by simp [T]) (by simp [T])
    unfold coeffSlack at hc0
    simp only [hTcard] at hc0
    change zCoeff f (insert i (insert j t)) * (zCoeff f (insert i (insert j t)) - 1) = 0 at hc0
    rcases mul_eq_zero.mp hc0 with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  -- Helper: defect edge `{i, j}` is NOT in `E_f` since `defectDeg f i = 0`!
  have hno_def_i : ∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true := by
    intro k hki
    by_contra hf
    have hfalse : f (fun m => decide (m = i ∨ m = k)) = false := by
      cases hval : f (fun m => decide (m = i ∨ m = k))
      · rfl
      · exact absurd hval hf
    have hge1 : (1 : ℤ) ≤ defectDeg f i := by
      unfold defectDeg
      have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
      have hle : (if f (fun r => decide (r = i ∨ r = k)) = false then (1 : ℤ) else 0) ≤
          ∑ m ∈ Finset.univ.erase i, if f (fun r => decide (r = i ∨ r = m)) = false then (1 : ℤ) else 0 :=
        Finset.single_le_sum
          (f := fun m => if f (fun r => decide (r = i ∨ r = m)) = false then (1 : ℤ) else 0)
          (fun _ _ => by split_ifs <;> omega) hmem
      rw [hfalse] at hle; simpa using hle
    omega
  have hno_def_j : ∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true := by
    intro k hkj
    by_contra hf
    have hfalse : f (fun m => decide (m = j ∨ m = k)) = false := by
      cases hval : f (fun m => decide (m = j ∨ m = k))
      · rfl
      · exact absurd hval hf
    have hge1 : (1 : ℤ) ≤ defectDeg f j := by
      unfold defectDeg
      have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
      have hle : (if f (fun r => decide (r = j ∨ r = k)) = false then (1 : ℤ) else 0) ≤
          ∑ m ∈ Finset.univ.erase j, if f (fun r => decide (r = j ∨ r = m)) = false then (1 : ℤ) else 0 :=
        Finset.single_le_sum
          (f := fun m => if f (fun r => decide (r = j ∨ r = m)) = false then (1 : ℤ) else 0)
          (fun _ _ => by split_ifs <;> omega) hmem
      rw [hfalse] at hle; simpa using hle
    omega
  -- Step 2: Decompose ANY sum `∑ T ∈ subsetsLe5.filter (i ∈ T ∧ j ∈ T), zCoeff f T * g (T \ {i, j})`
  -- into `- ∑ k ∈ Q, g {k} + ∑ t ∈ F(K), g t`!
  have hpair_sum_decomp : ∀ g : Finset (Fin 14) → ℤ,
      ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T * g (T \ {i, j}) =
        (∑ t ∈ cleanPairTris f i j, g t) - (∑ k ∈ cleanPairQ f i j, g {k}) := by
    intro g
    -- Partition `subsetsLe5.filter (i ∈ T ∧ j ∈ T)` by `T.card ∈ {2, 3, 4, 5}` (2 and 4 vanish by self-duality!)
    have hsub_le5 :
        ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T * g (T \ {i, j}) =
        (∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j})) +
        (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j})) := by
      rw [Finset.sum_filter, sum_subsetsLe5_eq_layers, sum_range_six]
      have hzero_layer : ∀ r : ℕ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4) →
          ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin 14)),
            (if i ∈ T ∧ j ∈ T then zCoeff f T * g (T \ {i, j}) else 0) = 0 := by
        intro r hr
        apply Finset.sum_eq_zero; intro T hT
        have hc := (Finset.mem_powersetCard.mp hT).2
        split_ifs with hijT
        · rcases hr with rfl | rfl | rfl | rfl
          · have : 2 ≤ T.card := by
              have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
              have := Finset.card_le_card hsub; rw [Finset.card_pair hij] at this; exact this
            omega
          · have : 2 ≤ T.card := by
              have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
              have := Finset.card_le_card hsub; rw [Finset.card_pair hij] at this; exact this
            omega
          · rw [hz_even T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩) ⟨1, by omega⟩, zero_mul]
          · rw [hz_even T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩) ⟨2, by omega⟩, zero_mul]
        · rfl
      rw [hzero_layer 0 (by simp), hzero_layer 1 (by simp), hzero_layer 2 (by simp), hzero_layer 4 (by simp)]
      simp only [Finset.sum_filter]; ring
    rw [hsub_le5]
    -- Biject card-3 terms with `Q` and card-5 terms with `F(K)`!
    have h3 :
        ∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j}) = - ∑ k ∈ cleanPairQ f i j, g {k} := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => ({i, j, k} : Finset (Fin 14))) ?_ ?_ ?_ ?_
      · intro k hk _
        simp only [cleanPairQ, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, by simp, by simp⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, hk.1.symm]),
          Finset.card_insert_of_notMem (by simp [hk.2.1.symm]), Finset.card_singleton]
      · intro k₁ hk₁ _ k₂ hk₂ _ hEq
        simp only [cleanPairQ, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have : k₁ ∈ ({i, j, k₂} : Finset (Fin 14)) := hEq ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact absurd rfl hk₁.1
        · exact absurd rfl hk₁.2.1
        · rfl
      · intro T hT hne
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
        have hcard1 : (T \ {i, j}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, hT.1, Finset.card_pair hij]
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
        have hkT : k ∈ T \ {i, j} := hk ▸ Finset.mem_singleton_self k
        have hki : k ≠ i := fun h => by simp [h] at hkT
        have hkj : k ≠ j := fun h => by simp [h] at hkT
        have hTeq : ({i, j, k} : Finset (Fin 14)) = T := by
          have hu := Finset.union_sdiff_of_subset hsub
          rw [hk] at hu
          rw [← hu]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
        have hz_neg1 : zCoeff f {i, j, k} = -1 := by
          rcases hz3_std k hki hkj with h | h
          · exact h
          · rw [← hTeq, h, zero_mul] at hne; exact absurd rfl hne
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkj, hz_neg1⟩, ?_, hTeq⟩
        intro hg0; apply hne
        have hg0' : g {k} = 0 := by omega
        rw [hk, hg0', mul_zero]
      · intro k hk _
        simp only [cleanPairQ, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hsdiff : ({i, j, k} : Finset (Fin 14)) \ {i, j} = {k} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simp [hk.1, hk.2.1]⟩
        rw [hk.2.2, hsdiff]; ring
    have h5 :
        ∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j}) = ∑ t ∈ cleanPairTris f i j, g t := by
      symm
      refine Finset.sum_bij_ne_zero (fun t _ _ => insert i (insert j t)) ?_ ?_ ?_ ?_
      · intro t ht _
        simp only [cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, by simp, by simp⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, ht.2.1]),
          Finset.card_insert_of_notMem ht.2.2.1, ht.1]
      · intro t₁ ht₁ _ t₂ ht₂ _ hEq
        simp only [cleanPairTris, Finset.mem_filter] at ht₁ ht₂
        have hs1 : insert i (insert j t₁) \ {i, j} = t₁ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact ht₁.2.1 hx; exact ht₁.2.2.1 hx⟩
        have hs2 : insert i (insert j t₂) \ {i, j} = t₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact ht₂.2.1 hx; exact ht₂.2.2.1 hx⟩
        rw [← hs1, ← hs2, hEq]
      · intro T hT hne
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
        let t := T \ {i, j}
        have ht3 : t.card = 3 := by rw [Finset.card_sdiff_of_subset hsub, hT.1, Finset.card_pair hij]
        have hit : i ∉ t := by simp [t]
        have hjt : j ∉ t := by simp [t]
        have hTeq : insert i (insert j t) = T := by
          have hu := Finset.union_sdiff_of_subset hsub
          rw [← hu]; ext x; simp [t]; tauto
        have hz1 : zCoeff f (insert i (insert j t)) = 1 := by
          rcases hz5_std t ht3 hit hjt with h | h
          · rw [← hTeq, h, zero_mul] at hne; exact absurd rfl hne
          · exact h
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
          hit, hjt, hz1⟩, ?_, hTeq⟩
        intro hg0; apply hne; simp [t] at hg0; rw [hg0, mul_zero]
      · intro t ht _
        simp only [cleanPairTris, Finset.mem_filter] at ht
        have hs : insert i (insert j t) \ {i, j} = t := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact ht.2.1 hx; exact ht.2.2.1 hx⟩
        rw [ht.2.2.2, hs, one_mul]
    rw [h3, h5]; ring
  -- Step 3: `F(K).card = 8 + Q(K).card` from `self_dual_pair_incidence_deg5_dim14`!
  have hF_eq : ((cleanPairTris f i j).card : ℤ) = 8 + (cleanPairQ f i j).card := by
    have hp := self_dual_pair_incidence_deg5_dim14 f hdeg h0 h1 hsd hij
    have hnot_def : f (fun m => decide (m = i ∨ m = j)) = true := hno_def_i j hij.symm
    rw [hnot_def] at hp
    simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero] at hp
    have hd := hpair_sum_decomp (fun _ => (1 : ℤ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hd
    linarith
  -- Step 4: Every edge `e = {a, b}` disjoint from `{i, j}` has EVEN triangle degree!
  have hedge_even : ∀ e : Finset (Fin 14), e.card = 2 → i ∉ e → j ∉ e →
      Even ((cleanPairTris f i j).filter (fun t => e ⊆ t)).card := by
    intro e he2 hie hje
    let U := insert i (insert j e)
    have hU4 : U.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hie]),
        Finset.card_insert_of_notMem hje, he2]
    have hbd := self_dual_quintic_boundary_even f hdeg hsd hU4
    -- Biject `{T ∈ powersetCard 5 | U ⊆ T ∧ z_T = 1}` with `(cleanPairTris f i j).filter (e ⊆ ·)`!
    have hsum_eq :
        (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T), zCoeff f T) =
        (((cleanPairTris f i j).filter (fun t => e ⊆ t)).card : ℤ) := by
      have hcard_sum : (((cleanPairTris f i j).filter (fun t => e ⊆ t)).card : ℤ) =
          ∑ _ ∈ (cleanPairTris f i j).filter (fun t => e ⊆ t), (1 : ℤ) := by simp
      rw [hcard_sum]
      symm
      refine Finset.sum_bij_ne_zero (fun t _ _ => insert i (insert j t)) ?_ ?_ ?_ ?_
      · intro t ht _
        have htF := (Finset.mem_filter.mp ht).1
        have het := (Finset.mem_filter.mp ht).2
        simp only [cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at htF
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hij, htF.2.1]),
            Finset.card_insert_of_notMem htF.2.2.1, htF.1]
        · intro x hx
          simp only [U, Finset.mem_insert] at hx ⊢
          rcases hx with rfl | rfl | hxe
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (het hxe))
      · intro t₁ ht₁ _ t₂ ht₂ _ hEq
        have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
        have hs1 : insert i (insert j t₁) \ {i, j} = t₁ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact h1'.1 hx; exact h1'.2.1 hx⟩
        have hs2 : insert i (insert j t₂) \ {i, j} = t₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact h2'.1 hx; exact h2'.2.1 hx⟩
        rw [← hs1, ← hs2, hEq]
      · intro T hT hne
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hiT : i ∈ T := hT.2 (by simp [U])
        have hjT : j ∈ T := hT.2 (by simp [U])
        have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        let t := T \ {i, j}
        have ht3 : t.card = 3 := by rw [Finset.card_sdiff_of_subset hsub, hT.1, Finset.card_pair hij]
        have hit : i ∉ t := by simp [t]
        have hjt : j ∉ t := by simp [t]
        have het : e ⊆ t := by
          intro x hxe
          refine Finset.mem_sdiff.mpr ⟨hT.2 (by simp [U, hxe]), ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hie hxe
          · exact hje hxe
        have hTeq : insert i (insert j t) = T := by
          have hu := Finset.union_sdiff_of_subset hsub
          rw [← hu]; ext x; simp [t]; tauto
        have hz1 : zCoeff f (insert i (insert j t)) = 1 := by
          rcases hz5_std t ht3 hit hjt with h | h
          · rw [hTeq] at h; exact absurd h hne
          · exact h
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
          hit, hjt, hz1⟩, het⟩, one_ne_zero, hTeq⟩
      · intro t ht _
        have htF := (Finset.mem_filter.mp ht).1
        exact ((Finset.mem_filter.mp htF).2.2.2).symm
    rw [hsum_eq] at hbd
    obtain ⟨m, hm⟩ := hbd
    refine ⟨m.toNat, ?_⟩; omega
  -- Step 5: Every vertex `k ∉ {i, j}` has triangle degree `d_K(k) = 4 * f(e_i+e_j+e_k) + 1_{k ∈ Q}` ∈ `{0, 4, 5}`!
  have hvert_deg : ∀ k : Fin 14, k ≠ i → k ≠ j →
      (((cleanPairTris f i j).filter (fun t => k ∈ t)).card : ℤ) =
        4 * (if f (indVec14 {i, j, k}) then (1 : ℤ) else 0) + (if k ∈ cleanPairQ f i j then 1 else 0) := by
    intro k hki hkj
    -- Evaluate `four_second_deriv_hInt_eq_walsh` at `S = {k}` (with `S = ∅` subtracted!):
    -- At `S = {k}`: `(-1)^(|t ∩ {k}|) = 1 - 2 * 1_{k ∈ t}`!
    have hk_not_ij : i ∉ ({k} : Finset (Fin 14)) ∧ j ∉ ({k} : Finset (Fin 14)) :=
      ⟨by simp [hki.symm], by simp [hkj.symm]⟩
    have h0_eq := four_second_deriv_hInt_eq_walsh f hdeg hsd hij (Finset.notMem_empty i) (Finset.notMem_empty j)
    have hk_eq := four_second_deriv_hInt_eq_walsh f hdeg hsd hij hk_not_ij.1 hk_not_ij.2
    -- Subtract `hk_eq` from `h0_eq`!
    -- LHS of `h0_eq`: `4 * (h(0) - h(e_i) - h(e_j) + h(e_i+e_j)) = 4 * (1 - (-1) - (-1) + (-1)) = 8`!
    have hlhs0 :
        4 * (hInt f (indVec14 ∅) - hInt f (indVec14 (insert i ∅)) -
             hInt f (indVec14 (insert j ∅)) + hInt f (indVec14 (insert i (insert j ∅)))) = 8 := by
      have ha : indVec14 (∅ : Finset (Fin 14)) = fun _ => false := by funext m; simp [indVec14]
      have hb : indVec14 (insert i (∅ : Finset (Fin 14))) = fun m => decide (m = i) := by funext m; simp [indVec14]
      have hc : indVec14 (insert j (∅ : Finset (Fin 14))) = fun m => decide (m = j) := by funext m; simp [indVec14]
      have hd : indVec14 (insert i (insert j (∅ : Finset (Fin 14)))) = fun m => decide (m = i ∨ m = j) := by
        funext m; simp [indVec14]
      rw [ha, hb, hc, hd]
      unfold hInt boolToInt
      rw [h0, h1 i, h1 j, hno_def_i j hij.symm]; norm_num
    -- LHS of `hk_eq`: `4 * (h(e_k) - h(e_i+e_k) - h(e_j+e_k) + h(e_i+e_j+e_k)) = 4 * (-1 - (-1) - (-1) + (1 - 2f(e_i+e_j+e_k))) = 8 - 8 f(e_i+e_j+e_k)`!
    have hlhsk :
        4 * (hInt f (indVec14 {k}) - hInt f (indVec14 (insert i {k})) -
             hInt f (indVec14 (insert j {k})) + hInt f (indVec14 (insert i (insert j {k})))) =
        8 - 8 * (if f (indVec14 {i, j, k}) then (1 : ℤ) else 0) := by
      have ha : indVec14 ({k} : Finset (Fin 14)) = fun m => decide (m = k) := by funext m; simp [indVec14]
      have hb : indVec14 (insert i ({k} : Finset (Fin 14))) = fun m => decide (m = i ∨ m = k) := by funext m; simp [indVec14]
      have hc : indVec14 (insert j ({k} : Finset (Fin 14))) = fun m => decide (m = j ∨ m = k) := by funext m; simp [indVec14]
      rw [ha, hb, hc]
      unfold hInt boolToInt
      rw [h1 k, hno_def_i k hki, hno_def_j k hkj]
      cases f (indVec14 {i, j, k}) <;> norm_num
    -- RHS of `hk_eq` via `hpair_sum_decomp`:
    have hrhs_k := hpair_sum_decomp (fun A => (-1 : ℤ) ^ (A ∩ {k}).card)
    rw [hlhsk, hrhs_k] at hk_eq
    have htri_k :
        ∑ t ∈ cleanPairTris f i j, (-1 : ℤ) ^ (t ∩ {k}).card =
        ((cleanPairTris f i j).card : ℤ) - 2 * (((cleanPairTris f i j).filter (fun t => k ∈ t)).card : ℤ) := by
      have hterm : ∀ t ∈ cleanPairTris f i j,
          (-1 : ℤ) ^ (t ∩ {k}).card = 1 - 2 * (if k ∈ t then (1 : ℤ) else 0) := by
        intro t _
        by_cases hkt : k ∈ t
        · have : t ∩ {k} = {k} := by ext m; simp [hkt]
          rw [this, if_pos hkt]; norm_num
        · have : t ∩ {k} = ∅ := by ext m; simp [hkt]
          rw [this, if_neg hkt]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hq_k :
        ∑ m ∈ cleanPairQ f i j, (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card =
        ((cleanPairQ f i j).card : ℤ) - 2 * (if k ∈ cleanPairQ f i j then (1 : ℤ) else 0) := by
      have hterm : ∀ m ∈ cleanPairQ f i j,
          (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card = 1 - 2 * (if m = k then (1 : ℤ) else 0) := by
        intro m _
        by_cases hmk : m = k
        · subst hmk; simp
        · have : ({m} : Finset (Fin 14)) ∩ {k} = ∅ := by ext r; simp [hmk]
          rw [this, if_neg hmk]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter]
      by_cases hkQ : k ∈ cleanPairQ f i j
      · have hsing : (cleanPairQ f i j).filter (fun m => m = k) = {k} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hkQ, h⟩⟩
        rw [if_pos hkQ, hsing]; simp
      · have hemp : (cleanPairQ f i j).filter (fun m => m = k) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hm hEq; subst hEq; exact hkQ hm
        rw [if_neg hkQ, hemp]; simp
    rw [htri_k, hq_k] at hk_eq
    linarith
  -- Step 6: `d_K(k) ≠ 1` (so `d_K(k) ∈ {0, 4, 5}`, and `Q(K) ⊆ V(K)`!)
  have hvert_deg_ne1 : ∀ k : Fin 14, k ≠ i → k ≠ j →
      ((cleanPairTris f i j).filter (fun t => k ∈ t)).card ≠ 1 := by
    intro k hki hkj h1c
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1c
    have htmem : t ∈ (cleanPairTris f i j).filter (fun t => k ∈ t) := ht ▸ Finset.mem_singleton_self t
    have htF := (Finset.mem_filter.mp htmem).1
    have hkt := (Finset.mem_filter.mp htmem).2
    have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2
    have hne : (t.erase k).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hkt, ht3]; omega)
    obtain ⟨w, hw⟩ := hne
    have hwk : w ≠ k := Finset.ne_of_mem_erase hw
    have hwt : w ∈ t := Finset.mem_of_mem_erase hw
    let e : Finset (Fin 14) := {k, w}
    have he2 : e.card = 2 := Finset.card_pair hwk.symm
    have hie : i ∉ e := by
      have hit := (Finset.mem_filter.mp htF).2.1
      simp only [e, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl); exact hit hkt; exact hit hwt
    have hje : j ∉ e := by
      have hjt := (Finset.mem_filter.mp htF).2.2.1
      simp only [e, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl); exact hjt hkt; exact hjt hwt
    have hev := hedge_even e he2 hie hje
    have he_sing : (cleanPairTris f i j).filter (fun t' => e ⊆ t') = {t} := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ht'F, het'⟩
        have hkt' : k ∈ t' := het' (by simp [e])
        have : t' ∈ (cleanPairTris f i j).filter (fun s => k ∈ s) := Finset.mem_filter.mpr ⟨ht'F, hkt'⟩
        rw [ht] at this; exact Finset.mem_singleton.mp this
      · rintro rfl
        refine ⟨htF, ?_⟩
        intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    rw [he_sing, Finset.card_singleton] at hev
    obtain ⟨m, hm⟩ := hev; omega
  have hvert_deg_V : ∀ v ∈ cleanPairVerts f i j,
      (((cleanPairTris f i j).filter (fun t => v ∈ t)).card : ℤ) =
        4 + (if v ∈ cleanPairQ f i j then 1 else 0) := by
    intro v hv
    obtain ⟨t, htF, hvt⟩ := (Finset.mem_filter.mp hv).2
    have hvi : v ≠ i := fun h => (Finset.mem_filter.mp htF).2.1 (h ▸ hvt)
    have hvj : v ≠ j := fun h => (Finset.mem_filter.mp htF).2.2.1 (h ▸ hvt)
    have hpos : 1 ≤ ((cleanPairTris f i j).filter (fun t => v ∈ t)).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hvt⟩⟩
    have hne1 := hvert_deg_ne1 v hvi hvj
    have hd := hvert_deg v hvi hvj
    cases hfv : f (indVec14 {i, j, v})
    · simp only [hfv, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add] at hd
      by_cases hvQ : v ∈ cleanPairQ f i j
      · simp only [hvQ, ↓reduceIte] at hd
        have : ((cleanPairTris f i j).filter (fun t => v ∈ t)).card = 1 := by omega
        exact absurd this hne1
      · simp only [hvQ, ↓reduceIte] at hd
        have : ((cleanPairTris f i j).filter (fun t => v ∈ t)).card = 0 := by omega
        omega
    · simp only [hfv, ↓reduceIte, mul_one] at hd; exact hd
  have hQ_sub_V : cleanPairQ f i j ⊆ cleanPairVerts f i j := by
    intro k hk
    have hki := (Finset.mem_filter.mp hk).2.1
    have hkj := (Finset.mem_filter.mp hk).2.2.1
    have hd := hvert_deg k hki hkj
    have hne1 := hvert_deg_ne1 k hki hkj
    simp only [hk, ite_true] at hd
    have hpos : 0 < ((cleanPairTris f i j).filter (fun t => k ∈ t)).card := by
      cases f (indVec14 {i, j, k}) <;> simp at hd <;> omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
  -- Step 7: Every active edge `e ∈ E(K)` lies in **EXACTLY 2** triangles of `F(K)`!
  have hedge_eq2 : ∀ e ∈ cleanPairEdges f i j,
      ((cleanPairTris f i j).filter (fun t => e ⊆ t)).card = 2 := by
    intro e he
    have he2 : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    obtain ⟨t0, ht0F, het0⟩ := (Finset.mem_filter.mp he).2
    have hie : i ∉ e := fun hi => (Finset.mem_filter.mp ht0F).2.1 (het0 hi)
    have hje : j ∉ e := fun hj => (Finset.mem_filter.mp ht0F).2.2.1 (het0 hj)
    have hev := hedge_even e he2 hie hje
    have hpos : 1 ≤ ((cleanPairTris f i j).filter (fun t => e ⊆ t)).card :=
      Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨ht0F, het0⟩⟩
    by_contra hne2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
    have haV : a ∈ cleanPairVerts f i j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, t0, ht0F, het0 (by simp)⟩
    have hda_le5 : ((cleanPairTris f i j).filter (fun t => a ∈ t)).card ≤ 5 := by
      have := hvert_deg_V a haV; split_ifs at this <;> omega
    -- Since even, `≥ 1`, and `≠ 2`, we have `k = deg({a, b}) ≥ 4`!
    let Te := (cleanPairTris f i j).filter (fun t => ({a, b} : Finset (Fin 14)) ⊆ t)
    have hTe_ge4 : 4 ≤ Te.card := by
      change Even Te.card at hev
      change 1 ≤ Te.card at hpos
      change Te.card ≠ 2 at hne2
      obtain ⟨m, hm⟩ := hev; omega
    -- Each triangle `t ∈ Te` has a unique third vertex `w ∈ t \ {a, b}`.
    -- For each such `w`, edge `{a, w}` has EVEN degree `≥ 2`, so lies in at least ONE triangle `t' ∉ Te`
    -- (since `t' ∈ Te` would force `t' = {a, b, w} = t`, unique!).
    -- Each triangle `t' ∈ Ta \ Te` contains at most 2 vertices of `W = {w | {a, b, w} ∈ Te}`!
    let Ta := (cleanPairTris f i j).filter (fun t => a ∈ t)
    have hTe_sub_Ta : Te ⊆ Ta := fun t ht =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2 (by simp)⟩
    -- Count pairs `(t, t')` with `t ∈ Te, t' ∈ Ta \ Te` sharing a vertex `w ∉ {a, b}`:
    -- Each `t ∈ Te` has `≥ 1` such `t'`, while each `t' ∈ Ta \ Te` shares at most 2 vertices with `W` (since `t'.card = 3` and `a ∈ t'`)!
    have hTa_sdiff_ge2 : 2 ≤ (Ta \ Te).card := by
      have hcnt : Te.card ≤ 2 * (Ta \ Te).card := by
        -- For each `t ∈ Te`, pick its unique third vertex `w` and exhibit `t' ∈ Ta \ Te` with `w ∈ t'`!
        have hex_other : ∀ t ∈ Te, ∃ w ∈ t, w ≠ a ∧ w ≠ b ∧ ∃ t' ∈ Ta \ Te, w ∈ t' := by
          intro t ht
          have htF := (Finset.mem_filter.mp ht).1
          have hab_t := (Finset.mem_filter.mp ht).2
          have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2
          have hs1 : (t \ {a, b}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hab_t, ht3, Finset.card_pair hab]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hs1
          have hwt_sdiff : w ∈ t \ {a, b} := hw ▸ Finset.mem_singleton_self w
          have hwt : w ∈ t := (Finset.mem_sdiff.mp hwt_sdiff).1
          have hwa : w ≠ a := fun h => by simp [h] at hwt_sdiff
          have hwb : w ≠ b := fun h => by simp [h] at hwt_sdiff
          have ht_eq : t = {a, b, w} := by
            have hu := Finset.union_sdiff_of_subset hab_t
            rw [hw] at hu; rw [← hu]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          -- Edge `{a, w}` has even degree `≥ 2` (contains `t`), so there is `t' ≠ t` containing `{a, w}`!
          have hev_aw : Even ((cleanPairTris f i j).filter (fun s => ({a, w} : Finset (Fin 14)) ⊆ s)).card := by
            apply hedge_even {a, w} (Finset.card_pair hwa.symm)
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl); exact (Finset.mem_filter.mp htF).2.1 (hab_t (by simp))
              exact (Finset.mem_filter.mp htF).2.1 hwt
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl); exact (Finset.mem_filter.mp htF).2.2.1 (hab_t (by simp))
              exact (Finset.mem_filter.mp htF).2.2.1 hwt
          have ht_in_aw : t ∈ (cleanPairTris f i j).filter (fun s => ({a, w} : Finset (Fin 14)) ⊆ s) := by
            refine Finset.mem_filter.mpr ⟨htF, ?_⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hab_t (by simp); exact hwt
          have haw_ge2 : 2 ≤ ((cleanPairTris f i j).filter (fun s => ({a, w} : Finset (Fin 14)) ⊆ s)).card := by
            have hpos' : 1 ≤ ((cleanPairTris f i j).filter (fun s => ({a, w} : Finset (Fin 14)) ⊆ s)).card :=
              Finset.card_pos.mpr ⟨t, ht_in_aw⟩
            obtain ⟨m, hm⟩ := hev_aw; omega
          have hex_t' : ∃ t' ∈ (cleanPairTris f i j).filter (fun s => ({a, w} : Finset (Fin 14)) ⊆ s), t' ≠ t := by
            have hcard_er : 0 < (((cleanPairTris f i j).filter (fun s => ({a, w} : Finset (Fin 14)) ⊆ s)).erase t).card := by
              rw [Finset.card_erase_of_mem ht_in_aw]; omega
            obtain ⟨t', ht'⟩ := Finset.card_pos.mp hcard_er
            exact ⟨t', Finset.mem_of_mem_erase ht', Finset.ne_of_mem_erase ht'⟩
          obtain ⟨t', ht'aw, ht'net⟩ := hex_t'
          have ht'F := (Finset.mem_filter.mp ht'aw).1
          have haw_t' := (Finset.mem_filter.mp ht'aw).2
          have ht'notTe : t' ∉ Te := by
            intro hmem
            have hab_t' := (Finset.mem_filter.mp hmem).2
            have ht'3 : t'.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht'F).1).2
            have hsub3 : ({a, b, w} : Finset (Fin 14)) ⊆ t' := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hab_t' (by simp)
              · exact hab_t' (by simp)
              · exact haw_t' (by simp)
            have hcard3 : ({a, b, w} : Finset (Fin 14)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hwa.symm]),
                Finset.card_insert_of_notMem (by simp [hwb.symm]), Finset.card_singleton]
            have heq := Finset.eq_of_subset_of_card_le hsub3 (by omega)
            exact ht'net (ht_eq ▸ heq.symm)
          exact ⟨w, hwt, hwa, hwb, t', Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht'F, haw_t' (by simp)⟩, ht'notTe⟩,
            haw_t' (by simp)⟩
        -- Double-count pairs `(t, t') ∈ Te × (Ta \ Te)` with `((t \ {a, b}) ∩ t').Nonempty`:
        have h1 : Te.card ≤ ∑ t ∈ Te, ((Ta \ Te).filter (fun t' => ((t \ {a, b}) ∩ t').Nonempty)).card := by
          calc Te.card = ∑ _ ∈ Te, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum (fun t ht => by
                obtain ⟨w, hwt, hwa, hwb, t', ht', hwt'⟩ := hex_other t ht
                exact Finset.card_pos.mpr ⟨t', Finset.mem_filter.mpr ⟨ht',
                  ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwt, by simp [hwa, hwb]⟩, hwt'⟩⟩⟩⟩)
        have h2 : ∑ t ∈ Te, ((Ta \ Te).filter (fun t' => ((t \ {a, b}) ∩ t').Nonempty)).card ≤
            2 * (Ta \ Te).card := by
          calc _ = ∑ t ∈ Te, ∑ t' ∈ Ta \ Te, if ((t \ {a, b}) ∩ t').Nonempty then 1 else 0 := by
                apply Finset.sum_congr rfl; intro t _; simp
            _ = ∑ t' ∈ Ta \ Te, ∑ t ∈ Te, if ((t \ {a, b}) ∩ t').Nonempty then 1 else 0 := Finset.sum_comm
            _ ≤ ∑ _ ∈ Ta \ Te, 2 := by
                apply Finset.sum_le_sum; intro t' ht'
                -- At most 2 triangles `t ∈ Te` can have their unique third vertex inside `t'.erase a` (card 2)!
                have ht'a : a ∈ t' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht').1).2
                have ht'3 : t'.card = 3 :=
                  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht').1).1).1).2
                rw [← Finset.card_filter]
                have hle_er : (Te.filter (fun t => ((t \ {a, b}) ∩ t').Nonempty)).card ≤ (t'.erase a).card := by
                  -- Map each such `t ∈ Te` to its unique third vertex `w ∈ t \ {a, b}` (injective into `t'.erase a`!)
                  have hexw : ∀ t ∈ Te.filter (fun t => ((t \ {a, b}) ∩ t').Nonempty),
                      ∃ w ∈ t'.erase a, t = {a, b, w} := by
                    intro t ht
                    have htTe := (Finset.mem_filter.mp ht).1
                    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp ht).2
                    have hw1 := (Finset.mem_inter.mp hw).1
                    have hw2 := (Finset.mem_inter.mp hw).2
                    have hwa : w ≠ a := fun h => by simp [h] at hw1
                    have hwb : w ≠ b := fun h => by simp [h] at hw1
                    have hwt : w ∈ t := (Finset.mem_sdiff.mp hw1).1
                    have hab_t := (Finset.mem_filter.mp htTe).2
                    have ht3 : t.card = 3 :=
                      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp htTe).1).1).2
                    have hsub3 : ({a, b, w} : Finset (Fin 14)) ⊆ t := by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl | rfl; exact hab_t (by simp); exact hab_t (by simp); exact hwt
                    have hcard3 : ({a, b, w} : Finset (Fin 14)).card = 3 := by
                      rw [Finset.card_insert_of_notMem (by simp [hab, hwa.symm]),
                        Finset.card_insert_of_notMem (by simp [hwb.symm]), Finset.card_singleton]
                    exact ⟨w, Finset.mem_erase.mpr ⟨hwa, hw2⟩,
                      (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm⟩
                  have hsub_img : Te.filter (fun t => ((t \ {a, b}) ∩ t').Nonempty) ⊆
                      (t'.erase a).image (fun w => ({a, b, w} : Finset (Fin 14))) := by
                    intro t ht
                    obtain ⟨w, hw, rfl⟩ := hexw t ht
                    exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
                  exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
                have h2card : (t'.erase a).card = 2 := by rw [Finset.card_erase_of_mem ht'a, ht'3]
                omega
            _ = 2 * (Ta \ Te).card := by rw [Finset.sum_const, smul_eq_mul]; ring
        omega
      omega
    have hcard_Ta : Ta.card = Te.card + (Ta \ Te).card := by
      have := Finset.card_sdiff_of_subset hTe_sub_Ta
      have := Finset.card_le_card hTe_sub_Ta
      omega
    have hTa_le5 : Ta.card ≤ 5 := hda_le5
    omega
  -- Step 8: Euler Characteristic `χ(K) = 2`!
  have hchi2 :
      ((cleanPairVerts f i j).card : ℤ) - (cleanPairEdges f i j).card + (cleanPairTris f i j).card = 2 := by
    -- Double-count vertex-triangle incidences: `3 * F = 4 * V + Q`
    have h3F : 3 * ((cleanPairTris f i j).card : ℤ) =
        4 * ((cleanPairVerts f i j).card : ℤ) + (cleanPairQ f i j).card := by
      have hinc :
          ∑ t ∈ cleanPairTris f i j, (t.card : ℤ) =
          ∑ v ∈ cleanPairVerts f i j, (((cleanPairTris f i j).filter (fun t => v ∈ t)).card : ℤ) := by
        calc ∑ t ∈ cleanPairTris f i j, (t.card : ℤ)
            = ∑ t ∈ cleanPairTris f i j, ∑ v ∈ cleanPairVerts f i j, if v ∈ t then (1 : ℤ) else 0 := by
              apply Finset.sum_congr rfl; intro t ht
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              norm_cast; congr 1; ext v; simp only [Finset.mem_filter, cleanPairVerts, Finset.mem_univ, true_and]
              exact ⟨fun hv => ⟨⟨t, ht, hv⟩, hv⟩, fun h => h.2⟩
          _ = ∑ v ∈ cleanPairVerts f i j, ∑ t ∈ cleanPairTris f i j, if v ∈ t then (1 : ℤ) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro v _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hlhs : ∑ t ∈ cleanPairTris f i j, (t.card : ℤ) = 3 * ((cleanPairTris f i j).card : ℤ) := by
        have h3 : ∀ t ∈ cleanPairTris f i j, (t.card : ℤ) = 3 := fun t ht => by
          have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2; omega
        rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]; ring
      have hrhs : ∑ v ∈ cleanPairVerts f i j, (((cleanPairTris f i j).filter (fun t => v ∈ t)).card : ℤ) =
          4 * ((cleanPairVerts f i j).card : ℤ) + (cleanPairQ f i j).card := by
        rw [Finset.sum_congr rfl (fun v hv => hvert_deg_V v hv), Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
        have hfilt : (cleanPairVerts f i j).filter (fun v => v ∈ cleanPairQ f i j) = cleanPairQ f i j := by
          ext v; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hQ_sub_V h, h⟩⟩
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      linarith
    -- Double-count edge-triangle incidences: `2 * E = 3 * F`
    have h2E : 2 * ((cleanPairEdges f i j).card : ℤ) = 3 * ((cleanPairTris f i j).card : ℤ) := by
      have hinc :
          ∑ e ∈ cleanPairEdges f i j, (((cleanPairTris f i j).filter (fun t => e ⊆ t)).card : ℤ) =
          ∑ t ∈ cleanPairTris f i j, ((t.powersetCard 2).card : ℤ) := by
        calc ∑ e ∈ cleanPairEdges f i j, (((cleanPairTris f i j).filter (fun t => e ⊆ t)).card : ℤ)
            = ∑ e ∈ cleanPairEdges f i j, ∑ t ∈ cleanPairTris f i j, if e ⊆ t then (1 : ℤ) else 0 := by
              apply Finset.sum_congr rfl; intro e _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ t ∈ cleanPairTris f i j, ∑ e ∈ cleanPairEdges f i j, if e ⊆ t then (1 : ℤ) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro t ht
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext e
              simp only [Finset.mem_filter, cleanPairEdges, Finset.mem_powersetCard, Finset.subset_univ, true_and]
              exact ⟨fun ⟨⟨he2, _⟩, het⟩ => ⟨het, he2⟩, fun ⟨het, he2⟩ => ⟨⟨he2, t, ht, het⟩, het⟩⟩
      have hlhs : ∑ e ∈ cleanPairEdges f i j, (((cleanPairTris f i j).filter (fun t => e ⊆ t)).card : ℤ) =
          2 * ((cleanPairEdges f i j).card : ℤ) := by
        have h2 : ∀ e ∈ cleanPairEdges f i j, (((cleanPairTris f i j).filter (fun t => e ⊆ t)).card : ℤ) = 2 :=
          fun e he => by rw [hedge_eq2 e he]; norm_num
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring
      have hrhs : ∑ t ∈ cleanPairTris f i j, ((t.powersetCard 2).card : ℤ) =
          3 * ((cleanPairTris f i j).card : ℤ) := by
        have h3 : ∀ t ∈ cleanPairTris f i j, ((t.powersetCard 2).card : ℤ) = 3 := fun t ht => by
          have ht3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
          rw [Finset.card_powersetCard, ht3]; norm_num
        rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    linarith
  -- Step 9: Euler Characteristic Derivative Identity for ANY `S` disjoint from `{i, j}`!
  refine ⟨hF_eq, hedge_eq2, hchi2, ?_⟩
  intro S hiS hjS
  have hmain := four_second_deriv_hInt_eq_walsh f hdeg hsd hij hiS hjS
  rw [hpair_sum_decomp (fun A => (-1 : ℤ) ^ (A ∩ S).card)] at hmain
  -- For any 3-set `t`: `(-1)^(|t ∩ S|) = 1 - 2 * (|t ∩ S| - 2 * C(|t ∩ S|, 2) + 4 * C(|t ∩ S|, 3))`!
  have htri_id : ∀ t : Finset (Fin 14), t.card = 3 →
      (-1 : ℤ) ^ (t ∩ S).card =
        1 - 2 * (((t ∩ S).card : ℤ) - 2 * (((t ∩ S).powersetCard 2).card : ℤ) +
                 4 * (((t ∩ S).powersetCard 3).card : ℤ)) := by
    intro t ht3
    have hle3 : (t ∩ S).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    have hcases : (t ∩ S).card = 0 ∨ (t ∩ S).card = 1 ∨ (t ∩ S).card = 2 ∨ (t ∩ S).card = 3 := by omega
    rcases hcases with hc | hc | hc | hc <;> rw [hc] <;> decide
  have hsum_tris :
      ∑ t ∈ cleanPairTris f i j, (-1 : ℤ) ^ (t ∩ S).card =
      ((cleanPairTris f i j).card : ℤ) -
        2 * (4 * ((cleanPairVerts f i j ∩ S).card : ℤ) + ((cleanPairQ f i j ∩ S).card : ℤ) -
             4 * (((cleanPairEdges f i j).filter (fun e => e ⊆ S)).card : ℤ) +
             4 * (((cleanPairTris f i j).filter (fun t => t ⊆ S)).card : ℤ)) := by
    have hcongr :
        ∑ t ∈ cleanPairTris f i j, (-1 : ℤ) ^ (t ∩ S).card =
        ∑ t ∈ cleanPairTris f i j,
          (1 - 2 * (((t ∩ S).card : ℤ) - 2 * (((t ∩ S).powersetCard 2).card : ℤ) +
                    4 * (((t ∩ S).powersetCard 3).card : ℤ))) :=
      Finset.sum_congr rfl (fun t ht => htri_id t (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    -- Term 1: `∑ t ∈ F, |t ∩ S| = 4 * |V ∩ S| + |Q ∩ S|`
    have ht1 :
        ∑ t ∈ cleanPairTris f i j, ((t ∩ S).card : ℤ) =
        4 * ((cleanPairVerts f i j ∩ S).card : ℤ) + ((cleanPairQ f i j ∩ S).card : ℤ) := by
      calc ∑ t ∈ cleanPairTris f i j, ((t ∩ S).card : ℤ)
          = ∑ t ∈ cleanPairTris f i j, ∑ v ∈ cleanPairVerts f i j ∩ S, if v ∈ t then (1 : ℤ) else 0 := by
            apply Finset.sum_congr rfl; intro t ht
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            norm_cast; congr 1; ext v
            simp only [Finset.mem_filter, Finset.mem_inter, cleanPairVerts, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hvt, hvS⟩ => ⟨⟨⟨t, ht, hvt⟩, hvS⟩, hvt⟩, fun h => ⟨h.2, h.1.2⟩⟩
        _ = ∑ v ∈ cleanPairVerts f i j ∩ S, ∑ t ∈ cleanPairTris f i j, if v ∈ t then (1 : ℤ) else 0 := Finset.sum_comm
        _ = ∑ v ∈ cleanPairVerts f i j ∩ S, (4 + if v ∈ cleanPairQ f i j then (1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl; intro v hv
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact hvert_deg_V v (Finset.mem_inter.mp hv).1
        _ = 4 * ((cleanPairVerts f i j ∩ S).card : ℤ) + ((cleanPairQ f i j ∩ S).card : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
            have hfilt : (cleanPairVerts f i j ∩ S).filter (fun v => v ∈ cleanPairQ f i j) =
                cleanPairQ f i j ∩ S := by
              ext v; simp only [Finset.mem_filter, Finset.mem_inter]
              exact ⟨fun ⟨⟨_, hvS⟩, hvQ⟩ => ⟨hvQ, hvS⟩, fun ⟨hvQ, hvS⟩ => ⟨⟨hQ_sub_V hvQ, hvS⟩, hvQ⟩⟩
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    -- Term 2: `∑ t ∈ F, |powersetCard 2 (t ∩ S)| = 2 * |E(K[S])|`
    have ht2 :
        ∑ t ∈ cleanPairTris f i j, (((t ∩ S).powersetCard 2).card : ℤ) =
        2 * (((cleanPairEdges f i j).filter (fun e => e ⊆ S)).card : ℤ) := by
      calc ∑ t ∈ cleanPairTris f i j, (((t ∩ S).powersetCard 2).card : ℤ)
          = ∑ t ∈ cleanPairTris f i j, ∑ e ∈ (cleanPairEdges f i j).filter (fun e => e ⊆ S),
              if e ⊆ t then (1 : ℤ) else 0 := by
            apply Finset.sum_congr rfl; intro t ht
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            norm_cast; congr 1; ext e
            simp only [Finset.mem_filter, Finset.mem_powersetCard, cleanPairEdges, Finset.subset_univ, true_and]
            constructor
            · rintro ⟨heint, he2⟩
              have het : e ⊆ t := Finset.Subset.trans heint Finset.inter_subset_left
              have heS : e ⊆ S := Finset.Subset.trans heint Finset.inter_subset_right
              exact ⟨⟨⟨he2, t, ht, het⟩, heS⟩, het⟩
            · rintro ⟨⟨⟨he2, _⟩, heS⟩, het⟩
              exact ⟨Finset.subset_inter het heS, he2⟩
        _ = ∑ e ∈ (cleanPairEdges f i j).filter (fun e => e ⊆ S),
              ∑ t ∈ cleanPairTris f i j, if e ⊆ t then (1 : ℤ) else 0 := Finset.sum_comm
        _ = ∑ e ∈ (cleanPairEdges f i j).filter (fun e => e ⊆ S), (2 : ℤ) := by
            apply Finset.sum_congr rfl; intro e he
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              hedge_eq2 e (Finset.mem_filter.mp he).1]; norm_num
        _ = 2 * (((cleanPairEdges f i j).filter (fun e => e ⊆ S)).card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    -- Term 3: `∑ t ∈ F, |powersetCard 3 (t ∩ S)| = |F(K[S])|`
    have ht3 :
        ∑ t ∈ cleanPairTris f i j, (((t ∩ S).powersetCard 3).card : ℤ) =
        (((cleanPairTris f i j).filter (fun t => t ⊆ S)).card : ℤ) := by
      have hterm : ∀ t ∈ cleanPairTris f i j,
          (((t ∩ S).powersetCard 3).card : ℤ) = if t ⊆ S then (1 : ℤ) else 0 := by
        intro t ht
        have ht3' : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
        rw [Finset.card_powersetCard]
        by_cases htS : t ⊆ S
        · rw [if_pos htS, Finset.inter_eq_left.mpr htS, ht3']; norm_num
        · rw [if_neg htS]
          have hlt : (t ∩ S).card < 3 := by
            by_contra hge
            have heq : t ∩ S = t :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            exact htS (heq ▸ Finset.inter_subset_right)
          rw [Nat.choose_eq_zero_of_lt hlt]; norm_num
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [ht1, ht2, ht3]; ring
  have hsum_q :
      ∑ k ∈ cleanPairQ f i j, (-1 : ℤ) ^ (({k} : Finset (Fin 14)) ∩ S).card =
      ((cleanPairQ f i j).card : ℤ) - 2 * ((cleanPairQ f i j ∩ S).card : ℤ) := by
    have hterm : ∀ k ∈ cleanPairQ f i j,
        (-1 : ℤ) ^ (({k} : Finset (Fin 14)) ∩ S).card = 1 - 2 * (if k ∈ S then (1 : ℤ) else 0) := by
      intro k _
      by_cases hkS : k ∈ S
      · have : ({k} : Finset (Fin 14)) ∩ S = {k} := by ext m; simp [hkS]
        rw [this, if_pos hkS]; norm_num
      · have : ({k} : Finset (Fin 14)) ∩ S = ∅ := by ext m; simp [hkS]
        rw [this, if_neg hkS]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    have hfilt : (cleanPairQ f i j).filter (fun k => k ∈ S) = cleanPairQ f i j ∩ S := by ext k; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_tris, hsum_q] at hmain
  have heuler_eq :
      4 * (hInt f (indVec14 S) - hInt f (indVec14 (insert i S)) -
           hInt f (indVec14 (insert j S)) + hInt f (indVec14 (insert i (insert j S)))) =
      8 - 8 * cleanPairInducedEuler f i j S := by
    unfold cleanPairInducedEuler
    linarith
  have hbd_h : ∀ x : Fin 14 → Bool, -1 ≤ hInt f x ∧ hInt f x ≤ 1 := by
    intro x; unfold hInt boolToInt; cases f x <;> omega
  have h1' := hbd_h (indVec14 S)
  have h2' := hbd_h (indVec14 (insert i S))
  have h3' := hbd_h (indVec14 (insert j S))
  have h4' := hbd_h (indVec14 (insert i (insert j S)))
  exact ⟨heuler_eq, by linarith, by linarith⟩

/-! ### Part 4: Self-Contained Raw-Walsh Wrappers for Trusted Statement Surface (`Challenge.lean`) -/

/-- Exact relation between the raw Walsh–Fourier sum over `{0,1}^14` and `zCoeff f T`:
`∑ x, (if f x then -1 else 1) * ∏ a ∈ T, (if x a then -1 else 1) = 1024 * zCoeff f T`. -/
lemma rawWalsh14_eq_1024_mul_zCoeff (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    {T : Finset (Fin 14)} (hT : T ∈ subsetsLe5) :
    (∑ x : Fin 14 → Bool,
      (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) =
    1024 * zCoeff f T := by
  have hh : ∀ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) = hInt f x := by
    intro x; unfold hInt boolToInt; cases f x <;> rfl
  simp_rw [hh]
  change (∑ x : Fin 14 → Bool, hInt f x * walshSign T x) = 1024 * zCoeff f T
  have h16 : 16 * (∑ x : Fin 14 → Bool, hInt f x * walshSign T x) = 16384 * zCoeff f T := by
    calc 16 * (∑ x : Fin 14 → Bool, hInt f x * walshSign T x)
        = ∑ x : Fin 14 → Bool, (16 * hInt f x) * walshSign T x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ x : Fin 14 → Bool, (∑ U ∈ subsetsLe5, zCoeff f U * walshSign U x) * walshSign T x := by
          apply Finset.sum_congr rfl; intro x _; rw [walsh_expansion_deg5_dim14 f hdeg x]
      _ = ∑ U ∈ subsetsLe5, zCoeff f U * (∑ x : Fin 14 → Bool, walshSign U x * walshSign T x) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro U _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ U ∈ subsetsLe5, zCoeff f U * (if U = T then (2 : ℤ) ^ 14 else 0) := by
          apply Finset.sum_congr rfl; intro U _; rw [sum_walshSign_mul]
      _ = 16384 * zCoeff f T := by
          rw [Finset.sum_eq_single T]
          · norm_num; ring
          · intro U _ hne; simp [hne]
          · intro h; exact absurd hT h
  omega

/-- Raw-Walsh version of `s2_eq_90_exists_isolated_clean_pair_proof` for `Challenge.lean`. -/
theorem s2_eq_90_exists_isolated_clean_pair_raw
    (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : (Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90) :
    ∃ i j : Fin 14, i ≠ j ∧
      (∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true) ∧
      (∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true) ∧
      (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 3 →
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = -1024 ∨
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0) ∧
      (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 5 →
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0 ∨
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 1024) := by
  obtain ⟨i, j, hij, hi0, hj0, hclean⟩ :=
    s2_eq_90_exists_isolated_clean_pair_proof f hdeg h0 h1 hsd hs2
  have hno_def : ∀ u : Fin 14, defectDeg f u = 0 → ∀ k : Fin 14, k ≠ u →
      f (fun m => decide (m = u ∨ m = k)) = true := by
    intro u hu0 k hku
    by_contra hf
    have hfalse : f (fun m => decide (m = u ∨ m = k)) = false := by
      cases hval : f (fun m => decide (m = u ∨ m = k))
      · rfl
      · exact absurd hval hf
    have hge1 : (1 : ℤ) ≤ defectDeg f u := by
      unfold defectDeg
      have hmem : k ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hku, Finset.mem_univ k⟩
      have hle : (if f (fun r => decide (r = u ∨ r = k)) = false then (1 : ℤ) else 0) ≤
          ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0 :=
        Finset.single_le_sum
          (f := fun m => if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0)
          (fun _ _ => by split_ifs <;> omega) hmem
      rw [hfalse] at hle; simpa using hle
    omega
  have hcs0 : ∀ T ∈ subsetsLe5, i ∈ T → j ∈ T → coeffSlack f T = 0 := by
    intro T hT hiT hjT
    have hmem : T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) := Finset.mem_filter.mpr ⟨hT, hiT, hjT⟩
    have hle := Finset.single_le_sum (fun T' _ => coeffSlack_nonneg f T') hmem
    have hnn := coeffSlack_nonneg f T
    unfold pairSlack at hclean; omega
  refine ⟨i, j, hij, hno_def i hi0, hno_def j hj0, ?_, ?_⟩
  · intro T hiT hjT hcard3
    have hT5 : T ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩
    rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]
    have hc := hcs0 T hT5 hiT hjT
    unfold coeffSlack at hc; simp only [hcard3] at hc
    change zCoeff f T * (zCoeff f T + 1) = 0 at hc
    rcases mul_eq_zero.mp hc with h | h <;> [right; left] <;> omega
  · intro T hiT hjT hcard5
    have hT5 : T ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩
    rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]
    have hc := hcs0 T hT5 hiT hjT
    unfold coeffSlack at hc; simp only [hcard5] at hc
    change zCoeff f T * (zCoeff f T - 1) = 0 at hc
    rcases mul_eq_zero.mp hc with h | h <;> [left; right] <;> omega

/-- Raw-Walsh version of `s2_eq_91_exists_low_anomaly_pair_proof` for `Challenge.lean`. -/
theorem s2_eq_91_exists_low_anomaly_pair_raw
    (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x))
    (hs2 : (Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91) :
    let rawPairSlack : Fin 14 → Fin 14 → ℤ := fun i j =>
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T),
        let z := (∑ x : Fin 14 → Bool,
          (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
        if T.card = 1 then (z - 1) * (z - 2)
        else if T.card = 2 ∨ T.card = 3 then z * (z + 1)
        else if T.card = 4 ∨ T.card = 5 then z * (z - 1)
        else 0
    (∃ i j : Fin 14, i ≠ j ∧ rawPairSlack i j ≤ 2) ∧
    ((∀ i j : Fin 14, i ≠ j → 2 ≤ rawPairSlack i j) →
      42 ≤ ((Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter (fun P =>
        ∀ i ∈ P, ∀ j ∈ P, i ≠ j → rawPairSlack i j = 2)).card) := by
  intro rawPairSlack
  have hps_eq : ∀ i j : Fin 14, rawPairSlack i j = pairSlack f i j := by
    intro i j
    unfold rawPairSlack pairSlack
    have hfilt : (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T) =
        subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) := by
      ext T; simp [subsetsLe5, and_assoc]
    rw [hfilt]
    apply Finset.sum_congr rfl; intro T hT
    have hT5 : T ∈ subsetsLe5 := (Finset.mem_filter.mp hT).1
    have hz : (∑ x : Fin 14 → Bool,
        (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = zCoeff f T := by
      rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]
      exact Int.mul_ediv_cancel_left (zCoeff f T) (by norm_num)
    dsimp only; rw [hz]; rfl
  simp_rw [hps_eq]
  exact s2_eq_91_exists_low_anomaly_pair_proof f hdeg h0 h1 hsd hs2

/-- Raw-Walsh version of `clean_pair_euler_derivative_identity_proof` for `Challenge.lean`. -/
theorem clean_pair_euler_derivative_identity_raw
    (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ k : Fin 14, f (fun m => decide (m = k)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    {i j : Fin 14} (hij : i ≠ j)
    (hi0 : ∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true)
    (hj0 : ∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true)
    (hclean3 : ∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 3 →
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = -1024 ∨
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0)
    (hclean5 : ∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 5 →
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0 ∨
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 1024) :
    let F : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Fin 14)).powersetCard 3 |>.filter (fun t =>
      i ∉ t ∧ j ∉ t ∧
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
        (∏ a ∈ insert i (insert j t), if x a then (-1 : ℤ) else 1)) = 1024)
    let Q : Finset (Fin 14) := Finset.univ.filter (fun k =>
      k ≠ i ∧ k ≠ j ∧
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
        (∏ a ∈ ({i, j, k} : Finset (Fin 14)), if x a then (-1 : ℤ) else 1)) = -1024)
    let E : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter (fun e =>
      ∃ t ∈ F, e ⊆ t)
    let V : Finset (Fin 14) := Finset.univ.filter (fun v => ∃ t ∈ F, v ∈ t)
    (F.card : ℤ) = 8 + Q.card ∧
    (∀ e ∈ E, (F.filter (fun t => e ⊆ t)).card = 2) ∧
    (V.card : ℤ) - E.card + F.card = 2 ∧
    (∀ S : Finset (Fin 14), i ∉ S → j ∉ S →
      let chiS : ℤ := ((V ∩ S).card : ℤ) - ((E.filter (fun e => e ⊆ S)).card : ℤ) +
        ((F.filter (fun t => t ⊆ S)).card : ℤ)
      let hVal : Finset (Fin 14) → ℤ := fun A => if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1
      4 * (hVal S - hVal (insert i S) - hVal (insert j S) + hVal (insert i (insert j S))) = 8 - 8 * chiS ∧
      -1 ≤ chiS ∧ chiS ≤ 3) := by
  intro F Q E V
  have hdi0 : defectDeg f i = 0 := by
    unfold defectDeg; apply Finset.sum_eq_zero; intro k hk
    rw [hi0 k (Finset.ne_of_mem_erase hk)]; rfl
  have hdj0 : defectDeg f j = 0 := by
    unfold defectDeg; apply Finset.sum_eq_zero; intro k hk
    rw [hj0 k (Finset.ne_of_mem_erase hk)]; rfl
  have hps0 : pairSlack f i j = 0 := by
    unfold pairSlack; apply Finset.sum_eq_zero; intro T hT
    have hT5 : T ∈ subsetsLe5 := (Finset.mem_filter.mp hT).1
    have hTle : T.card ≤ 5 := (Finset.mem_filter.mp hT5).2
    have hiT : i ∈ T := (Finset.mem_filter.mp hT).2.1
    have hjT : j ∈ T := (Finset.mem_filter.mp hT).2.2
    have hge2 : 2 ≤ T.card := by
      have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; rw [Finset.card_pair hij] at this; exact this
    have hcases : T.card = 2 ∨ T.card = 3 ∨ T.card = 4 ∨ T.card = 5 := by omega
    rcases hcases with hc | hc | hc | hc
    · have hz0 := zCoeff_eq_zero_of_self_dual_even f hdeg hsd hTle ⟨1, by omega⟩
      unfold coeffSlack; simp [hc, hz0]
    · have h3 := hclean3 T hiT hjT hc
      rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5] at h3
      have hz : zCoeff f T = -1 ∨ zCoeff f T = 0 := by rcases h3 with h | h <;> [left; right] <;> omega
      unfold coeffSlack; rcases hz with h | h <;> simp [hc, h]
    · have hz0 := zCoeff_eq_zero_of_self_dual_even f hdeg hsd hTle ⟨2, by omega⟩
      unfold coeffSlack; simp [hc, hz0]
    · have h5 := hclean5 T hiT hjT hc
      rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5] at h5
      have hz : zCoeff f T = 0 ∨ zCoeff f T = 1 := by rcases h5 with h | h <;> [left; right] <;> omega
      unfold coeffSlack; rcases hz with h | h <;> simp [hc, h]
  have hFeq : F = cleanPairTris f i j := by
    ext t
    simp only [F, cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor <;> rintro ⟨ht3, hit, hjt, hw⟩
    · have hcard5 : (insert i (insert j t)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, ht3]
      have hT5 : insert i (insert j t) ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5] at hw
      exact ⟨ht3, hit, hjt, by omega⟩
    · have hcard5 : (insert i (insert j t)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, ht3]
      have hT5 : insert i (insert j t) ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]
      exact ⟨ht3, hit, hjt, by omega⟩
  have hQeq : Q = cleanPairQ f i j := by
    ext k
    simp only [Q, cleanPairQ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hki, hkj, hw⟩
    · have hcard3 : ({i, j, k} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]),
          Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
      have hT5 : ({i, j, k} : Finset (Fin 14)) ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5] at hw
      exact ⟨hki, hkj, by omega⟩
    · have hcard3 : ({i, j, k} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]),
          Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
      have hT5 : ({i, j, k} : Finset (Fin 14)) ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT5]
      exact ⟨hki, hkj, by omega⟩
  have hEeq : E = cleanPairEdges f i j := by unfold E cleanPairEdges; rw [hFeq]
  have hVeq : V = cleanPairVerts f i j := by unfold V cleanPairVerts; rw [hFeq]
  have hmain := clean_pair_euler_derivative_identity_proof f hdeg h0 h1 hsd hij hdi0 hdj0 hps0
  rw [hFeq, hQeq, hEeq, hVeq]
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, ?_⟩
  intro S hiS hjS
  have hS := hmain.2.2.2 S hiS hjS
  have hhval : ∀ A : Finset (Fin 14),
      (if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1) = hInt f (indVec14 A) := by
    intro A; unfold hInt boolToInt indVec14; cases f (fun m => decide (m ∈ A)) <;> rfl
  dsimp only
  simp_rw [hhval]
  exact hS

/-! ### Part 5: Tier-6 Local Parseval Energy Identity & Corrected Universal Weighted Euler Identity -/

/-- **Local Parseval Energy Identity (`E_i = 54 + 8 δ_i + 6 p_i + R_i` & `|supp(D_i f)| = 64 E_i`)**:
For every pointwise self-dual normalized `(14, 5)` Boolean function `f` and every coordinate `i : Fin 14`,
the local Fourier energy `E_i = ∑_{T ∋ i, |T| ≤ 5} z_T^2` satisfies the exact identity
  `E_i = 54 + 8 * δ_i + 6 * p_i + R_i`,
and counts the exact number of sensitive flips along coordinate `i`:
  `#{x : f x ≠ f (flip x i)} = 64 * E_i`. -/
theorem local_parseval_energy_identity_raw
    (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ k : Fin 14, f (fun m => decide (m = k)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    (i : Fin 14) :
    let rawZ : Finset (Fin 14) → ℤ := fun T =>
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
    let E_i : ℤ := ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T),
      (rawZ T) ^ 2
    let R_i : ℤ := ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T),
      if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
      else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
      else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
      else 0
    let δ_i : ℤ := ∑ k ∈ Finset.univ.erase i,
      if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0
    E_i = 54 + 8 * δ_i + 6 * rawZ {i} + R_i ∧
    ((Finset.univ.filter (fun x : Fin 14 → Bool =>
      f x ≠ f (fun m => if m = i then !x m else x m))).card : ℤ) = 64 * E_i := by
  intro rawZ E_i R_i δ_i
  have hrawZ : ∀ T ∈ subsetsLe5, rawZ T = zCoeff f T := by
    intro T hT
    dsimp only [rawZ]
    rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT]
    exact Int.mul_ediv_cancel_left (zCoeff f T) (by norm_num)
  have hfilt_eq : (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T) =
      subsetsLe5.filter (fun T => i ∈ T) := by
    ext T; simp [subsetsLe5]
  have hE_eq : E_i = ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), (zCoeff f T) ^ 2 := by
    dsimp only [E_i]; rw [hfilt_eq]
    exact Finset.sum_congr rfl (fun T hT => by rw [hrawZ T (Finset.mem_filter.mp hT).1])
  have hR_eq : R_i = ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), coeffSlack f T := by
    dsimp only [R_i]; rw [hfilt_eq]
    apply Finset.sum_congr rfl; intro T hT
    rw [hrawZ T (Finset.mem_filter.mp hT).1]; rfl
  have hp_eq : rawZ {i} = incidentLayerSum f 1 i := by
    have h1mem : ({i} : Finset (Fin 14)) ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    rw [hrawZ {i} h1mem]
    unfold incidentLayerSum
    have hsing : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T) = {{i}} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1c, hiT⟩
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1c
        simp at hiT; rw [hiT]
      · rintro rfl; simp
    rw [hsing, Finset.sum_singleton]
  have hδ_eq : δ_i = defectDeg f i := rfl
  -- Part 1: Algebraic identity `E_i = 54 + 8 * δ_i + 6 * p_i + R_i`
  have hE_id : E_i = 54 + 8 * δ_i + 6 * rawZ {i} + R_i := by
    obtain ⟨_, hVi, hUi⟩ := self_dual_vertex_incidence_deg5_dim14 f hdeg h0 h1 hsd i
    have hsplit : ∀ g : Finset (Fin 14) → ℤ,
        (∀ T ∈ subsetsLe5, Even T.card → g T = 0) →
        ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), g T =
          g {i} +
          (∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T), g T) +
          (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T), g T) := by
      intro g hge
      rw [Finset.sum_filter, sum_subsetsLe5_eq_layers, sum_range_six]
      have h0z : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), (if i ∈ T then g T else 0) = 0 := by
        apply Finset.sum_eq_zero; intro T hT
        have hc := (Finset.mem_powersetCard.mp hT).2
        rw [hge T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) ⟨0, by omega⟩]; simp
      have h2z : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), (if i ∈ T then g T else 0) = 0 := by
        apply Finset.sum_eq_zero; intro T hT
        have hc := (Finset.mem_powersetCard.mp hT).2
        rw [hge T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) ⟨1, by omega⟩]; simp
      have h4z : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), (if i ∈ T then g T else 0) = 0 := by
        apply Finset.sum_eq_zero; intro T hT
        have hc := (Finset.mem_powersetCard.mp hT).2
        rw [hge T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) ⟨2, by omega⟩]; simp
      have h1s : ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 14)), (if i ∈ T then g T else 0) = g {i} := by
        rw [← Finset.sum_filter]
        have hsing : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T) = {{i}} := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1c, hiT⟩; obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1c; simp at hiT; rw [hiT]
          · rintro rfl; simp
        rw [hsing, Finset.sum_singleton]
      rw [h0z, h1s, h2z, h4z]; simp only [Finset.sum_filter]; ring
    have hE_sp := hsplit (fun T => (zCoeff f T) ^ 2) (fun T hT hTe => by
      rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (Finset.mem_filter.mp hT).2 hTe]; norm_num)
    have hR_sp := hsplit (fun T => coeffSlack f T) (fun T hT hTe => by
      have hz0 := zCoeff_eq_zero_of_self_dual_even f hdeg hsd (Finset.mem_filter.mp hT).2 hTe
      have hle := (Finset.mem_filter.mp hT).2
      obtain ⟨k, hk⟩ := hTe
      have hc : T.card = 0 ∨ T.card = 2 ∨ T.card = 4 := by omega
      unfold coeffSlack; rcases hc with h | h | h <;> simp [h, hz0])
    have hdiff_sp : E_i - R_i =
        ((zCoeff f {i}) ^ 2 - coeffSlack f {i}) +
        (∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T),
          ((zCoeff f T) ^ 2 - coeffSlack f T)) +
        (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T),
          ((zCoeff f T) ^ 2 - coeffSlack f T)) := by
      rw [hE_eq, hR_eq, hE_sp, hR_sp, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    have h1t : (zCoeff f {i}) ^ 2 - coeffSlack f {i} = 3 * zCoeff f {i} - 2 := by
      unfold coeffSlack; simp; ring
    have h3t : ∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T),
        ((zCoeff f T) ^ 2 - coeffSlack f T) = - incidentLayerSum f 3 i := by
      unfold incidentLayerSum; rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro T hT
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      unfold coeffSlack; simp [hc]; ring
    have h5t : ∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T),
        ((zCoeff f T) ^ 2 - coeffSlack f T) = incidentLayerSum f 5 i := by
      unfold incidentLayerSum
      apply Finset.sum_congr rfl; intro T hT
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      unfold coeffSlack; simp [hc]; ring
    have hp1 : zCoeff f {i} = incidentLayerSum f 1 i := by
      rw [← hp_eq, hrawZ {i} (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)]
    rw [h1t, h3t, h5t, hp1] at hdiff_sp
    rw [hp_eq, hδ_eq]
    linarith
  -- Part 2: Influence / Parseval identity `#{x : f x ≠ f (flip x i)} = 64 * E_i`
  have hInfl : ((Finset.univ.filter (fun x : Fin 14 → Bool =>
      f x ≠ f (fun m => if m = i then !x m else x m))).card : ℤ) = 64 * E_i := by
    let flipI : (Fin 14 → Bool) → (Fin 14 → Bool) := fun x m => if m = i then !x m else x m
    have hpt_diff : ∀ x : Fin 14 → Bool,
        16 * (hInt f x - hInt f (flipI x)) =
          2 * ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), zCoeff f T * walshSign T x := by
      intro x
      have h1' := walsh_expansion_deg5_dim14 f hdeg x
      have h2' := walsh_expansion_deg5_dim14 f hdeg (flipI x)
      have hsub : 16 * (hInt f x - hInt f (flipI x)) =
          ∑ T ∈ subsetsLe5, zCoeff f T * (walshSign T x - walshSign T (flipI x)) := by
        have : 16 * (hInt f x - hInt f (flipI x)) = 16 * hInt f x - 16 * hInt f (flipI x) := by ring
        rw [this, h1', h2', ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro T _; ring
      rw [hsub, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro T _
      have hwf : walshSign T (flipI x) = (if i ∈ T then (-1 : ℤ) else 1) * walshSign T x := by
        unfold walshSign
        by_cases hiT : i ∈ T
        · rw [if_pos hiT, ← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase T _ hiT]
          have hrest : ∏ a ∈ T.erase i, (if flipI x a then (-1 : ℤ) else 1) =
              ∏ a ∈ T.erase i, (if x a then (-1 : ℤ) else 1) := by
            apply Finset.prod_congr rfl; intro a ha
            simp [flipI, (Finset.mem_erase.mp ha).1]
          rw [hrest]; simp only [flipI, ↓reduceIte]; cases x i <;> simp
        · rw [if_neg hiT, one_mul]
          apply Finset.prod_congr rfl; intro a ha
          have hne : a ≠ i := fun h => hiT (h ▸ ha)
          simp [flipI, hne]
      rw [hwf]; by_cases hiT : i ∈ T <;> simp [hiT] <;> ring
    have hsum_sq :
        ∑ x : Fin 14 → Bool, (16 * (hInt f x - hInt f (flipI x))) ^ 2 =
        1024 * ((Finset.univ.filter (fun x : Fin 14 → Bool => f x ≠ f (flipI x))).card : ℤ) := by
      have hterm : ∀ x : Fin 14 → Bool,
          (16 * (hInt f x - hInt f (flipI x))) ^ 2 = if f x ≠ f (flipI x) then (1024 : ℤ) else 0 := by
        intro x; unfold hInt boolToInt; cases f x <;> cases f (flipI x) <;> norm_num
      rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_walsh :
        ∑ x : Fin 14 → Bool, (16 * (hInt f x - hInt f (flipI x))) ^ 2 =
        65536 * E_i := by
      simp_rw [hpt_diff, mul_pow, ← Finset.mul_sum]
      rw [hE_eq]
      have hparsev :
          ∑ x : Fin 14 → Bool, (∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), zCoeff f T * walshSign T x) ^ 2 =
          16384 * ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), (zCoeff f T) ^ 2 := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 :
            ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), ∑ x : Fin 14 → Bool,
              ∑ T' ∈ subsetsLe5.filter (fun T => i ∈ T),
                zCoeff f T * walshSign T x * (zCoeff f T' * walshSign T' x) =
            ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T), ∑ T' ∈ subsetsLe5.filter (fun T => i ∈ T),
              zCoeff f T * zCoeff f T' * (∑ x : Fin 14 → Bool, walshSign T x * walshSign T' x) := by
          apply Finset.sum_congr rfl; intro T _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro T' _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        rw [h2]; simp_rw [sum_walshSign_mul]
        apply Finset.sum_congr rfl; intro T hT
        rw [Finset.sum_eq_single T]
        · norm_num; ring
        · intro T' _ hne; simp [hne.symm]
        · intro h; exact absurd hT h
      rw [hparsev]; ring
    linarith
  exact ⟨hE_id, hInfl⟩

/-- **Corrected Universal Weighted Euler Characteristic Derivative Identity** (with defect-edge
correction terms `ε_{ik} + ε_{jk}`):
For ANY pointwise self-dual normalized `(14, 5)` Boolean function `f` and ANY non-defect pair
`i ≠ j` (`f(e_i + e_j) = true` — NO clean-pair assumption `R_{ij} = 0` and NO isolation assumption
`δ_i = δ_j = 0`!), let `r_t = z_{i,j}∪t` on 3-subsets `t` disjoint from `{i, j}`,
`d_r(e) = ∑_{t ⊇ e} r_t` on 2-subsets `e`, and `ε_{u,k} = 1_{f(e_u + e_k) = false}`. Then:
1. Every edge degree `d_r(e)` is EVEN (`2 ∣ d_r(e)`), so the defect-corrected weighted Euler
   characteristic
     `χ_r(S) = ∑_{k ∈ S} (f(e_i+e_j+e_k) + ε_{ik} + ε_{jk}) - ∑_{e ⊆ S, |e|=2} (d_r(e)/2) + ∑_{t ⊆ S, |t|=3} r_t`
   is an exact integer for every `S` disjoint from `{i, j}`;
2. `4 * (h(1_S) - h(1_{S∪{i}}) - h(1_{S∪{j}}) + h(1_{S∪{i,j}})) = 8 - 8 * χ_r(S)`;
3. `-1 ≤ χ_r(S) ≤ 3`. -/
theorem universal_weighted_euler_derivative_identity_raw
    (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ k : Fin 14, f (fun m => decide (m = k)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    {i j : Fin 14} (hij : i ≠ j)
    (hnondef : f (fun m => decide (m = i ∨ m = j)) = true) :
    let rawZ : Finset (Fin 14) → ℤ := fun T =>
      (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
    let rW : Finset (Fin 14) → ℤ := fun t => rawZ (insert i (insert j t))
    let dEdge : Finset (Fin 14) → ℤ := fun e =>
      ∑ t ∈ ((Finset.univ : Finset (Fin 14)).powersetCard 3).filter (fun t => i ∉ t ∧ j ∉ t ∧ e ⊆ t), rW t
    (∀ e : Finset (Fin 14), e.card = 2 → i ∉ e → j ∉ e → (2 : ℤ) ∣ dEdge e) ∧
    (∀ S : Finset (Fin 14), i ∉ S → j ∉ S →
      let chiR : ℤ :=
        (∑ k ∈ S, ((if f (fun m => decide (m = i ∨ m = j ∨ m = k)) then (1 : ℤ) else 0) +
                   (if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) +
                   (if f (fun m => decide (m = j ∨ m = k)) = false then (1 : ℤ) else 0))) -
        (∑ e ∈ S.powersetCard 2, dEdge e / 2) +
        (∑ t ∈ S.powersetCard 3, rW t)
      let hVal : Finset (Fin 14) → ℤ := fun A => if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1
      4 * (hVal S - hVal (insert i S) - hVal (insert j S) + hVal (insert i (insert j S))) = 8 - 8 * chiR ∧
      -1 ≤ chiR ∧ chiR ≤ 3) := by
  intro rawZ rW dEdge
  have hrawZ : ∀ T ∈ subsetsLe5, rawZ T = zCoeff f T := by
    intro T hT; dsimp only [rawZ]
    rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hT]
    exact Int.mul_ediv_cancel_left (zCoeff f T) (by norm_num)
  let T3all : Finset (Finset (Fin 14)) :=
    ((Finset.univ : Finset (Fin 14)).powersetCard 3).filter (fun t => i ∉ t ∧ j ∉ t)
  let Vrem : Finset (Fin 14) := (Finset.univ.erase i).erase j
  -- Step 1: Decompose ANY pair sum `∑_{T ⊇ {i, j}} z_T * g (T \ {i, j})` into `q_k` + `r_t`!
  have hpair_decomp : ∀ g : Finset (Fin 14) → ℤ,
      ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T * g (T \ {i, j}) =
        (∑ k ∈ Vrem, zCoeff f {i, j, k} * g {k}) +
        (∑ t ∈ T3all, rW t * g t) := by
    intro g
    have hsub :
        ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T * g (T \ {i, j}) =
        (∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j})) +
        (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j})) := by
      rw [Finset.sum_filter, sum_subsetsLe5_eq_layers, sum_range_six]
      have hzero_layer : ∀ r : ℕ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4) →
          ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin 14)),
            (if i ∈ T ∧ j ∈ T then zCoeff f T * g (T \ {i, j}) else 0) = 0 := by
        intro r hr
        apply Finset.sum_eq_zero; intro T hT
        have hc := (Finset.mem_powersetCard.mp hT).2
        split_ifs with hijT
        · rcases hr with rfl | rfl | rfl | rfl
          · have : 2 ≤ T.card := by
              have hsub' : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
              have := Finset.card_le_card hsub'; rw [Finset.card_pair hij] at this; exact this
            omega
          · have : 2 ≤ T.card := by
              have hsub' : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
              have := Finset.card_le_card hsub'; rw [Finset.card_pair hij] at this; exact this
            omega
          · rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨1, by omega⟩, zero_mul]
          · rw [zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by omega) ⟨2, by omega⟩, zero_mul]
        · rfl
      rw [hzero_layer 0 (by simp), hzero_layer 1 (by simp), hzero_layer 2 (by simp), hzero_layer 4 (by simp)]
      simp only [Finset.sum_filter]; ring
    rw [hsub]
    congr 1
    · symm
      refine Finset.sum_bij (fun k _ => ({i, j, k} : Finset (Fin 14))) ?_ ?_ ?_ ?_
      · intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, by simp, by simp⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]),
          Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
      · intro k₁ hk₁ k₂ hk₂ hEq
        have h1j := (Finset.mem_erase.mp hk₁).1
        have h1i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1
        have : k₁ ∈ ({i, j, k₂} : Finset (Fin 14)) := hEq ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact absurd rfl h1i
        · exact absurd rfl h1j
        · rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hsub' : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
        have hc1 : (T \ {i, j}).card = 1 := by rw [Finset.card_sdiff_of_subset hsub', hT.1, Finset.card_pair hij]
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
        have hkT : k ∈ T \ {i, j} := hk ▸ Finset.mem_singleton_self k
        have hki : k ≠ i := fun h => by simp [h] at hkT
        have hkj : k ≠ j := fun h => by simp [h] at hkT
        refine ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, ?_⟩
        have hu := Finset.union_sdiff_of_subset hsub'; rw [hk] at hu
        rw [← hu]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
      · intro k hk
        have hkj := (Finset.mem_erase.mp hk).1
        have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hsdiff : ({i, j, k} : Finset (Fin 14)) \ {i, j} = {k} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simp [hki, hkj]⟩
        rw [hsdiff]
    · symm
      refine Finset.sum_bij (fun t _ => insert i (insert j t)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [T3all, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, by simp, by simp⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, ht.2.1]), Finset.card_insert_of_notMem ht.2.2, ht.1]
      · intro t₁ ht₁ t₂ ht₂ hEq
        have h1' := (Finset.mem_filter.mp ht₁).2
        have h2' := (Finset.mem_filter.mp ht₂).2
        have hs1 : insert i (insert j t₁) \ {i, j} = t₁ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact h1'.1 hx; exact h1'.2 hx⟩
        have hs2 : insert i (insert j t₂) \ {i, j} = t₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact h2'.1 hx; exact h2'.2 hx⟩
        rw [← hs1, ← hs2, hEq]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hsub' : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
        let t := T \ {i, j}
        have ht3 : t.card = 3 := by rw [Finset.card_sdiff_of_subset hsub', hT.1, Finset.card_pair hij]
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
          by simp [t], by simp [t]⟩, ?_⟩
        have hu := Finset.union_sdiff_of_subset hsub'; rw [← hu]; ext x; simp [t]; tauto
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        have ht3 := (Finset.mem_powersetCard.mp ht'.1).2
        have hcard5 : (insert i (insert j t)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, ht'.2.1]), Finset.card_insert_of_notMem ht'.2.2, ht3]
        have hT5 : insert i (insert j t) ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hsdiff : insert i (insert j t) \ {i, j} = t := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact ht'.2.1 hx; exact ht'.2.2 hx⟩
        dsimp only [rW]; rw [hrawZ _ hT5, hsdiff]
  -- Step 2: Total pair sum `∑ q_k + ∑ r_t = 8` from `self_dual_pair_incidence_deg5_dim14`!
  have htot8 : (∑ k ∈ Vrem, zCoeff f {i, j, k}) + (∑ t ∈ T3all, rW t) = 8 := by
    have hp := self_dual_pair_incidence_deg5_dim14 f hdeg h0 h1 hsd hij
    rw [hnondef] at hp
    simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero] at hp
    have hd := hpair_decomp (fun _ => (1 : ℤ))
    simp only [mul_one] at hd; linarith
  -- Step 3: Exact vertex incidence `q_k + d_r(k) = 4 * (f(e_i+e_j+e_k) + ε_{ik} + ε_{jk})`!
  have hqk_dr : ∀ k ∈ Vrem,
      zCoeff f {i, j, k} + (∑ t ∈ T3all.filter (fun t => k ∈ t), rW t) =
      4 * ((if f (fun m => decide (m = i ∨ m = j ∨ m = k)) then (1 : ℤ) else 0) +
           (if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) +
           (if f (fun m => decide (m = j ∨ m = k)) = false then (1 : ℤ) else 0)) := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk_eq := four_second_deriv_hInt_eq_walsh f hdeg hsd hij
      (by simp [hki.symm] : i ∉ ({k} : Finset (Fin 14)))
      (by simp [hkj.symm] : j ∉ ({k} : Finset (Fin 14)))
    rw [hpair_decomp (fun A => (-1 : ℤ) ^ (A ∩ {k}).card)] at hk_eq
    have hlhs :
        4 * (hInt f (indVec14 {k}) - hInt f (indVec14 (insert i {k})) -
             hInt f (indVec14 (insert j {k})) + hInt f (indVec14 (insert i (insert j {k})))) =
        8 - 8 * ((if f (fun m => decide (m = i ∨ m = j ∨ m = k)) then (1 : ℤ) else 0) +
                 (if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) +
                 (if f (fun m => decide (m = j ∨ m = k)) = false then (1 : ℤ) else 0)) := by
      have ha : indVec14 ({k} : Finset (Fin 14)) = fun m => decide (m = k) := by funext m; simp [indVec14]
      have hb : indVec14 (insert i ({k} : Finset (Fin 14))) = fun m => decide (m = i ∨ m = k) := by funext m; simp [indVec14]
      have hc : indVec14 (insert j ({k} : Finset (Fin 14))) = fun m => decide (m = j ∨ m = k) := by funext m; simp [indVec14]
      have hd : indVec14 (insert i (insert j ({k} : Finset (Fin 14)))) = fun m => decide (m = i ∨ m = j ∨ m = k) := by
        funext m; simp [indVec14, or_assoc]
      rw [ha, hb, hc, hd]
      unfold hInt boolToInt; rw [h1 k]
      cases f (fun m => decide (m = i ∨ m = k)) <;>
        cases f (fun m => decide (m = j ∨ m = k)) <;>
        cases f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;> norm_num
    have hq_s : ∑ m ∈ Vrem, zCoeff f {i, j, m} * (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card =
        (∑ m ∈ Vrem, zCoeff f {i, j, m}) - 2 * zCoeff f {i, j, k} := by
      have ht : ∀ m ∈ Vrem, zCoeff f {i, j, m} * (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card =
          zCoeff f {i, j, m} - 2 * (if m = k then zCoeff f {i, j, m} else 0) := by
        intro m _
        by_cases hmk : m = k
        · subst hmk; simp; ring
        · have : ({m} : Finset (Fin 14)) ∩ {k} = ∅ := by ext x; simp [hmk]
          rw [this, if_neg hmk]; simp
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Vrem k]
      simp [hk]
    have hr_s : ∑ t ∈ T3all, rW t * (-1 : ℤ) ^ (t ∩ {k}).card =
        (∑ t ∈ T3all, rW t) - 2 * ∑ t ∈ T3all.filter (fun t => k ∈ t), rW t := by
      have ht : ∀ t ∈ T3all, rW t * (-1 : ℤ) ^ (t ∩ {k}).card =
          rW t - 2 * (if k ∈ t then rW t else 0) := by
        intro t _
        by_cases hkt : k ∈ t
        · have : t ∩ {k} = {k} := by ext x; simp [hkt]
          rw [this, if_pos hkt]; simp; ring
        · have : t ∩ {k} = ∅ := by ext x; simp [hkt]
          rw [this, if_neg hkt]; simp
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    rw [hlhs, hq_s, hr_s] at hk_eq
    linarith
  -- Step 4: Universal `2 ∣ dEdge e` for EVERY 2-set `e` disjoint from `{i, j}` (via `self_dual_quintic_boundary_even`)!
  have hdEdge_even : ∀ e : Finset (Fin 14), e.card = 2 → i ∉ e → j ∉ e → (2 : ℤ) ∣ dEdge e := by
    intro e he2 hie hje
    let U := insert i (insert j e)
    have hU4 : U.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hie]), Finset.card_insert_of_notMem hje, he2]
    have hbd := self_dual_quintic_boundary_even f hdeg hsd hU4
    have hsum_eq :
        (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T), zCoeff f T) =
        dEdge e := by
      dsimp only [dEdge]
      symm
      refine Finset.sum_bij (fun t _ => insert i (insert j t)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht ⊢
        refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hij, ht.2.1]), Finset.card_insert_of_notMem ht.2.2.1, ht.1]
        · intro x hx; simp only [U, Finset.mem_insert] at hx ⊢
          rcases hx with rfl | rfl | hxe
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (ht.2.2.2 hxe))
      · intro t₁ ht₁ t₂ ht₂ hEq
        have h1' := (Finset.mem_filter.mp ht₁).2
        have h2' := (Finset.mem_filter.mp ht₂).2
        have hs1 : insert i (insert j t₁) \ {i, j} = t₁ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact h1'.1 hx; exact h1'.2.1 hx⟩
        have hs2 : insert i (insert j t₂) \ {i, j} = t₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact hx
          · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact h2'.1 hx; exact h2'.2.1 hx⟩
        rw [← hs1, ← hs2, hEq]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hiT : i ∈ T := hT.2 (by simp [U])
        have hjT : j ∈ T := hT.2 (by simp [U])
        have hsub' : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        let t := T \ {i, j}
        have ht3 : t.card = 3 := by rw [Finset.card_sdiff_of_subset hsub', hT.1, Finset.card_pair hij]
        have het : e ⊆ t := by
          intro x hxe
          refine Finset.mem_sdiff.mpr ⟨hT.2 (by simp [U, hxe]), ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl); exact hie hxe; exact hje hxe
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
          by simp [t], by simp [t], het⟩, ?_⟩
        have hu := Finset.union_sdiff_of_subset hsub'; rw [← hu]; ext x; simp [t]; tauto
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        have ht3 := (Finset.mem_powersetCard.mp ht'.1).2
        have hcard5 : (insert i (insert j t)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, ht'.2.1]), Finset.card_insert_of_notMem ht'.2.2.1, ht3]
        exact hrawZ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    rw [hsum_eq] at hbd
    exact even_iff_two_dvd.mp hbd
  -- Step 5: Main weighted Euler identity for ANY `S` disjoint from `{i, j}`!
  refine ⟨hdEdge_even, ?_⟩
  intro S hiS hjS
  have hS_sub : S ⊆ Vrem := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hk), Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hk), Finset.mem_univ k⟩⟩
  have hmain := four_second_deriv_hInt_eq_walsh f hdeg hsd hij hiS hjS
  rw [hpair_decomp (fun A => (-1 : ℤ) ^ (A ∩ S).card)] at hmain
  have htri_id : ∀ t : Finset (Fin 14), t.card = 3 →
      (-1 : ℤ) ^ (t ∩ S).card =
        1 - 2 * (((t ∩ S).card : ℤ) - 2 * (((t ∩ S).powersetCard 2).card : ℤ) +
                 4 * (((t ∩ S).powersetCard 3).card : ℤ)) := by
    intro t ht3
    have hle3 : (t ∩ S).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    have hcases : (t ∩ S).card = 0 ∨ (t ∩ S).card = 1 ∨ (t ∩ S).card = 2 ∨ (t ∩ S).card = 3 := by omega
    rcases hcases with hc | hc | hc | hc <;> rw [hc] <;> decide
  have hq_S : ∑ k ∈ Vrem, zCoeff f {i, j, k} * (-1 : ℤ) ^ (({k} : Finset (Fin 14)) ∩ S).card =
      (∑ k ∈ Vrem, zCoeff f {i, j, k}) - 2 * ∑ k ∈ S, zCoeff f {i, j, k} := by
    have ht : ∀ k ∈ Vrem, zCoeff f {i, j, k} * (-1 : ℤ) ^ (({k} : Finset (Fin 14)) ∩ S).card =
        zCoeff f {i, j, k} - 2 * (if k ∈ S then zCoeff f {i, j, k} else 0) := by
      intro k _
      by_cases hkS : k ∈ S
      · have : ({k} : Finset (Fin 14)) ∩ S = {k} := by ext m; simp [hkS]
        rw [this, if_pos hkS]; simp; ring
      · have : ({k} : Finset (Fin 14)) ∩ S = ∅ := by ext m; simp [hkS]
        rw [this, if_neg hkS]; simp
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : Vrem.filter (fun k => k ∈ S) = S := by
      ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
    rw [hfilt]
  have hr_S : ∑ t ∈ T3all, rW t * (-1 : ℤ) ^ (t ∩ S).card =
      (∑ t ∈ T3all, rW t) -
      2 * (∑ k ∈ S, ∑ t ∈ T3all.filter (fun t => k ∈ t), rW t) +
      4 * (∑ e ∈ S.powersetCard 2, dEdge e) -
      8 * (∑ t ∈ S.powersetCard 3, rW t) := by
    have hcongr :
        ∑ t ∈ T3all, rW t * (-1 : ℤ) ^ (t ∩ S).card =
        ∑ t ∈ T3all, (rW t - 2 * (rW t * ((t ∩ S).card : ℤ)) +
          4 * (rW t * (((t ∩ S).powersetCard 2).card : ℤ)) -
          8 * (rW t * (((t ∩ S).powersetCard 3).card : ℤ))) := by
      apply Finset.sum_congr rfl; intro t ht
      rw [htri_id t (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2]; ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have ht1 : ∑ t ∈ T3all, rW t * ((t ∩ S).card : ℤ) =
        ∑ k ∈ S, ∑ t ∈ T3all.filter (fun t => k ∈ t), rW t := by
      calc ∑ t ∈ T3all, rW t * ((t ∩ S).card : ℤ)
          = ∑ t ∈ T3all, ∑ k ∈ S, if k ∈ t then rW t else 0 := by
            apply Finset.sum_congr rfl; intro t _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have : S.filter (fun k => k ∈ t) = t ∩ S := by ext k; simp [and_comm]
            rw [this]; ring
        _ = ∑ k ∈ S, ∑ t ∈ T3all, if k ∈ t then rW t else 0 := Finset.sum_comm
        _ = _ := by apply Finset.sum_congr rfl; intro k _; rw [← Finset.sum_filter]
    have ht2 : ∑ t ∈ T3all, rW t * (((t ∩ S).powersetCard 2).card : ℤ) =
        ∑ e ∈ S.powersetCard 2, dEdge e := by
      calc ∑ t ∈ T3all, rW t * (((t ∩ S).powersetCard 2).card : ℤ)
          = ∑ t ∈ T3all, ∑ e ∈ S.powersetCard 2, if e ⊆ t then rW t else 0 := by
            apply Finset.sum_congr rfl; intro t _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have : (S.powersetCard 2).filter (fun e => e ⊆ t) = (t ∩ S).powersetCard 2 := by
              ext e; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto
            rw [this]; ring
        _ = ∑ e ∈ S.powersetCard 2, ∑ t ∈ T3all, if e ⊆ t then rW t else 0 := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro e _
            rw [← Finset.sum_filter]
            dsimp only [dEdge, T3all]; congr 1; ext t; simp [and_assoc]
    have ht3 : ∑ t ∈ T3all, rW t * (((t ∩ S).powersetCard 3).card : ℤ) =
        ∑ t ∈ S.powersetCard 3, rW t := by
      have hterm : ∀ t ∈ T3all, rW t * (((t ∩ S).powersetCard 3).card : ℤ) =
          if t ∈ S.powersetCard 3 then rW t else 0 := by
        intro t ht
        have ht3' : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
        rw [Finset.card_powersetCard]
        by_cases htS : t ⊆ S
        · have hmem : t ∈ S.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨htS, ht3'⟩
          rw [if_pos hmem, Finset.inter_eq_left.mpr htS, ht3']; norm_num
        · have hnmem : t ∉ S.powersetCard 3 := fun h => htS (Finset.mem_powersetCard.mp h).1
          rw [if_neg hnmem]
          have hlt : (t ∩ S).card < 3 := by
            by_contra hge
            have heq : t ∩ S = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            exact htS (heq ▸ Finset.inter_subset_right)
          rw [Nat.choose_eq_zero_of_lt hlt]; norm_num
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : T3all.filter (fun t => t ∈ S.powersetCard 3) = S.powersetCard 3 := by
        ext t; simp only [Finset.mem_filter, T3all, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · exact fun h => h.2
        · rintro ⟨htS, ht3⟩
          exact ⟨⟨ht3, fun hi => hiS (htS hi), fun hj => hjS (htS hj)⟩, htS, ht3⟩
      rw [hfilt]
    rw [ht1, ht2, ht3]
  have hsum_v :
      (∑ k ∈ S, zCoeff f {i, j, k}) + (∑ k ∈ S, ∑ t ∈ T3all.filter (fun t => k ∈ t), rW t) =
      4 * ∑ k ∈ S, ((if f (fun m => decide (m = i ∨ m = j ∨ m = k)) then (1 : ℤ) else 0) +
                    (if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) +
                    (if f (fun m => decide (m = j ∨ m = k)) = false then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => hqk_dr k (hS_sub hk))
  have hdiv2 : ∑ e ∈ S.powersetCard 2, dEdge e = 2 * ∑ e ∈ S.powersetCard 2, (dEdge e / 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e he
    have heS := (Finset.mem_powersetCard.mp he).1
    have he2 := (Finset.mem_powersetCard.mp he).2
    have h2d := hdEdge_even e he2 (fun hi => hiS (heS hi)) (fun hj => hjS (heS hj))
    exact (Int.mul_ediv_cancel' h2d).symm
  rw [hq_S, hr_S] at hmain
  have heq_chi :
      4 * (hInt f (indVec14 S) - hInt f (indVec14 (insert i S)) -
           hInt f (indVec14 (insert j S)) + hInt f (indVec14 (insert i (insert j S)))) =
      8 - 8 * ((∑ k ∈ S, ((if f (fun m => decide (m = i ∨ m = j ∨ m = k)) then (1 : ℤ) else 0) +
                          (if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) +
                          (if f (fun m => decide (m = j ∨ m = k)) = false then (1 : ℤ) else 0))) -
               (∑ e ∈ S.powersetCard 2, dEdge e / 2) +
               (∑ t ∈ S.powersetCard 3, rW t)) := by
    linarith
  have hhval : ∀ A : Finset (Fin 14),
      (if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1) = hInt f (indVec14 A) := by
    intro A; unfold hInt boolToInt indVec14; cases f (fun m => decide (m ∈ A)) <;> rfl
  have hbd_h : ∀ x : Fin 14 → Bool, -1 ≤ hInt f x ∧ hInt f x ≤ 1 := by
    intro x; unfold hInt boolToInt; cases f x <;> omega
  have h1' := hbd_h (indVec14 S)
  have h2' := hbd_h (indVec14 (insert i S))
  have h3' := hbd_h (indVec14 (insert j S))
  have h4' := hbd_h (indVec14 (insert i (insert j S)))
  dsimp only
  simp_rw [hhval]
  exact ⟨heq_chi, by linarith, by linarith⟩

end DegreeSensitivity

