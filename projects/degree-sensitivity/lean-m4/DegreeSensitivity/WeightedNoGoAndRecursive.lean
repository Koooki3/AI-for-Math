module

public import DegreeSensitivity.AntipodalSpectralRigidity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Weighted Composition No-Go (`D = 8, w = (2^9, 1^k)`) and Recursive Breakthrough Certificates

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of the Tier-5 Track B results:

1. **Exact Rational Certificate for `ρ^3 - 9ρ - 2 = 0`** (`recursive_d8_rational_exponent_cert`,
   `heterogeneous_recurrence_growth`):
   Verifies `6^41 < 3^67`, `2^67 * 200^41 < 621^41`, `(621/200 : ℚ)^3 - 9*(621/200) - 2 < 0`,
   and the inductive recurrence lower bound `s_k ≥ c * (621/200)^k` from `s_{k+3} ≥ 9 s_{k+1} + 2 s_k`.

2. **Unconditional No-Go for `D = 8, w = (2^9, 1^k)` and `D = 12, w = (3^9, 1^k)`**
   (`weighted_d8_no_2_9_1_proof`):
   No normalized degree-`≤ 4` Boolean function `A : BooleanFun 9` (`A 0 = false`, `A (e_i) = true`)
   admits a second Boolean function `A' : BooleanFun 9` with `A' 0 = true` and `deg(A' - A) ≤ 3`.
   The proof combines a single 9-term positive integer identity in the Hamming layer counts `(S_k, T_k)`
   (uniquely locking `S = (0, 9, 36, 49, 21, 0, 14, 21, 9, 1)`) with integer Walsh-Fourier Parseval
   (`∑_{|T| ≤ 4} z_T^2 = 64` vs. `A_0^2 - A_1 - A_2 + A_3 + A_4 = 9 + 6 + 24 + 14 + 21 = 74`).
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: Exact Rational Certificate and Recurrence Growth for `ρ^3 - 9ρ - 2 = 0` -/

/-- Exact integer/rational certificate establishing `log_3 6 < 67/41 < log_2 (621/200) < log_2 ρ`
where `ρ` is the unique positive real root of `ρ^3 - 9ρ - 2 = 0`. -/
theorem recursive_d8_rational_exponent_cert_proof :
    (6 : ℕ) ^ 41 < 3 ^ 67 ∧
    (2 : ℕ) ^ 67 * 200 ^ 41 < 621 ^ 41 ∧
    ((621 : ℚ) / 200) ^ 3 - 9 * ((621 : ℚ) / 200) - 2 < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Inductive lower bound for any heterogeneous recursive sequence satisfying
`9 * s (k + 1) + 2 * s k ≤ s (k + 3)` with positive base values: `c * (621/200)^k ≤ s k`. -/
theorem heterogeneous_recurrence_growth_proof (s : ℕ → ℚ) (c : ℚ) (hc : 0 ≤ c)
    (h0 : c ≤ s 0)
    (h1 : c * (621 / 200) ≤ s 1)
    (h2 : c * (621 / 200) ^ 2 ≤ s 2)
    (hrec : ∀ k, 9 * s (k + 1) + 2 * s k ≤ s (k + 3)) :
    ∀ k, c * (621 / 200) ^ k ≤ s k := by
  have hpoly : ((621 : ℚ) / 200) ^ 3 ≤ 9 * (621 / 200) + 2 := by norm_num
  have hstrong : ∀ n,
      c * (621 / 200) ^ n ≤ s n ∧
      c * (621 / 200) ^ (n + 1) ≤ s (n + 1) ∧
      c * (621 / 200) ^ (n + 2) ≤ s (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
    | succ k ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      refine ⟨ih1, ih2, ?_⟩
      have hpow_nonneg : (0 : ℚ) ≤ c * (621 / 200) ^ k :=
        mul_nonneg hc (pow_nonneg (by norm_num) k)
      have h1' : c * (621 / 200) ^ k * ((621 / 200) ^ 3) ≤
          c * (621 / 200) ^ k * (9 * (621 / 200) + 2) :=
        mul_le_mul_of_nonneg_left hpoly hpow_nonneg
      linarith [hrec k,
        show c * (621 / 200) ^ (k + 3) = c * (621 / 200) ^ k * ((621 / 200) ^ 3) by ring,
        show 9 * (c * (621 / 200) ^ (k + 1)) + 2 * (c * (621 / 200) ^ k) =
          c * (621 / 200) ^ k * (9 * (621 / 200) + 2) by ring]
  intro k
  exact (hstrong k).1

/-- **General Arbitrary-Ratio Budget-Tree Recursive Separation Theorem**:
For any finite family of positive ratios `r : Fin m → ℝ` with `0 < r i < 1`, any exponent `α > 0`
satisfying `∑ i, (r i) ^ α = 1`, any threshold `C > 0` with `1 ≤ r i * C` for all `i`, and any
sensitivity function `S : ℝ → ℝ` obeying `1 ≤ S B` on `[1, C)` and `∑ i, S (r i * B) ≤ S B` on
`[C, ∞)`, we have **`(B / C) ^ α ≤ S B` for every `B ≥ 1`**. -/
theorem general_heterogeneous_recursive_separation_proof
    {m : ℕ} (r : Fin m → ℝ) (α C : ℝ) (S : ℝ → ℝ)
    (hr_pos : ∀ i : Fin m, 0 < r i)
    (hr_lt1 : ∀ i : Fin m, r i < 1)
    (hα_pos : 0 < α)
    (hsum_eq : ∑ i : Fin m, (r i) ^ α = 1)
    (hC_pos : 0 < C)
    (hC_ge : ∀ i : Fin m, 1 ≤ r i * C)
    (hbase : ∀ B : ℝ, 1 ≤ B → B < C → 1 ≤ S B)
    (hstep : ∀ B : ℝ, C ≤ B → ∑ i : Fin m, S (r i * B) ≤ S B) :
    ∀ B : ℝ, 1 ≤ B → (B / C) ^ α ≤ S B := by
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_eq
    norm_num at hsum_eq
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) r hm_ne
  set rmax := r imax
  have hrmax_pos : 0 < rmax := hr_pos imax
  have hrmax_lt1 : rmax < 1 := hr_lt1 imax
  set q := (1 : ℝ) / rmax
  have hq_gt1 : 1 < q := by
    rw [one_lt_div hrmax_pos]; exact hrmax_lt1
  have hind : ∀ n : ℕ, ∀ B : ℝ, 1 ≤ B → B < C * q ^ n → (B / C) ^ α ≤ S B := by
    intro n
    induction n with
    | zero =>
      intro B hB1 hBlt
      simp only [pow_zero, mul_one] at hBlt
      have hBC_nn : 0 ≤ B / C := div_nonneg (by linarith) (le_of_lt hC_pos)
      have hBC_le1 : B / C ≤ 1 := (div_le_one hC_pos).mpr (le_of_lt hBlt)
      calc (B / C) ^ α ≤ 1 := Real.rpow_le_one hBC_nn hBC_le1 (le_of_lt hα_pos)
        _ ≤ S B := hbase B hB1 hBlt
    | succ k ih =>
      intro B hB1 hBlt
      by_cases hBC : B < C
      · have hBC_nn : 0 ≤ B / C := div_nonneg (by linarith) (le_of_lt hC_pos)
        have hBC_le1 : B / C ≤ 1 := (div_le_one hC_pos).mpr (le_of_lt hBC)
        calc (B / C) ^ α ≤ 1 := Real.rpow_le_one hBC_nn hBC_le1 (le_of_lt hα_pos)
          _ ≤ S B := hbase B hB1 hBC
      · push_neg at hBC
        have hchild : ∀ i : Fin m, (r i) ^ α * (B / C) ^ α ≤ S (r i * B) := by
          intro i
          have hri_pos : 0 < r i := hr_pos i
          have hriB_ge1 : 1 ≤ r i * B := by
            calc (1 : ℝ) ≤ r i * C := hC_ge i
              _ ≤ r i * B := mul_le_mul_of_nonneg_left hBC (le_of_lt hri_pos)
          have hriB_lt : r i * B < C * q ^ k := by
            have hle_rmax : r i * B ≤ rmax * B :=
              mul_le_mul_of_nonneg_right (himax i (Finset.mem_univ i)) (by linarith)
            have hlt_rmax : rmax * B < rmax * (C * q ^ (k + 1)) :=
              mul_lt_mul_of_pos_left hBlt hrmax_pos
            have hcancel : rmax * (C * q ^ (k + 1)) = C * q ^ k := by
              rw [pow_succ]
              have hne : rmax ≠ 0 := ne_of_gt hrmax_pos
              dsimp only [q]
              field_simp [hne]
            linarith
          have hih := ih (r i * B) hriB_ge1 hriB_lt
          have hmul_eq : (r i * B / C) ^ α = (r i) ^ α * (B / C) ^ α := by
            rw [mul_div_assoc, Real.mul_rpow (le_of_lt hri_pos) (div_nonneg (by linarith) (le_of_lt hC_pos))]
          rwa [hmul_eq] at hih
        calc (B / C) ^ α = 1 * (B / C) ^ α := (one_mul _).symm
          _ = (∑ i : Fin m, (r i) ^ α) * (B / C) ^ α := by rw [hsum_eq]
          _ = ∑ i : Fin m, (r i) ^ α * (B / C) ^ α := Finset.sum_mul ..
          _ ≤ ∑ i : Fin m, S (r i * B) := Finset.sum_le_sum (fun i _ => hchild i)
          _ ≤ S B := hstep B hBC
  intro B hB1
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      have hq_nn : 0 ≤ q - 1 := by linarith
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hsq : 0 ≤ (k : ℝ) * (q - 1) ^ 2 := mul_nonneg hk_nn (sq_nonneg (q - 1))
      calc 1 + ((k + 1 : ℕ) : ℝ) * (q - 1)
          = (1 + (k : ℝ) * (q - 1)) + (q - 1) := by push_cast; ring
        _ ≤ (1 + (k : ℝ) * (q - 1)) * q := by nlinarith [hsq]
        _ ≤ q ^ k * q := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = q ^ (k + 1) := by rw [pow_succ]
  obtain ⟨n, hn_nat⟩ := exists_nat_gt ((B / C) / (q - 1))
  have hq1_pos : 0 < q - 1 := by linarith
  have hn : B / C < q ^ n := by
    have h1 : B / C < (n : ℝ) * (q - 1) := (div_lt_iff₀ hq1_pos).mp hn_nat
    linarith [hbern n]
  have hBlt : B < C * q ^ n := by
    have := mul_lt_mul_of_pos_left hn hC_pos
    rwa [mul_div_cancel₀ B (ne_of_gt hC_pos)] at this
  exact hind n B hB1 hBlt

/-! ### Part 2: Unconditional No-Go for `(9, 4)` + Cubic Extension (`D = 8, w = (2^9, 1^k)`) -/

private def subsetsLe4_9 : Finset (Finset (Fin 9)) :=
  (Finset.univ : Finset (Finset (Fin 9))).filter (fun T => T.card ≤ 4)

private def zCoeff9 (f : BooleanFun 9) (T : Finset (Fin 9)) : ℤ :=
  (if T = ∅ then (8 : ℤ) else 0) -
    (-1 : ℤ) ^ T.card *
      ∑ U ∈ subsetsLe4_9.filter (fun U => T ⊆ U),
        (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U

private def layerMobSum9 (f : BooleanFun 9) (j : ℕ) : ℤ :=
  ∑ U ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 9)), mobiusCoeff f U

private def layerA9 (f : BooleanFun 9) (j : ℕ) : ℤ :=
  ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 9)), zCoeff9 f T

private def layerCard9 (f : BooleanFun 9) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k ∧ f x = true)).card

private lemma neg_le_sq_int (z : ℤ) : -z ≤ z ^ 2 := by
  nlinarith [sq_nonneg (z + 1), sq_nonneg z]

private lemma id_le_sq_int (z : ℤ) : z ≤ z ^ 2 := by
  nlinarith [sq_nonneg (z - 1), sq_nonneg z]

private lemma sum_mobiusCoeff_int9 (f : BooleanFun 9) (hdeg : polyDegree f ≤ 4) (x : Fin 9 → Bool) :
    ∑ U ∈ subsetsLe4_9, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U =
      boolToInt (f x) := by
  have hrep := representsPoly_mobius f x
  change MvPolynomial.eval (fun i => boolToReal (x i))
    (multilinearPoly (fun S => (mobiusCoeff f S : ℝ))) = boolToReal (f x) at hrep
  rw [eval_multilinearPoly, boolToReal_eq_cast] at hrep
  have hR : ((∑ U ∈ subsetsLe4_9, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U : ℤ) : ℝ) =
      (boolToInt (f x) : ℝ) := by
    rw [← hrep]
    push_cast
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter (s := subsetsLe4_9) (p := fun U => U ⊆ supportOf x)]
    have hsplit :
        ∑ U ∈ (supportOf x).powerset, (mobiusCoeff f U : ℝ) =
          ∑ U ∈ (supportOf x).powerset.filter (fun U => U.card ≤ 4), (mobiusCoeff f U : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro U hU hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      have hgt : polyDegree f < U.card := lt_of_le_of_lt hdeg (hnot hU)
      simp [mobiusCoeff_eq_zero_of_polyDegree_lt hgt]
    rw [hsplit]
    apply Finset.sum_congr _ (fun U _ => by simp)
    ext U
    simp [subsetsLe4_9, Finset.mem_powerset, and_comm]
  exact Int.cast_injective hR

private lemma walsh_expansion_deg4_dim9 (f : BooleanFun 9) (hdeg : polyDegree f ≤ 4)
    (x : Fin 9 → Bool) :
    8 * hInt f x = ∑ T ∈ subsetsLe4_9, zCoeff9 f T * walshSign T x := by
  have h1 : 8 * hInt f x = 8 - 16 * boolToInt (f x) := by unfold hInt; ring
  rw [h1, ← sum_mobiusCoeff_int9 f hdeg x, Finset.mul_sum]
  have h16 :
      ∑ U ∈ subsetsLe4_9, 16 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U) =
      ∑ U ∈ subsetsLe4_9,
        (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U *
          (∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * walshSign T x) := by
    apply Finset.sum_congr rfl; intro U hU
    have hle : U.card ≤ 4 := (Finset.mem_filter.mp hU).2
    rw [← prod_one_sub_walsh_eq_sum, prod_one_sub_walsh_eq_indicator]
    have hp : (2 : ℤ) ^ (4 - U.card) * (2 : ℤ) ^ U.card = 16 := by
      rw [← pow_add, Nat.sub_add_cancel hle]; norm_num
    calc 16 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U)
        = ((2 : ℤ) ^ (4 - U.card) * (2 : ℤ) ^ U.card) *
          ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U) := by rw [hp]
      _ = (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U *
          ((2 : ℤ) ^ U.card * if U ⊆ supportOf x then (1 : ℤ) else 0) := by ring
  rw [h16]
  have hswap :
      ∑ U ∈ subsetsLe4_9,
        (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U *
          (∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * walshSign T x) =
      ∑ T ∈ subsetsLe4_9,
        ((-1 : ℤ) ^ T.card *
          ∑ U ∈ subsetsLe4_9.filter (fun U => T ⊆ U),
            (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U) * walshSign T x := by
    calc
      _ = ∑ U ∈ subsetsLe4_9, ∑ T ∈ subsetsLe4_9,
            if T ⊆ U then
              ((2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U) * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := by
        apply Finset.sum_congr rfl; intro U hU
        have hUle : U.card ≤ 4 := (Finset.mem_filter.mp hU).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext T; simp only [Finset.mem_powerset, Finset.mem_filter, subsetsLe4_9, Finset.mem_univ, true_and]
        exact ⟨fun hTU => ⟨le_trans (Finset.card_le_card hTU) hUle, hTU⟩, fun h => h.2⟩
      _ = ∑ T ∈ subsetsLe4_9, ∑ U ∈ subsetsLe4_9,
            if T ⊆ U then
              ((2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U) * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro T _
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro U _; ring
  rw [hswap]
  have hconst : (8 : ℤ) = ∑ T ∈ subsetsLe4_9, (if T = ∅ then (8 : ℤ) else 0) * walshSign T x := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin 9))]
    · simp [walshSign_empty]
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) h
  rw [hconst, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro T _; unfold zCoeff9; ring

private lemma parseval_deg4_dim9 (f : BooleanFun 9) (hdeg : polyDegree f ≤ 4) :
    ∑ T ∈ subsetsLe4_9, (zCoeff9 f T) ^ 2 = 64 := by
  have hsum : ∑ x : Fin 9 → Bool, (8 * hInt f x) ^ 2 = 512 * 64 := by
    have hpt : ∀ x : Fin 9 → Bool, (8 * hInt f x) ^ 2 = 64 := by
      intro x; rw [mul_pow, hInt_sq]; norm_num
    simp [hpt]
  have hexp : ∑ x : Fin 9 → Bool, (8 * hInt f x) ^ 2 =
      512 * ∑ T ∈ subsetsLe4_9, (zCoeff9 f T) ^ 2 := by
    simp_rw [walsh_expansion_deg4_dim9 f hdeg, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 :
        ∑ T ∈ subsetsLe4_9, ∑ x : Fin 9 → Bool, ∑ T' ∈ subsetsLe4_9,
          zCoeff9 f T * walshSign T x * (zCoeff9 f T' * walshSign T' x) =
        ∑ T ∈ subsetsLe4_9, ∑ T' ∈ subsetsLe4_9,
          zCoeff9 f T * zCoeff9 f T' * (∑ x : Fin 9 → Bool, walshSign T x * walshSign T' x) := by
      apply Finset.sum_congr rfl; intro T _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [h2]
    simp_rw [sum_walshSign_mul]
    apply Finset.sum_congr rfl; intro T hT
    rw [Finset.sum_eq_single T]
    · simp [sq]; ring
    · intro T' _ hne; simp [hne.symm]
    · intro h; exact absurd hT h
  linarith

private lemma sum_subsetsLe4_9_eq_layers (g : Finset (Fin 9) → ℤ) :
    ∑ T ∈ subsetsLe4_9, g T =
      ∑ j ∈ Finset.range 5, ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 9)), g T := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T; simp only [subsetsLe4_9, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨T.card, by omega, rfl⟩, fun ⟨j, hj, heq⟩ => by omega⟩
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private lemma layerTrueCard9_eq_mobius (f : BooleanFun 9) (hdeg : polyDegree f ≤ 4) (k : ℕ) :
    (layerCard9 f k : ℤ) =
      ∑ j ∈ Finset.range 5,
        (if j ≤ k then (Nat.choose (9 - j) (k - j) : ℤ) else 0) * layerMobSum9 f j := by
  have hlhs : (layerCard9 f k : ℤ) =
      ∑ x : Fin 9 → Bool, if (supportOf x).card = k then boolToInt (f x) else 0 := by
    unfold layerCard9
    rw [← Finset.sum_filter]
    have hsum_bool :
        ∑ x ∈ Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k), boolToInt (f x) =
        ((Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k ∧ f x = true)).card : ℤ) := by
      have h2 : Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k ∧ f x = true) =
          (Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k)).filter (fun x => f x = true) := by
        ext x; simp
      rw [h2, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro x _
      cases f x <;> simp [boolToInt]
    exact hsum_bool.symm
  rw [hlhs]
  have h1 :
      ∑ x : Fin 9 → Bool, (if (supportOf x).card = k then boolToInt (f x) else 0) =
      ∑ U ∈ subsetsLe4_9, mobiusCoeff f U *
        (∑ x : Fin 9 → Bool, if (supportOf x).card = k ∧ U ⊆ supportOf x then (1 : ℤ) else 0) := by
    calc
      _ = ∑ x : Fin 9 → Bool, ∑ U ∈ subsetsLe4_9,
            if (supportOf x).card = k then
              (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U else 0 := by
        apply Finset.sum_congr rfl; intro x _
        split_ifs
        · exact (sum_mobiusCoeff_int9 f hdeg x).symm
        · simp
      _ = ∑ U ∈ subsetsLe4_9, ∑ x : Fin 9 → Bool,
            if (supportOf x).card = k then
              (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff f U else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro U _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        by_cases h1' : (supportOf x).card = k <;> by_cases h2' : U ⊆ supportOf x <;> simp [h1', h2']
  rw [h1]
  have hcnt : ∀ U : Finset (Fin 9),
      (∑ x : Fin 9 → Bool, if (supportOf x).card = k ∧ U ⊆ supportOf x then (1 : ℤ) else 0) =
      if U.card ≤ k then (Nat.choose (9 - U.card) (k - U.card) : ℤ) else 0 := by
    intro U
    have hbij :
        (∑ x : Fin 9 → Bool, if (supportOf x).card = k ∧ U ⊆ supportOf x then (1 : ℤ) else 0) =
        ∑ S : Finset (Fin 9), if S.card = k ∧ U ⊆ S then (1 : ℤ) else 0 := by
      refine Finset.sum_bij (fun x _ => supportOf x) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq
        funext i
        have := Finset.ext_iff.mp hEq i
        simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1' : x₁ i <;> cases h2' : x₂ i <;> simp_all
      · intro S _
        refine ⟨fun i => decide (i ∈ S), Finset.mem_univ _, ?_⟩
        ext i; simp [supportOf]
      · intro _ _; rfl
    rw [hbij]
    by_cases hUk : U.card ≤ k
    · rw [if_pos hUk]
      have hcard_eq :
          (Finset.univ.filter (fun S : Finset (Fin 9) => S.card = k ∧ U ⊆ S)).card =
          ((Finset.univ \ U).powersetCard (k - U.card)).card := by
        refine Finset.card_bij (fun S _ => S \ U) ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl,
                 by rw [Finset.card_sdiff_of_subset hS.2, hS.1]⟩
        · intro S₁ hS₁ S₂ hS₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
          rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, hEq]
        · intro B hB
          rw [Finset.mem_powersetCard] at hB
          have hdisj : Disjoint U B :=
            Finset.disjoint_of_subset_right hB.1 Finset.disjoint_sdiff
          refine ⟨U ∪ B, ?_, Finset.union_sdiff_cancel_left hdisj⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega,
                 Finset.subset_union_left⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_eq,
        Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hUk]
      apply Finset.sum_eq_zero; intro S _
      split_ifs with h
      · exact absurd (h.1 ▸ Finset.card_le_card h.2) hUk
      · rfl
  simp_rw [hcnt]
  rw [sum_subsetsLe4_9_eq_layers]
  apply Finset.sum_congr rfl; intro j _
  unfold layerMobSum9
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro U hU
  have hUj : U.card = j := (Finset.mem_powersetCard.mp hU).2
  rw [hUj]; ring

private lemma layerTrueCard9_le (f : BooleanFun 9) (k : ℕ) :
    (layerCard9 f k : ℤ) ≤ (Nat.choose 9 k : ℤ) := by
  unfold layerCard9
  have hsub : Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k ∧ f x = true) ⊆
      Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1
  have hcard : (Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k)).card = Nat.choose 9 k := by
    have hbij : (Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = k)).card =
        ((Finset.univ : Finset (Fin 9)).powersetCard k).card := by
      refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ hEq
        funext i
        have := Finset.ext_iff.mp hEq i
        simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1' : x₁ i <;> cases h2' : x₂ i <;> simp_all
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hsupp : supportOf (fun i : Fin 9 => decide (i ∈ S)) = S := by ext i; simp [supportOf]
        refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsupp, hS.2]⟩, hsupp⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

private lemma layerTrueCard9_zero (f : BooleanFun 9) :
    (layerCard9 f 0 : ℤ) = if f (fun _ => false) then 1 else 0 := by
  unfold layerCard9
  by_cases h0 : f (fun _ => false) = true
  · rw [if_pos h0]
    have hsing : Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = 0 ∧ f x = true) =
        {fun _ => false} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, _⟩
        funext i
        by_contra hne
        have htrue : x i = true := by cases hx : x i <;> simp_all
        have hpos : 0 < (supportOf x).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htrue⟩⟩
        omega
      · rintro rfl; exact ⟨by simp [supportOf], h0⟩
    rw [hsing, Finset.card_singleton]; rfl
  · rw [if_neg h0]
    have hemp : Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = 0 ∧ f x = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hw, hfx⟩
      have hx0 : x = fun _ => false := by
        funext i; by_contra hne
        have htrue : x i = true := by cases hx : x i <;> simp_all
        have hpos : 0 < (supportOf x).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htrue⟩⟩
        omega
      exact h0 (hx0 ▸ hfx)
    rw [hemp, Finset.card_empty]; rfl

private lemma layerTrueCard9_one (f : BooleanFun 9)
    (h1 : ∀ i : Fin 9, f (fun j => decide (j = i)) = true) :
    (layerCard9 f 1 : ℤ) = 9 := by
  unfold layerCard9
  have hbij : (Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = 1 ∧ f x = true)).card = 9 := by
    have : (Finset.univ.filter (fun x : Fin 9 → Bool => (supportOf x).card = 1 ∧ f x = true)).card =
        (Finset.univ : Finset (Fin 9)).card := by
      symm
      refine Finset.card_bij (fun i _ => fun j : Fin 9 => decide (j = i)) ?_ ?_ ?_
      · intro i _
        have hsupp : supportOf (fun j : Fin 9 => decide (j = i)) = {i} := by ext j; simp [supportOf]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsupp, Finset.card_singleton], h1 i⟩
      · intro i₁ _ i₂ _ hEq
        have := congr_fun hEq i₁; simp at this; exact this
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx.1
        refine ⟨i, Finset.mem_univ i, ?_⟩
        funext j
        have : j ∈ supportOf x ↔ j = i := by rw [hi]; simp
        simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases hxj : x j <;> simp_all
    rw [this, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hbij

private lemma layerA9_eq_mobius (f : BooleanFun 9) (j : ℕ) (hj : j ≤ 4) :
    layerA9 f j =
      (if j = 0 then (8 : ℤ) else 0) -
      (-1 : ℤ) ^ j *
        ∑ u ∈ Finset.range 5,
          (if j ≤ u then (2 : ℤ) ^ (4 - u) * (Nat.choose u j : ℤ) else 0) * layerMobSum9 f u := by
  unfold layerA9 zCoeff9
  rw [Finset.sum_sub_distrib]
  have h1 :
      (∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 9)),
        if T = ∅ then (8 : ℤ) else 0) = if j = 0 then 8 else 0 := by
    by_cases h0 : j = 0
    · subst h0
      rw [if_pos rfl, Finset.powersetCard_zero, Finset.sum_singleton]; simp
    · rw [if_neg h0]
      apply Finset.sum_eq_zero; intro T hT
      have hc := (Finset.mem_powersetCard.mp hT).2
      have hne : T ≠ ∅ := by intro h; subst h; exact h0 hc.symm
      simp [hne]
  rw [h1]
  congr 1
  have h2 :
      ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 9)),
        (-1 : ℤ) ^ T.card *
          ∑ U ∈ subsetsLe4_9.filter (fun U => T ⊆ U),
            (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U =
      (-1 : ℤ) ^ j *
        ∑ U ∈ subsetsLe4_9,
          (2 : ℤ) ^ (4 - U.card) * (Nat.choose U.card j : ℤ) * mobiusCoeff f U := by
    calc
      _ = (-1 : ℤ) ^ j *
            ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 9)),
              ∑ U ∈ subsetsLe4_9,
                if T ⊆ U then (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro T hT
        rw [(Finset.mem_powersetCard.mp hT).2, Finset.sum_filter]
      _ = (-1 : ℤ) ^ j *
            ∑ U ∈ subsetsLe4_9,
              ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 9)),
                if T ⊆ U then (2 : ℤ) ^ (4 - U.card) * mobiusCoeff f U else 0 := by
        rw [Finset.sum_comm]
      _ = _ := by
        congr 1; apply Finset.sum_congr rfl; intro U _
        rw [← Finset.sum_filter]
        have hfilt : (Finset.powersetCard j (Finset.univ : Finset (Fin 9))).filter (fun T => T ⊆ U) =
            U.powersetCard j := by ext T; simp [Finset.mem_powersetCard, and_comm]
        rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
  rw [h2]
  congr 1
  rw [sum_subsetsLe4_9_eq_layers]
  apply Finset.sum_congr rfl; intro u _
  unfold layerMobSum9
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro U hU
  rw [(Finset.mem_powersetCard.mp hU).2]
  by_cases hju : j ≤ u
  · rw [if_pos hju]
  · rw [if_neg hju, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **Track B Unconditional No-Go Theorem (`D = 8, w = (2^9, 1^k)` and `D = 12, w = (3^9, 1^k)`)**:
There does NOT exist a normalized degree-`≤ 4` Boolean function `A : BooleanFun 9`
(`A 0 = false`, `A (e_i) = true`) together with a second Boolean function `A' : BooleanFun 9`
satisfying `A' 0 = true` and `mobiusCoeff A' U = mobiusCoeff A U` for all `|U| ≥ 4`
(equivalently, `deg(A' - A) ≤ 3`). -/
theorem weighted_d8_no_2_9_1_proof
    (A A' : BooleanFun 9)
    (hA_deg : polyDegree A ≤ 4)
    (hA'_deg : polyDegree A' ≤ 4)
    (hdiff : ∀ U : Finset (Fin 9), 3 < U.card → mobiusCoeff A' U = mobiusCoeff A U)
    (hA0 : A (fun _ => false) = false)
    (hA1 : ∀ i : Fin 9, A (fun j => decide (j = i)) = true)
    (hA'0 : A' (fun _ => false) = true) : False := by
  set c0 := layerMobSum9 A 0
  set c1 := layerMobSum9 A 1
  set c2 := layerMobSum9 A 2
  set c3 := layerMobSum9 A 3
  set c4 := layerMobSum9 A 4
  set d0 := layerMobSum9 A' 0
  set d1 := layerMobSum9 A' 1
  set d2 := layerMobSum9 A' 2
  set d3 := layerMobSum9 A' 3
  have hd4 : layerMobSum9 A' 4 = c4 := by
    unfold layerMobSum9; apply Finset.sum_congr rfl; intro U hU
    exact hdiff U (by have := (Finset.mem_powersetCard.mp hU).2; omega)
  have hS := layerTrueCard9_eq_mobius A hA_deg
  have hT := layerTrueCard9_eq_mobius A' hA'_deg
  have hS0 : (layerCard9 A 0 : ℤ) = 0 := by rw [layerTrueCard9_zero, hA0]; rfl
  have hS1 : (layerCard9 A 1 : ℤ) = 9 := layerTrueCard9_one A hA1
  have hT0 : (layerCard9 A' 0 : ℤ) = 1 := by rw [layerTrueCard9_zero, hA'0]; rfl
  have hdec0 : (0 : ℕ) ≤ 0 ∧ ¬ (1 : ℕ) ≤ 0 ∧ ¬ (2 : ℕ) ≤ 0 ∧ ¬ (3 : ℕ) ≤ 0 ∧ ¬ (4 : ℕ) ≤ 0 ∧
      Nat.choose (9 - 0) (0 - 0) = 1 := by decide
  have hc0 : c0 = 0 := by
    have := hS 0; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    simp only [hdec0.1, hdec0.2.1, hdec0.2.2.1, hdec0.2.2.2.1, hdec0.2.2.2.2.1, hdec0.2.2.2.2.2,
      ↓reduceIte, Nat.cast_one, one_mul, zero_mul, add_zero] at this
    change (layerCard9 A 0 : ℤ) = c0 at this; omega
  have hdec1 : (0 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 1 ∧ ¬ (2 : ℕ) ≤ 1 ∧ ¬ (3 : ℕ) ≤ 1 ∧ ¬ (4 : ℕ) ≤ 1 ∧
      Nat.choose (9 - 0) (1 - 0) = 9 ∧ Nat.choose (9 - 1) (1 - 1) = 1 := by decide
  have hc1 : c1 = 9 := by
    have := hS 1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    simp only [hdec1.1, hdec1.2.1, hdec1.2.2.1, hdec1.2.2.2.1, hdec1.2.2.2.2.1,
      hdec1.2.2.2.2.2.1, hdec1.2.2.2.2.2.2, ↓reduceIte, Nat.cast_one, one_mul, zero_mul, add_zero] at this
    change (layerCard9 A 1 : ℤ) = (9 : ℤ) * c0 + c1 at this; omega
  have hd0 : d0 = 1 := by
    have := hT 0; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    simp only [hdec0.1, hdec0.2.1, hdec0.2.2.1, hdec0.2.2.2.1, hdec0.2.2.2.2.1, hdec0.2.2.2.2.2,
      ↓reduceIte, Nat.cast_one, one_mul, zero_mul, add_zero] at this
    change (layerCard9 A' 0 : ℤ) = d0 at this; omega
  have hS2_eq : (layerCard9 A 2 : ℤ) = 72 + c2 := by
    have := hS 2; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A 2 : ℤ) = _ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4 at this
    have hch : Nat.choose 9 2 = 36 ∧ Nat.choose 8 1 = 8 ∧ Nat.choose 7 0 = 1 := by decide
    simp only [hch.1, hch.2.1, hch.2.2] at this; norm_num at this; omega
  have hS5_eq : (layerCard9 A 5 : ℤ) = 630 + 35 * c2 + 15 * c3 + 5 * c4 := by
    have := hS 5; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A 5 : ℤ) = _ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4 at this
    have hch : Nat.choose 9 5 = 126 ∧ Nat.choose 8 4 = 70 ∧ Nat.choose 7 3 = 35 ∧
        Nat.choose 6 2 = 15 ∧ Nat.choose 5 1 = 5 := by decide
    simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at this; norm_num at this; omega
  have hS8_eq : (layerCard9 A 8 : ℤ) = 72 + 7 * c2 + 6 * c3 + 5 * c4 := by
    have := hS 8; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A 8 : ℤ) = _ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4 at this
    have hch : Nat.choose 9 8 = 9 ∧ Nat.choose 8 7 = 8 ∧ Nat.choose 7 6 = 7 ∧
        Nat.choose 6 5 = 6 ∧ Nat.choose 5 4 = 5 := by decide
    simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at this; norm_num at this; omega
  have hS9_eq : (layerCard9 A 9 : ℤ) = 9 + c2 + c3 + c4 := by
    have := hS 9; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A 9 : ℤ) = _ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4 at this
    have hch : Nat.choose 9 9 = 1 ∧ Nat.choose 8 8 = 1 ∧ Nat.choose 7 7 = 1 ∧
        Nat.choose 6 6 = 1 ∧ Nat.choose 5 5 = 1 := by decide
    simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at this; norm_num at this; omega
  have hT1_eq : (layerCard9 A' 1 : ℤ) = 9 + d1 := by
    have := hT 1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A' 1 : ℤ) = _ * d0 + _ * d1 + _ * d2 + _ * d3 + _ * layerMobSum9 A' 4 at this
    have hch : Nat.choose 9 1 = 9 ∧ Nat.choose 8 0 = 1 := by decide
    simp only [hch.1, hch.2] at this; norm_num at this; omega
  have hT4_eq : (layerCard9 A' 4 : ℤ) = 126 + 56 * d1 + 21 * d2 + 6 * d3 + c4 := by
    have := hT 4; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A' 4 : ℤ) = _ * d0 + _ * d1 + _ * d2 + _ * d3 + _ * layerMobSum9 A' 4 at this
    have hch : Nat.choose 9 4 = 126 ∧ Nat.choose 8 3 = 56 ∧ Nat.choose 7 2 = 21 ∧
        Nat.choose 6 1 = 6 ∧ Nat.choose 5 0 = 1 := by decide
    rw [hd4] at this; simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at this; norm_num at this; omega
  have hT7_eq : (layerCard9 A' 7 : ℤ) = 36 + 28 * d1 + 21 * d2 + 15 * d3 + 10 * c4 := by
    have := hT 7; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A' 7 : ℤ) = _ * d0 + _ * d1 + _ * d2 + _ * d3 + _ * layerMobSum9 A' 4 at this
    have hch : Nat.choose 9 7 = 36 ∧ Nat.choose 8 6 = 28 ∧ Nat.choose 7 5 = 21 ∧
        Nat.choose 6 4 = 15 ∧ Nat.choose 5 3 = 10 := by decide
    rw [hd4] at this; simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at this; norm_num at this; omega
  have hT8_eq : (layerCard9 A' 8 : ℤ) = 9 + 8 * d1 + 7 * d2 + 6 * d3 + 5 * c4 := by
    have := hT 8; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A' 8 : ℤ) = _ * d0 + _ * d1 + _ * d2 + _ * d3 + _ * layerMobSum9 A' 4 at this
    have hch : Nat.choose 9 8 = 9 ∧ Nat.choose 8 7 = 8 ∧ Nat.choose 7 6 = 7 ∧
        Nat.choose 6 5 = 6 ∧ Nat.choose 5 4 = 5 := by decide
    rw [hd4] at this; simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at this; norm_num at this; omega
  have hT9_eq : (layerCard9 A' 9 : ℤ) = 1 + d1 + d2 + d3 + c4 := by
    have := hT 9; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change (layerCard9 A' 9 : ℤ) = _ * d0 + _ * d1 + _ * d2 + _ * d3 + _ * layerMobSum9 A' 4 at this
    have hch : Nat.choose 9 9 = 1 ∧ Nat.choose 8 8 = 1 ∧ Nat.choose 7 7 = 1 ∧
        Nat.choose 6 6 = 1 ∧ Nat.choose 5 5 = 1 := by decide
    rw [hd4] at this; simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at this; norm_num at this; omega
  -- Upper bounds on the 9 key layer counts:
  have uS2 : (layerCard9 A 2 : ℤ) ≤ 36 := by
    have := layerTrueCard9_le A 2; rwa [show Nat.choose 9 2 = 36 by decide] at this
  have uS8 : (layerCard9 A 8 : ℤ) ≤ 9 := by
    have := layerTrueCard9_le A 8; rwa [show Nat.choose 9 8 = 9 by decide] at this
  have uS9 : (layerCard9 A 9 : ℤ) ≤ 1 := by
    have := layerTrueCard9_le A 9; rwa [show Nat.choose 9 9 = 1 by decide] at this
  have uT1 : (layerCard9 A' 1 : ℤ) ≤ 9 := by
    have := layerTrueCard9_le A' 1; rwa [show Nat.choose 9 1 = 9 by decide] at this
  have uT7 : (layerCard9 A' 7 : ℤ) ≤ 36 := by
    have := layerTrueCard9_le A' 7; rwa [show Nat.choose 9 7 = 36 by decide] at this
  have uT8 : (layerCard9 A' 8 : ℤ) ≤ 9 := by
    have := layerTrueCard9_le A' 8; rwa [show Nat.choose 9 8 = 9 by decide] at this
  -- Master 9-term positive integer identity:
  have hMaster :
      19 * (36 - (layerCard9 A 2 : ℤ)) + (layerCard9 A 5 : ℤ) + (9 - (layerCard9 A 8 : ℤ)) +
      9 * (1 - (layerCard9 A 9 : ℤ)) + 19 * (9 - (layerCard9 A' 1 : ℤ)) + (layerCard9 A' 4 : ℤ) +
      (36 - (layerCard9 A' 7 : ℤ)) + 9 * (9 - (layerCard9 A' 8 : ℤ)) + 63 * (layerCard9 A' 9 : ℤ) = 0 := by
    rw [hS2_eq, hS5_eq, hS8_eq, hS9_eq, hT1_eq, hT4_eq, hT7_eq, hT8_eq, hT9_eq]; ring
  have hc2 : c2 = -36 := by omega
  have hc3 : c3 = 49 := by omega
  have hc4 : c4 = -21 := by omega
  -- Compute exact Walsh-Fourier level sums A_0..A_4 from c0..c4:
  have hchA : Nat.choose 0 0 = 1 ∧ Nat.choose 1 0 = 1 ∧ Nat.choose 2 0 = 1 ∧ Nat.choose 3 0 = 1 ∧
      Nat.choose 4 0 = 1 ∧ Nat.choose 1 1 = 1 ∧ Nat.choose 2 1 = 2 ∧ Nat.choose 3 1 = 3 ∧
      Nat.choose 4 1 = 4 ∧ Nat.choose 2 2 = 1 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 4 2 = 6 ∧
      Nat.choose 3 3 = 1 ∧ Nat.choose 4 3 = 4 ∧ Nat.choose 4 4 = 1 := by decide
  have hZ0 : layerA9 A 0 = 3 := by
    have := layerA9_eq_mobius A 0 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change layerA9 A 0 = _ - _ * (_ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4) at this
    simp only [hchA.1, hchA.2.1, hchA.2.2.1, hchA.2.2.2.1, hchA.2.2.2.2.1] at this; norm_num at this; omega
  have hZ1 : layerA9 A 1 = -6 := by
    have := layerA9_eq_mobius A 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change layerA9 A 1 = _ - _ * (_ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4) at this
    simp only [hchA.2.2.2.2.2.1, hchA.2.2.2.2.2.2.1, hchA.2.2.2.2.2.2.2.1, hchA.2.2.2.2.2.2.2.2.1] at this
    norm_num at this; omega
  have hZ2 : layerA9 A 2 = -24 := by
    have := layerA9_eq_mobius A 2 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change layerA9 A 2 = _ - _ * (_ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4) at this
    simp only [hchA.2.2.2.2.2.2.2.2.2.1, hchA.2.2.2.2.2.2.2.2.2.2.1, hchA.2.2.2.2.2.2.2.2.2.2.2.1] at this
    norm_num at this; omega
  have hZ3 : layerA9 A 3 = 14 := by
    have := layerA9_eq_mobius A 3 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change layerA9 A 3 = _ - _ * (_ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4) at this
    simp only [hchA.2.2.2.2.2.2.2.2.2.2.2.2.1, hchA.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at this
    norm_num at this; omega
  have hZ4 : layerA9 A 4 = 21 := by
    have := layerA9_eq_mobius A 4 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    change layerA9 A 4 = _ - _ * (_ * c0 + _ * c1 + _ * c2 + _ * c3 + _ * c4) at this
    simp only [hchA.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at this; norm_num at this; omega
  -- Parseval contradiction: 64 = ∑_{|T| ≤ 4} z_T^2 ≥ 9 + 6 + 24 + 14 + 21 = 74!
  have hP := parseval_deg4_dim9 A hA_deg
  rw [sum_subsetsLe4_9_eq_layers] at hP
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hP
  have hE0 : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 = 9 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    have hz0 : zCoeff9 A ∅ = 3 := by
      unfold layerA9 at hZ0; rw [Finset.powersetCard_zero, Finset.sum_singleton] at hZ0; exact hZ0
    rw [hz0]; norm_num
  have hE1 : 6 ≤ ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 := by
    have hle : ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 9)), (-zCoeff9 A T) ≤
        ∑ T ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 :=
      Finset.sum_le_sum (fun T _ => neg_le_sq_int (zCoeff9 A T))
    rw [Finset.sum_neg_distrib] at hle; change -layerA9 A 1 ≤ _ at hle; omega
  have hE2 : 24 ≤ ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 := by
    have hle : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 9)), (-zCoeff9 A T) ≤
        ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 :=
      Finset.sum_le_sum (fun T _ => neg_le_sq_int (zCoeff9 A T))
    rw [Finset.sum_neg_distrib] at hle; change -layerA9 A 2 ≤ _ at hle; omega
  have hE3 : 14 ≤ ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 := by
    have hle : ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 9)), zCoeff9 A T ≤
        ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 :=
      Finset.sum_le_sum (fun T _ => id_le_sq_int (zCoeff9 A T))
    change layerA9 A 3 ≤ _ at hle; omega
  have hE4 : 21 ≤ ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 := by
    have hle : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 9)), zCoeff9 A T ≤
        ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 9)), (zCoeff9 A T) ^ 2 :=
      Finset.sum_le_sum (fun T _ => id_le_sq_int (zCoeff9 A T))
    change layerA9 A 4 ≤ _ at hle; omega
  omega

/-- Corollary stated directly in terms of real multivariate polynomials (`MvPolynomial (Fin 10) ℝ`)
for weighted degree `≤ 8` under weights `w = (2^9, 1)`: NO normalized, origin-sensitive Boolean
function `F : BooleanFun 10` of weighted degree `≤ 8` exists! -/
theorem weighted_d8_no_2_9_1_poly_proof
    (F : BooleanFun 10)
    (P : MvPolynomial (Fin 10) ℝ)
    (hwdeg : ∀ m ∈ P.support,
      (∑ i : Fin 9, 2 * m i.castSucc) + m (Fin.last 9) ≤ 8)
    (hrep : ∀ x : Fin 10 → Bool,
      MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 10, F (fun j => decide (j = i)) = true) : False := by
  -- Slice `A(x) = F(x, false)` and `A'(x) = F(x, true)` on `Fin 9` using a clean non-dependent snoc!
  let snocB : (Fin 9 → Bool) → Bool → (Fin 10 → Bool) :=
    fun x b i => if h : i.val < 9 then x ⟨i.val, h⟩ else b
  let A : BooleanFun 9 := fun x => F (snocB x false)
  let A' : BooleanFun 9 := fun x => F (snocB x true)
  -- Direct alternating-sum helper: if `g : Finset (Fin 9) → ℝ` is independent of some `e ∈ U`,
  -- its alternating sum over `U.powerset` vanishes!
  have halt_zero : ∀ (U : Finset (Fin 9)) (g : Finset (Fin 9) → ℝ) (e : Fin 9),
      e ∈ U → (∀ S ∈ U.powerset, g S = g (S.erase e)) →
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * g S = 0 := by
    intro U g e heU hindep
    have hpart : U.powerset = (U.powerset.filter (fun S => e ∈ S)) ∪ (U.powerset.filter (fun S => e ∉ S)) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (U.powerset.filter (fun S => e ∈ S)) (U.powerset.filter (fun S => e ∉ S)) := by
      rw [Finset.disjoint_left]; intro S h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hpart, Finset.sum_union hdisj]
    have hmatch :
        ∑ S ∈ U.powerset.filter (fun S => e ∈ S), (-1 : ℝ) ^ (U.card - S.card) * g S =
        - ∑ S ∈ U.powerset.filter (fun S => e ∉ S), (-1 : ℝ) ^ (U.card - S.card) * g S := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ => S.erase e) ?_ ?_ ?_ ?_
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact ⟨Finset.Subset.trans (Finset.erase_subset e S) hS.1, Finset.notMem_erase e S⟩
      · intro S₁ hS₁ S₂ hS₂ hEq; simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        refine ⟨insert e S, ?_, Finset.erase_insert hS.2⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset heU hS.1, Finset.mem_insert_self e S⟩
      · intro S hS
        rw [hindep S (Finset.mem_filter.mp hS).1]
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        have hle := Finset.card_le_card hS.1
        have hpos := Finset.card_pos.mpr ⟨e, hS.2⟩
        have hce := Finset.card_erase_of_mem hS.2
        have hexp : U.card - (S.erase e).card = (U.card - S.card) + 1 := by omega
        rw [hexp, pow_succ]; ring
    linarith
  -- Helper: any `f : BooleanFun 9` with `mobiusCoeff f U = 0` for `|U| > 4` has `polyDegree f ≤ 4`!
  have hdeg_of_mob : ∀ f : BooleanFun 9,
      (∀ U : Finset (Fin 9), 4 < U.card → mobiusCoeff f U = 0) → polyDegree f ≤ 4 := by
    intro f hzero
    refine Nat.sInf_le ⟨multilinearPoly (fun S => (mobiusCoeff f S : ℝ)), representsPoly_mobius f,
      totalDegree_multilinearPoly_le (fun S => (mobiusCoeff f S : ℝ)) 4
        (fun S hS => by exact_mod_cast hzero S hS)⟩
  -- Helper: compute `(mobiusCoeff (fun x => F (snocB x b)) U : ℝ)` by expanding `P`!
  have hmob_eval : ∀ (b : Bool) (U : Finset (Fin 9)),
      (mobiusCoeff (fun x : Fin 9 → Bool => F (snocB x b)) U : ℝ) =
      ∑ m ∈ P.support, ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
        MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) b i))
          (MvPolynomial.monomial m (P.coeff m)) := by
    intro b U
    unfold mobiusCoeff; push_cast
    have hstep :
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (boolToInt (F (snocB (indicator S) b)) : ℝ) =
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) b i)) P := by
      apply Finset.sum_congr rfl; intro S _
      rw [← boolToReal_eq_cast, hrep]
    rw [hstep]
    have hexp : ∀ S ∈ U.powerset,
        (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) b i)) P =
        ∑ m ∈ P.support, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) b i))
            (MvPolynomial.monomial m (P.coeff m)) := by
      intro S _
      conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  -- Support of `m` on the first 9 coordinates has card ≤ ∑_{i : Fin 9} m i.castSucc!
  have hsupp9_le : ∀ m : Fin 10 →₀ ℕ,
      (Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0)).card ≤ ∑ j : Fin 9, m j.castSucc := by
    intro m
    calc (Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0)).card
        = ∑ _ ∈ Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0), 1 := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0), m j.castSucc :=
          Finset.sum_le_sum (fun j hj => Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j : Fin 9, m j.castSucc :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  -- Helper: if `m e.castSucc = 0`, then evaluating `monomial m c` at `snocB (indicator S) b` is independent of `e`!
  have hmon_indep : ∀ (m : Fin 10 →₀ ℕ) (b : Bool) (e : Fin 9),
      m e.castSucc = 0 → ∀ S : Finset (Fin 9),
      MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) b i)) (MvPolynomial.monomial m (P.coeff m)) =
      MvPolynomial.eval (fun i => boolToReal (snocB (indicator (S.erase e)) b i)) (MvPolynomial.monomial m (P.coeff m)) := by
    intro m b e hem0 S
    simp only [MvPolynomial.eval_monomial]; congr 1
    apply Finset.prod_congr rfl; intro i hi
    by_cases hi9 : i.val < 9
    · have hieq : i = (⟨i.val, hi9⟩ : Fin 9).castSucc := by ext; rfl
      have hne : (⟨i.val, hi9⟩ : Fin 9) ≠ e := by
        intro h; apply Finsupp.mem_support_iff.mp hi
        rw [hieq, h]; exact hem0
      simp only [snocB, dif_pos hi9, indicator, Finset.mem_erase, hne, false_and, ne_eq, not_false_eq_true, true_and]
    · simp only [snocB, dif_neg hi9]
  -- 1. Both `A` and `A'` have `mobiusCoeff = 0` for `|U| > 4`, hence `polyDegree ≤ 4`!
  have hmob_le4 : ∀ (b : Bool) (U : Finset (Fin 9)), 4 < U.card →
      mobiusCoeff (fun x : Fin 9 → Bool => F (snocB x b)) U = 0 := by
    intro b U hU
    apply Int.cast_injective (α := ℝ); rw [Int.cast_zero, hmob_eval]
    apply Finset.sum_eq_zero; intro m hm
    have hw := hwdeg m hm
    have h2 : 2 * ∑ j : Fin 9, m j.castSucc = ∑ j : Fin 9, 2 * m j.castSucc := Finset.mul_sum ..
    have hs4 : (Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0)).card ≤ 4 := by
      have := hsupp9_le m; omega
    have hne : (U \ Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty; omega
    obtain ⟨e, he⟩ := hne
    have heU : e ∈ U := (Finset.mem_sdiff.mp he).1
    have hem0 : m e.castSucc = 0 := by
      have := (Finset.mem_sdiff.mp he).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
    exact halt_zero U _ e heU (fun S _ => hmon_indep m b e hem0 S)
  have hA_deg : polyDegree A ≤ 4 := hdeg_of_mob A (hmob_le4 false)
  have hA'_deg : polyDegree A' ≤ 4 := hdeg_of_mob A' (hmob_le4 true)
  -- 2. `mobiusCoeff A' U = mobiusCoeff A U` for all `|U| > 3`!
  have hdiff : ∀ U : Finset (Fin 9), 3 < U.card → mobiusCoeff A' U = mobiusCoeff A U := by
    intro U hU
    have hcast : ((mobiusCoeff A' U - mobiusCoeff A U : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sub, hmob_eval true U, hmob_eval false U, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro m hm
      rw [← Finset.sum_sub_distrib]
      by_cases hm9 : m (Fin.last 9) = 0
      · apply Finset.sum_eq_zero; intro S _
        have heq : MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) true i))
              (MvPolynomial.monomial m (P.coeff m)) =
            MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) false i))
              (MvPolynomial.monomial m (P.coeff m)) := by
          simp only [MvPolynomial.eval_monomial]; congr 1
          apply Finset.prod_congr rfl; intro i hi
          by_cases hi9 : i.val < 9
          · simp only [snocB, dif_pos hi9]
          · have hilast : i = Fin.last 9 := by ext; simp [Fin.last]; omega
            exact absurd (hilast ▸ hm9) (Finsupp.mem_support_iff.mp hi)
        rw [heq, sub_self]
      · have hw := hwdeg m hm
        have hpos9 : 1 ≤ m (Fin.last 9) := Nat.pos_of_ne_zero hm9
        have h2 : 2 * ∑ j : Fin 9, m j.castSucc = ∑ j : Fin 9, 2 * m j.castSucc := Finset.mul_sum ..
        have hs3 : (Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0)).card ≤ 3 := by
          have := hsupp9_le m; omega
        have hne : (U \ Finset.univ.filter (fun j : Fin 9 => m j.castSucc ≠ 0)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have := Finset.card_le_card hempty; omega
        obtain ⟨e, he⟩ := hne
        have heU : e ∈ U := (Finset.mem_sdiff.mp he).1
        have hem0 : m e.castSucc = 0 := by
          have := (Finset.mem_sdiff.mp he).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
        have hrew : ∀ S ∈ U.powerset,
            (-1 : ℝ) ^ (U.card - S.card) *
              MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) true i))
                (MvPolynomial.monomial m (P.coeff m)) -
            (-1 : ℝ) ^ (U.card - S.card) *
              MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) false i))
                (MvPolynomial.monomial m (P.coeff m)) =
            (-1 : ℝ) ^ (U.card - S.card) *
              (MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) true i))
                (MvPolynomial.monomial m (P.coeff m)) -
               MvPolynomial.eval (fun i => boolToReal (snocB (indicator S) false i))
                (MvPolynomial.monomial m (P.coeff m))) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hrew]
        refine halt_zero U _ e heU (fun S _ => ?_)
        rw [hmon_indep m true e hem0 S, hmon_indep m false e hem0 S]
    have h0' : mobiusCoeff A' U - mobiusCoeff A U = 0 := Int.cast_injective (by simpa using hcast)
    omega
  have hA0' : A (fun _ => false) = false := by
    have : snocB (fun _ => false) false = (fun _ => false) := by
      funext i; simp only [snocB]; split_ifs <;> rfl
    change F (snocB (fun _ => false) false) = false; rw [this]; exact hF0
  have hA1' : ∀ i : Fin 9, A (fun j => decide (j = i)) = true := by
    intro i
    have : snocB (fun j => decide (j = i)) false = fun j : Fin 10 => decide (j = i.castSucc) := by
      funext j; simp only [snocB]
      by_cases hj9 : j.val < 9
      · rw [dif_pos hj9]
        have : (⟨j.val, hj9⟩ : Fin 9) = i ↔ j = i.castSucc :=
          ⟨fun h => by ext; simpa using congrArg Fin.val h,
           fun h => by ext; simpa using congrArg Fin.val h⟩
        simp [this]
      · rw [dif_neg hj9]
        have hne : j ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
        rw [decide_eq_false hne]
    change F (snocB (fun j => decide (j = i)) false) = true
    rw [this]; exact hF1 i.castSucc
  have hA'0' : A' (fun _ => false) = true := by
    have : snocB (fun _ => false) true = fun j : Fin 10 => decide (j = Fin.last 9) := by
      funext j; simp only [snocB]
      by_cases hj9 : j.val < 9
      · rw [dif_pos hj9]
        have hne : j ≠ Fin.last 9 := by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        rw [decide_eq_false hne]
      · rw [dif_neg hj9]
        have heq : j = Fin.last 9 := by ext; simp [Fin.last]; omega
        rw [decide_eq_true heq]
    change F (snocB (fun _ => false) true) = true
    rw [this]; exact hF1 (Fin.last 9)
  exact weighted_d8_no_2_9_1_proof A A' hA_deg hA'_deg hdiff hA0' hA1' hA'0'

end DegreeSensitivity
