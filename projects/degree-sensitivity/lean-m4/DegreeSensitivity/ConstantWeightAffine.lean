module

public import DegreeSensitivity.AntipodalSpectralRigidity

@[expose] public section

/-!
# Constant-Weight Affine Subspace Lemma (`dim(A) ≤ k`)

Self-contained Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) of the elementary Walsh–Fourier bound:

If an injective affine map `A : (Fin d → Bool) → (Fin n → Bool)` (representing a
`d`-dimensional affine subspace of `𝔽₂^n`) has constant Hamming weight `k` on every point
`x : Fin d → Bool`, then `d ≤ k`.

This directly backs the simplified P21 exclusion in Paper A (`8` weight-`2` edges forming
a `3`-dimensional affine subspace yields `3 ≤ 2`, immediate contradiction).
-/

namespace DegreeSensitivity

open scoped BigOperators

/-- Boolean parity of the coordinates of `x` in `M`: `true` iff `#{j ∈ M : x j = true}` is odd. -/
def subsetParity {d : ℕ} (M : Finset (Fin d)) (x : Fin d → Bool) : Bool :=
  (M.filter (fun j => x j = true)).card % 2 == 1

private lemma walshSign_eq_parity {d : ℕ} (M : Finset (Fin d)) (x : Fin d → Bool) :
    walshSign M x = if subsetParity M x then (-1 : ℤ) else 1 := by
  have h1 : walshSign M x = (-1 : ℤ) ^ (M.filter (fun j => x j = true)).card := by
    unfold walshSign
    rw [← Finset.prod_filter_mul_prod_filter_not M (fun j => x j = true)]
    have hpos : ∏ j ∈ M.filter (fun j => x j = true), (if x j then (-1 : ℤ) else 1) =
        (-1 : ℤ) ^ (M.filter (fun j => x j = true)).card := by
      calc ∏ j ∈ M.filter (fun j => x j = true), (if x j then (-1 : ℤ) else 1)
          = ∏ _j ∈ M.filter (fun j => x j = true), (-1 : ℤ) :=
            Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
        _ = (-1 : ℤ) ^ (M.filter (fun j => x j = true)).card := Finset.prod_const _
    have hneg : ∏ j ∈ M.filter (fun j => ¬ x j = true), (if x j then (-1 : ℤ) else 1) = 1 := by
      calc ∏ j ∈ M.filter (fun j => ¬ x j = true), (if x j then (-1 : ℤ) else 1)
          = ∏ _j ∈ M.filter (fun j => ¬ x j = true), (1 : ℤ) :=
            Finset.prod_congr rfl (fun j hj => by
              have h := (Finset.mem_filter.mp hj).2
              cases hx : x j <;> simp_all)
        _ = 1 := Finset.prod_const_one
    rw [hpos, hneg, mul_one]
  rw [h1]
  unfold subsetParity
  by_cases hodd : (M.filter (fun j => x j = true)).card % 2 = 1
  · have ho : Odd (M.filter (fun j => x j = true)).card := Nat.odd_iff.mpr hodd
    simp [hodd, Odd.neg_one_pow ho]
  · have hev : (M.filter (fun j => x j = true)).card % 2 = 0 := by omega
    have he : Even (M.filter (fun j => x j = true)).card := Nat.even_iff.mpr hev
    simp [hev, Even.neg_one_pow he]

private lemma two_boolToInt_affine {d : ℕ} (c : Bool) (M : Finset (Fin d)) (x : Fin d → Bool) :
    2 * boolToInt (xor c (subsetParity M x)) =
      1 - (if c then (-1 : ℤ) else 1) * walshSign M x := by
  rw [walshSign_eq_parity]
  cases c <;> cases subsetParity M x <;> simp [boolToInt]

private lemma sum_walshSign_const_eq {d : ℕ} (T : Finset (Fin d)) :
    ∑ x : Fin d → Bool, walshSign T x = if T = ∅ then (2 : ℤ) ^ d else 0 := by
  by_cases hT : T = ∅
  · subst hT
    simp [walshSign_empty, Fintype.card_bool]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hT)]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun x => Function.update x i₀ (!x i₀)
        invFun := fun x => Function.update x i₀ (!x i₀)
        left_inv := fun x => by
          funext j; by_cases h : j = i₀
          · subst h; simp
          · simp [h]
        right_inv := fun x => by
          funext j; by_cases h : j = i₀
          · subst h; simp
          · simp [h] }
    have hinv : ∑ x : Fin d → Bool, walshSign T x = ∑ x : Fin d → Bool, walshSign T (flip x) :=
      (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
    have hneg : ∀ x : Fin d → Bool, walshSign T (flip x) = -walshSign T x :=
      fun x => walshSign_flip T i₀ hi₀ x
    simp_rw [hneg, Finset.sum_neg_distrib] at hinv
    omega

private lemma sum_walshSign_mul_eq {d : ℕ} (S T : Finset (Fin d)) :
    ∑ x : Fin d → Bool, walshSign S x * walshSign T x = if S = T then (2 : ℤ) ^ d else 0 := by
  have h1 : ∀ x : Fin d → Bool, walshSign S x * walshSign T x = walshSign (symmDiff S T) x :=
    fun x => walshSign_mul S T x
  simp_rw [h1]
  rw [sum_walshSign_const_eq]
  have hiff : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  by_cases h : S = T
  · simp [h]
  · have hne : symmDiff S T ≠ ∅ := fun heq => h (hiff.mp heq)
    simp [h, hne]

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter (fun a => ¬ p a)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  rw [← Finset.card_union_of_disjoint hd]
  congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- **Constant-Weight Affine Subspace Lemma (`dim(A) ≤ k`)**:
If an injective affine map `x ↦ (i ↦ xor (c i) (subsetParity (M i) x))` from `𝔽₂^d` to `𝔽₂^n`
has constant Hamming weight `k` for every `x : Fin d → Bool`, then `d ≤ k`. -/
theorem constant_weight_affine_subspace_dim_le_proof
    {n d k : ℕ} (c : Fin n → Bool) (M : Fin n → Finset (Fin d))
    (hinj : Function.Injective (fun x : Fin d → Bool => fun i : Fin n => xor (c i) (subsetParity (M i) x)))
    (hwt : ∀ x : Fin d → Bool,
      (Finset.univ.filter (fun i : Fin n => xor (c i) (subsetParity (M i) x) = true)).card = k) :
    d ≤ k := by
  -- Step 1: Express `2 * k` as `n - ∑ i, sgn(c i) * walshSign (M i) x`.
  have hpoint : ∀ x : Fin d → Bool,
      (2 * k : ℤ) = (n : ℤ) - ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) * walshSign (M i) x := by
    intro x
    have hk : (k : ℤ) = ∑ i : Fin n, boolToInt (xor (c i) (subsetParity (M i) x)) := by
      rw [← hwt x, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro i _
      cases xor (c i) (subsetParity (M i) x) <;> simp [boolToInt]
    calc (2 * k : ℤ)
        = ∑ i : Fin n, 2 * boolToInt (xor (c i) (subsetParity (M i) x)) := by
          rw [hk, Finset.mul_sum]
      _ = ∑ i : Fin n, (1 - (if c i then (-1 : ℤ) else 1) * walshSign (M i) x) := by
          apply Finset.sum_congr rfl; intro i _; exact two_boolToInt_affine (c i) (M i) x
      _ = (n : ℤ) - ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) * walshSign (M i) x := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
  -- Step 2: Walsh orthogonality at every nonempty `T` forces balanced signs, hence even multiplicity.
  have h2d_pos : (0 : ℤ) < (2 : ℤ) ^ d := pow_pos (by norm_num) d
  have hbal : ∀ T : Finset (Fin d), T ≠ ∅ →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = T), (if c i then (-1 : ℤ) else 1) = 0 := by
    intro T hT
    have hsum_zero : ∑ x : Fin d → Bool, (2 * k : ℤ) * walshSign T x = 0 := by
      rw [← Finset.mul_sum, sum_walshSign_const_eq, ite_eq_right_iff.mpr (fun h => absurd h hT), mul_zero]
    have hsum_rhs : ∑ x : Fin d → Bool, (2 * k : ℤ) * walshSign T x =
        -((2 : ℤ) ^ d * ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = T),
          (if c i then (-1 : ℤ) else 1)) := by
      calc ∑ x : Fin d → Bool, (2 * k : ℤ) * walshSign T x
          = ∑ x : Fin d → Bool,
              ((n : ℤ) * walshSign T x -
                ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) * (walshSign (M i) x * walshSign T x)) := by
            apply Finset.sum_congr rfl; intro x _
            rw [hpoint x, sub_mul, Finset.sum_mul]
            congr 1; apply Finset.sum_congr rfl; intro i _; ring
        _ = (n : ℤ) * (∑ x : Fin d → Bool, walshSign T x) -
              ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) *
                (∑ x : Fin d → Bool, walshSign (M i) x * walshSign T x) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
        _ = 0 - ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) * (if M i = T then (2 : ℤ) ^ d else 0) := by
            rw [sum_walshSign_const_eq, ite_eq_right_iff.mpr (fun h => absurd h hT), mul_zero]
            congr 1; apply Finset.sum_congr rfl; intro i _; rw [sum_walshSign_mul_eq]
        _ = -((2 : ℤ) ^ d * ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = T),
              (if c i then (-1 : ℤ) else 1)) := by
            rw [zero_sub, Finset.mul_sum, Finset.sum_filter]
            congr 1; apply Finset.sum_congr rfl; intro i _
            by_cases hMi : M i = T <;> simp [hMi, mul_comm]
    rw [hsum_rhs] at hsum_zero
    nlinarith
  have hmult_ge_two : ∀ T : Finset (Fin d), T ≠ ∅ →
      (∃ i : Fin n, M i = T) →
      2 ≤ (Finset.univ.filter (fun i : Fin n => M i = T)).card := by
    intro T hT ⟨i0, hi0⟩
    have h0 := hbal T hT
    set S := Finset.univ.filter (fun i : Fin n => M i = T)
    have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
    have heven : Even S.card := by
      have hsplit : ∑ i ∈ S, (if c i then (-1 : ℤ) else 1) =
          (S.filter (fun i => c i = false)).card - (S.filter (fun i => c i = true)).card := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun i => c i = true)]
        have ht : ∑ i ∈ S.filter (fun i => c i = true), (if c i then (-1 : ℤ) else 1) =
            -((S.filter (fun i => c i = true)).card : ℤ) := by
          calc ∑ i ∈ S.filter (fun i => c i = true), (if c i then (-1 : ℤ) else 1)
              = ∑ _i ∈ S.filter (fun i => c i = true), (-1 : ℤ) :=
                Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
            _ = -((S.filter (fun i => c i = true)).card : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hf : ∑ i ∈ S.filter (fun i => ¬ c i = true), (if c i then (-1 : ℤ) else 1) =
            ((S.filter (fun i => c i = false)).card : ℤ) := by
          have hflt : S.filter (fun i => ¬ c i = true) = S.filter (fun i => c i = false) := by
            ext i; simp only [Finset.mem_filter, Bool.not_eq_true]
          rw [hflt]
          calc ∑ i ∈ S.filter (fun i => c i = false), (if c i then (-1 : ℤ) else 1)
              = ∑ _i ∈ S.filter (fun i => c i = false), (1 : ℤ) :=
                Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
            _ = ((S.filter (fun i => c i = false)).card : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [ht, hf]; ring
      have htot : (S.filter (fun i => c i = false)).card + (S.filter (fun i => c i = true)).card = S.card := by
        have hflt : S.filter (fun i => ¬ c i = true) = S.filter (fun i => c i = false) := by
          ext i; simp only [Finset.mem_filter, Bool.not_eq_true]
        rw [← hflt, add_comm]
        exact card_filter_add_not S (fun i => c i = true)
      rw [hsplit] at h0
      refine ⟨(S.filter (fun i => c i = true)).card, ?_⟩
      omega
    rcases heven with ⟨m, hm⟩
    omega
  -- Step 3: Walsh orthogonality at `T = ∅` bounds `#{i : M i ≠ ∅} ≤ 2 * k`.
  have hnz_le : (Finset.univ.filter (fun i : Fin n => M i ≠ ∅)).card ≤ 2 * k := by
    have hsum_lhs : ∑ x : Fin d → Bool, (2 * k : ℤ) = (2 : ℤ) ^ d * (2 * k : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    have hsum_rhs : ∑ x : Fin d → Bool, (2 * k : ℤ) =
        (2 : ℤ) ^ d * ((n : ℤ) - ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = ∅),
          (if c i then (-1 : ℤ) else 1)) := by
      calc ∑ x : Fin d → Bool, (2 * k : ℤ)
          = ∑ x : Fin d → Bool, ((n : ℤ) - ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) * walshSign (M i) x) :=
            Finset.sum_congr rfl (fun x _ => hpoint x)
        _ = (2 : ℤ) ^ d * (n : ℤ) -
              ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) * (∑ x : Fin d → Bool, walshSign (M i) x) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
            push_cast
            congr 1; apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
        _ = (2 : ℤ) ^ d * (n : ℤ) -
              ∑ i : Fin n, (if c i then (-1 : ℤ) else 1) * (if M i = ∅ then (2 : ℤ) ^ d else 0) := by
            congr 1; apply Finset.sum_congr rfl; intro i _; rw [sum_walshSign_const_eq]
        _ = (2 : ℤ) ^ d * ((n : ℤ) - ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = ∅),
              (if c i then (-1 : ℤ) else 1)) := by
            rw [mul_sub, Finset.mul_sum, Finset.sum_filter]
            congr 1; apply Finset.sum_congr rfl; intro i _
            by_cases hMi : M i = ∅ <;> simp [hMi, mul_comm]
    have h2k_eq : (2 * k : ℤ) = (n : ℤ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = ∅), (if c i then (-1 : ℤ) else 1) := by
      nlinarith
    have hle_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = ∅),
        (if c i then (-1 : ℤ) else 1) ≤ ((Finset.univ.filter (fun i : Fin n => M i = ∅)).card : ℤ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => M i = ∅), (if c i then (-1 : ℤ) else 1)
          ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin n => M i = ∅), (1 : ℤ) := by
            apply Finset.sum_le_sum; intro i _; cases c i <;> omega
        _ = ((Finset.univ.filter (fun i : Fin n => M i = ∅)).card : ℤ) := by simp
    have hpart : (Finset.univ.filter (fun i : Fin n => M i = ∅)).card +
        (Finset.univ.filter (fun i : Fin n => M i ≠ ∅)).card = n := by
      simpa using card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i => M i = ∅)
    omega
  -- Step 4: Set `U = (image M).erase ∅`; then `2 * U.card ≤ #{i : M i ≠ ∅} ≤ 2 * k`, so `U.card ≤ k`.
  let U : Finset (Finset (Fin d)) := (Finset.univ.image M).erase ∅
  have hU_le_k : U.card ≤ k := by
    have hfiber : (Finset.univ.filter (fun i : Fin n => M i ≠ ∅)).card =
        ∑ T ∈ U, (Finset.univ.filter (fun i : Fin n => M i = T)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, U,
          Finset.mem_erase, Finset.mem_image]
        constructor
        · intro hne; exact ⟨M i, ⟨hne, ⟨i, rfl⟩⟩, rfl⟩
        · rintro ⟨T, ⟨hTne, _⟩, rfl⟩; exact hTne
      · intro T₁ _ T₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    have hsum_lb : 2 * U.card ≤ ∑ T ∈ U, (Finset.univ.filter (fun i : Fin n => M i = T)).card := by
      calc 2 * U.card = ∑ _ ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ T ∈ U, (Finset.univ.filter (fun i : Fin n => M i = T)).card := by
            apply Finset.sum_le_sum; intro T hT
            have hTne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hT).2
            exact hmult_ge_two T hTne ⟨i, hi⟩
    omega
  -- Step 5: Injectivity of `A` forces injectivity of `x ↦ (T ∈ U ↦ subsetParity T x)`, hence `2^d ≤ 2^U.card`.
  have hproj_inj : Function.Injective (fun x : Fin d → Bool => fun T : {T // T ∈ U} => subsetParity T.1 x) := by
    intro x₁ x₂ hEq
    apply hinj
    funext i
    dsimp only
    by_cases hMi : M i = ∅
    · simp [hMi, subsetParity]
    · have hmem : M i ∈ U := Finset.mem_erase.mpr ⟨hMi, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      have hp := congrFun hEq ⟨M i, hmem⟩
      dsimp only at hp
      rw [hp]
  have hcard_le := Fintype.card_le_of_injective _ hproj_inj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at hcard_le
  have hd_le_U : d ≤ U.card := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le
  omega

end DegreeSensitivity
