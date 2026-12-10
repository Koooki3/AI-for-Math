module

public import DegreeSensitivity.AntipodalSpectralRigidity

@[expose] public section

/-!
# Weighted Fourier Granularity & Unconditional No-Go for `D = 6, w = (2^3, 1^{10})`

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:

1. **Weighted Fourier Granularity Lemma** (`weighted_fourier_granularity_d6`):
   For any Boolean function `F : {0,1}^{13} → {0,1}` represented by a real polynomial of
   weighted degree `≤ 6` under weights `w = (2^3, 1^{10})`, its scaled Walsh–Fourier
   coefficients `z_T = 32 * F̂_±(T) ∈ ℤ` satisfy **`2^a ∣ z_T`**, where `a = |T ∩ {0,1,2}|`
   is the number of heavy variables in `T`.

2. **Unconditional No-Go for `D = 6, w = (2^3, 1^{10})`** (`weighted_d6_no_2_3_1_10_poly_proof`):
   No normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` admits a real
   multivariate polynomial of weighted degree `≤ 6` under `w = (2^3, 1^{10})`.
   Using pure-integer multiplier `M = 1296` over 15 bi-graded Hamming-layer sums and
   16 weighted granular Parseval blocks, the proof establishes the exact contradiction
   `1296 * 1024 ≥ 1296 * (1408 - 306) = 1296 * 1102`.
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-- Number of heavy coordinates (`i.val < 3`) in a subset `U ⊆ Fin 13`. -/
private def heavyCard13 (U : Finset (Fin 13)) : ℕ :=
  (U.filter (fun i : Fin 13 => i.val < 3)).card

/-- Number of light coordinates (`3 ≤ i.val`) in a subset `U ⊆ Fin 13`. -/
private def lightCard13 (U : Finset (Fin 13)) : ℕ :=
  (U.filter (fun i : Fin 13 => 3 ≤ i.val)).card

/-- Weighted degree `2 * |U ∩ H| + |U ∩ L|` of a subset `U ⊆ Fin 13`. -/
private def wdeg13 (U : Finset (Fin 13)) : ℕ :=
  2 * heavyCard13 U + lightCard13 U

private lemma heavyCard_add_lightCard (U : Finset (Fin 13)) :
    heavyCard13 U + lightCard13 U = U.card := by
  unfold heavyCard13 lightCard13
  have hpart : U = (U.filter (fun i : Fin 13 => i.val < 3)) ∪
      (U.filter (fun i : Fin 13 => 3 ≤ i.val)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hi; by_cases h : i.val < 3 <;> [left; right] <;> exact ⟨hi, by omega⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint (U.filter (fun i : Fin 13 => i.val < 3))
      (U.filter (fun i : Fin 13 => 3 ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2; omega
  conv_rhs => rw [hpart]
  exact (Finset.card_union_of_disjoint hdisj).symm

private lemma card_add_heavyCard_eq_wdeg (U : Finset (Fin 13)) :
    U.card + heavyCard13 U = wdeg13 U := by
  have := heavyCard_add_lightCard U
  unfold wdeg13; omega

/-- All subsets `T ⊆ Fin 13` with weighted degree `wdeg13 T ≤ 6`. -/
private def subsetsW6 : Finset (Finset (Fin 13)) :=
  (Finset.univ : Finset (Finset (Fin 13))).filter (fun T => wdeg13 T ≤ 6)

/-- Exact integer Walsh–Fourier coefficient `z_T = 32 * ĥ(T)` for weighted degree `≤ 6`. -/
private def zCoeff13 (F : BooleanFun 13) (T : Finset (Fin 13)) : ℤ :=
  (if T = ∅ then (32 : ℤ) else 0) -
    (-1 : ℤ) ^ T.card *
      ∑ U ∈ subsetsW6.filter (fun U => T ⊆ U),
        (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U

/-- **Weighted Fourier Granularity Lemma (`2^a ∣ z_T`)**:
For every `T ∈ subsetsW6`, `2^(heavyCard13 T)` divides `zCoeff13 F T`. -/
private lemma weighted_fourier_granularity_d6 (F : BooleanFun 13) {T : Finset (Fin 13)}
    (hT : T ∈ subsetsW6) :
    (2 : ℤ) ^ (heavyCard13 T) ∣ zCoeff13 F T := by
  by_cases hTe : T = ∅
  · subst hTe; simp [heavyCard13]
  · unfold zCoeff13; rw [if_neg hTe, zero_sub]
    apply dvd_neg.mpr
    apply dvd_mul_of_dvd_right
    apply Finset.dvd_sum
    intro U hU
    have hUW : wdeg13 U ≤ 6 := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
    have hTU : T ⊆ U := (Finset.mem_filter.mp hU).2
    have ha_le : heavyCard13 T ≤ heavyCard13 U :=
      Finset.card_le_card (Finset.filter_subset_filter _ hTU)
    have hcard_eq := card_add_heavyCard_eq_wdeg U
    have hexp : heavyCard13 T ≤ 6 - U.card := by omega
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow (2 : ℤ) hexp

/-- Direct alternating-sum cancellation: if `g` is independent of `e ∈ U`, its Möbius sum vanishes. -/
private lemma alt_sum_zero_13 (U : Finset (Fin 13)) (g : Finset (Fin 13) → ℝ) (e : Fin 13)
    (heU : e ∈ U) (hindep : ∀ S ∈ U.powerset, g S = g (S.erase e)) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * g S = 0 := by
  have hpart : U.powerset = (U.powerset.filter (fun S => e ∈ S)) ∪
      (U.powerset.filter (fun S => e ∉ S)) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (U.powerset.filter (fun S => e ∈ S))
      (U.powerset.filter (fun S => e ∉ S)) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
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

/-- If `P` represents `F` with weighted degree `≤ 6` under `w = (2^3, 1^{10})`, then every
Möbius coefficient `mobiusCoeff F U` with `wdeg13 U > 6` vanishes. -/
private lemma mobiusCoeff_eq_zero_of_wdeg13_gt6
    (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ)
    (hwdeg : ∀ m ∈ P.support,
      (∑ i : Fin 3, 2 * m ⟨i.val, by omega⟩) +
      (∑ j : Fin 10, m ⟨3 + j.val, by omega⟩) ≤ 6)
    (hrep : ∀ x : Fin 13 → Bool,
      MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    {U : Finset (Fin 13)} (hU : 6 < wdeg13 U) :
    mobiusCoeff F U = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero]
  have hmob_eval :
      (mobiusCoeff F U : ℝ) =
      ∑ m ∈ P.support, ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
        MvPolynomial.eval (fun i => boolToReal (indicator S i))
          (MvPolynomial.monomial m (P.coeff m)) := by
    unfold mobiusCoeff; push_cast
    have hstep :
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (boolToInt (F (indicator S)) : ℝ) =
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (indicator S i)) P := by
      apply Finset.sum_congr rfl; intro S _
      rw [← boolToReal_eq_cast, hrep]
    rw [hstep]
    have hexp : ∀ S ∈ U.powerset,
        (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (indicator S i)) P =
        ∑ m ∈ P.support, (-1 : ℝ) ^ (U.card - S.card) *
          MvPolynomial.eval (fun i => boolToReal (indicator S i))
            (MvPolynomial.monomial m (P.coeff m)) := by
      intro S _
      conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  rw [hmob_eval]
  apply Finset.sum_eq_zero; intro m hm
  let suppM : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => m i ≠ 0)
  have hsuppW : wdeg13 suppM ≤ 6 := by
    have hw := hwdeg m hm
    have hH_le : 2 * heavyCard13 suppM ≤ ∑ i : Fin 3, 2 * m ⟨i.val, by omega⟩ := by
      unfold heavyCard13
      have hcard_eq : (suppM.filter (fun i : Fin 13 => i.val < 3)).card =
          (Finset.univ.filter (fun i : Fin 3 => m ⟨i.val, by omega⟩ ≠ 0)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        · intro i₁ _ i₂ _ hEq; ext; exact congrArg (Fin.val : Fin 3 → ℕ) hEq
        · intro i hi
          refine ⟨⟨i.val, by omega⟩, ?_, by ext; rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, i.isLt⟩
      rw [hcard_eq]
      calc 2 * (Finset.univ.filter (fun i : Fin 3 => m ⟨i.val, by omega⟩ ≠ 0)).card
          = ∑ _ ∈ Finset.univ.filter (fun i : Fin 3 => m ⟨i.val, by omega⟩ ≠ 0), 2 := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => m ⟨i.val, by omega⟩ ≠ 0),
              2 * m ⟨i.val, by omega⟩ :=
            Finset.sum_le_sum (fun i hi => by
              have := Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2; omega)
        _ ≤ ∑ i : Fin 3, 2 * m ⟨i.val, by omega⟩ :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hL_le : lightCard13 suppM ≤ ∑ j : Fin 10, m ⟨3 + j.val, by omega⟩ := by
      unfold lightCard13
      have hcard_eq : (suppM.filter (fun i : Fin 13 => 3 ≤ i.val)).card =
          (Finset.univ.filter (fun j : Fin 10 => m ⟨3 + j.val, by omega⟩ ≠ 0)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val - 3, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have h2 := (Finset.mem_filter.mp hi).2
          have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 13) = i := by ext; dsimp; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hidx]⟩
        · intro i₁ hi₁ i₂ hi₂ hEq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val hEq; dsimp at hv; ext; omega
        · intro j hj
          refine ⟨⟨3 + j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by dsimp; omega⟩
      rw [hcard_eq]
      calc (Finset.univ.filter (fun j : Fin 10 => m ⟨3 + j.val, by omega⟩ ≠ 0)).card
          = ∑ _ ∈ Finset.univ.filter (fun j : Fin 10 => m ⟨3 + j.val, by omega⟩ ≠ 0), 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => m ⟨3 + j.val, by omega⟩ ≠ 0),
              m ⟨3 + j.val, by omega⟩ :=
            Finset.sum_le_sum (fun j hj => Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2)
        _ ≤ ∑ j : Fin 10, m ⟨3 + j.val, by omega⟩ :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    unfold wdeg13; omega
  have hne : (U \ suppM).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hH : heavyCard13 U ≤ heavyCard13 suppM :=
      Finset.card_le_card (Finset.filter_subset_filter _ hemp)
    have hL : lightCard13 U ≤ lightCard13 suppM :=
      Finset.card_le_card (Finset.filter_subset_filter _ hemp)
    unfold wdeg13 at hU hsuppW; omega
  obtain ⟨e, he⟩ := hne
  have heU : e ∈ U := (Finset.mem_sdiff.mp he).1
  have hem0 : m e = 0 := by
    have := (Finset.mem_sdiff.mp he).2
    simp only [suppM, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
  refine alt_sum_zero_13 U _ e heU (fun S _ => ?_)
  simp only [MvPolynomial.eval_monomial]; congr 1
  apply Finset.prod_congr rfl; intro i hi
  have hne_ie : i ≠ e := fun h => Finsupp.mem_support_iff.mp hi (h ▸ hem0)
  simp [indicator, Finset.mem_erase, hne_ie]

private lemma sum_mobiusCoeff_wdeg6 (F : BooleanFun 13)
    (hzero : ∀ U : Finset (Fin 13), 6 < wdeg13 U → mobiusCoeff F U = 0)
    (x : Fin 13 → Bool) :
    ∑ U ∈ subsetsW6, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U =
      boolToInt (F x) := by
  have hrep := representsPoly_mobius F x
  change MvPolynomial.eval (fun i => boolToReal (x i))
    (multilinearPoly (fun S => (mobiusCoeff F S : ℝ))) = boolToReal (F x) at hrep
  rw [eval_multilinearPoly, boolToReal_eq_cast] at hrep
  have hR : ((∑ U ∈ subsetsW6, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U : ℤ) : ℝ) =
      (boolToInt (F x) : ℝ) := by
    rw [← hrep]
    push_cast
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter (s := subsetsW6) (p := fun U => U ⊆ supportOf x)]
    have hsplit :
        ∑ U ∈ (supportOf x).powerset, (mobiusCoeff F U : ℝ) =
          ∑ U ∈ (supportOf x).powerset.filter (fun U => wdeg13 U ≤ 6), (mobiusCoeff F U : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro U hU hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      simp [hzero U (hnot hU)]
    rw [hsplit]
    apply Finset.sum_congr _ (fun U _ => by simp)
    ext U; simp [subsetsW6, Finset.mem_powerset, and_comm]
  exact Int.cast_injective hR

private lemma walsh_expansion_wdeg6 (F : BooleanFun 13)
    (hzero : ∀ U : Finset (Fin 13), 6 < wdeg13 U → mobiusCoeff F U = 0)
    (x : Fin 13 → Bool) :
    32 * hInt F x = ∑ T ∈ subsetsW6, zCoeff13 F T * walshSign T x := by
  have h1 : 32 * hInt F x = 32 - 64 * boolToInt (F x) := by unfold hInt; ring
  rw [h1, ← sum_mobiusCoeff_wdeg6 F hzero x, Finset.mul_sum]
  have h64 :
      ∑ U ∈ subsetsW6, 64 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U) =
      ∑ U ∈ subsetsW6,
        (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U *
          (∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * walshSign T x) := by
    apply Finset.sum_congr rfl; intro U hU
    have hwle : wdeg13 U ≤ 6 := (Finset.mem_filter.mp hU).2
    have hle : U.card ≤ 6 := by have := card_add_heavyCard_eq_wdeg U; omega
    rw [← prod_one_sub_walsh_eq_sum, prod_one_sub_walsh_eq_indicator]
    have hp : (2 : ℤ) ^ (6 - U.card) * (2 : ℤ) ^ U.card = 64 := by
      rw [← pow_add, Nat.sub_add_cancel hle]; norm_num
    calc 64 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U)
        = ((2 : ℤ) ^ (6 - U.card) * (2 : ℤ) ^ U.card) *
          ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U) := by rw [hp]
      _ = (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U *
          ((2 : ℤ) ^ U.card * if U ⊆ supportOf x then (1 : ℤ) else 0) := by ring
  rw [h64]
  have hswap :
      ∑ U ∈ subsetsW6,
        (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U *
          (∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * walshSign T x) =
      ∑ T ∈ subsetsW6,
        ((-1 : ℤ) ^ T.card *
          ∑ U ∈ subsetsW6.filter (fun U => T ⊆ U),
            (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U) * walshSign T x := by
    calc
      _ = ∑ U ∈ subsetsW6, ∑ T ∈ subsetsW6,
            if T ⊆ U then
              ((2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U) * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := by
        apply Finset.sum_congr rfl; intro U hU
        have hUle : wdeg13 U ≤ 6 := (Finset.mem_filter.mp hU).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext T; simp only [Finset.mem_powerset, Finset.mem_filter, subsetsW6, Finset.mem_univ, true_and]
        refine ⟨fun hTU => ⟨?_, hTU⟩, fun h => h.2⟩
        have hH : heavyCard13 T ≤ heavyCard13 U :=
          Finset.card_le_card (Finset.filter_subset_filter _ hTU)
        have hL : lightCard13 T ≤ lightCard13 U :=
          Finset.card_le_card (Finset.filter_subset_filter _ hTU)
        unfold wdeg13 at hUle ⊢; omega
      _ = ∑ T ∈ subsetsW6, ∑ U ∈ subsetsW6,
            if T ⊆ U then
              ((2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U) * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro T _
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro U _; ring
  rw [hswap]
  have hconst : (32 : ℤ) = ∑ T ∈ subsetsW6, (if T = ∅ then (32 : ℤ) else 0) * walshSign T x := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin 13))]
    · simp [walshSign_empty]
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [wdeg13, heavyCard13, lightCard13]⟩) h
  rw [hconst, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro T _; unfold zCoeff13; ring

private lemma parseval_wdeg6 (F : BooleanFun 13)
    (hzero : ∀ U : Finset (Fin 13), 6 < wdeg13 U → mobiusCoeff F U = 0) :
    ∑ T ∈ subsetsW6, (zCoeff13 F T) ^ 2 = 1024 := by
  have hsum : ∑ x : Fin 13 → Bool, (32 * hInt F x) ^ 2 = 8192 * 1024 := by
    have hpt : ∀ x : Fin 13 → Bool, (32 * hInt F x) ^ 2 = 1024 := by
      intro x; rw [mul_pow, hInt_sq]; norm_num
    simp [hpt]
  have hexp : ∑ x : Fin 13 → Bool, (32 * hInt F x) ^ 2 =
      8192 * ∑ T ∈ subsetsW6, (zCoeff13 F T) ^ 2 := by
    simp_rw [walsh_expansion_wdeg6 F hzero, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 :
        ∑ T ∈ subsetsW6, ∑ x : Fin 13 → Bool, ∑ T' ∈ subsetsW6,
          zCoeff13 F T * walshSign T x * (zCoeff13 F T' * walshSign T' x) =
        ∑ T ∈ subsetsW6, ∑ T' ∈ subsetsW6,
          zCoeff13 F T * zCoeff13 F T' * (∑ x : Fin 13 → Bool, walshSign T x * walshSign T' x) := by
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

/-! ### Part 2: Exact Bi-Graded Krawtchouk Sum Identity -/

/-- Exact character sum over a Hamming slice of weight `k` in `Fin m`:
`krawSum m a k = ∑_{r=0}^a (-1)^r * C(a, r) * C(m - a, k - r)`. -/
private def krawSum (m a k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (a + 1),
    if r ≤ k then (-1 : ℤ) ^ r * ((Nat.choose a r : ℤ) * (Nat.choose (m - a) (k - r) : ℤ)) else 0

private lemma sum_walshSign_hamming_slice {m : ℕ} (S : Finset (Fin m)) (k : ℕ) :
    (∑ x : Fin m → Bool, if (supportOf x).card = k then walshSign S x else 0) =
      krawSum m S.card k := by
  -- Biject `x : Fin m → Bool` with `X = supportOf x : Finset (Fin m)`
  have hbij :
      (∑ x : Fin m → Bool, if (supportOf x).card = k then walshSign S x else 0) =
      ∑ X ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (-1 : ℤ) ^ (S ∩ X).card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => supportOf x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq
      funext i
      have := Finset.ext_iff.mp hEq i
      simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro X hX
      rw [Finset.mem_powersetCard] at hX
      have hs : supportOf (fun i : Fin m => decide (i ∈ X)) = X := by ext i; simp [supportOf]
      exact ⟨fun i => decide (i ∈ X), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs, hX.2]⟩, hs⟩
    · intro x _
      unfold walshSign
      have hprod : (∏ i ∈ S, if x i then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (S ∩ supportOf x).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => x i = true)]
        have h1 : ∏ i ∈ S.filter (fun i => x i = true), (if x i then (-1 : ℤ) else 1) =
            (-1 : ℤ) ^ (S ∩ supportOf x).card := by
          have hfeq : S.filter (fun i => x i = true) = S ∩ supportOf x := by
            ext i; simp [supportOf]
          rw [hfeq]
          trans (∏ _ ∈ S ∩ supportOf x, (-1 : ℤ))
          · apply Finset.prod_congr rfl; intro i hi
            have : x i = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            simp [this]
          · simp
        have h2 : ∏ i ∈ S.filter (fun i => ¬ x i = true), (if x i then (-1 : ℤ) else 1) = 1 := by
          apply Finset.prod_eq_one; intro i hi
          have : x i ≠ true := (Finset.mem_filter.mp hi).2
          simp [this]
        rw [h1, h2, mul_one]
      exact hprod
  rw [hbij]
  -- Partition `powersetCard k` by `r = (S ∩ X).card ∈ range (S.card + 1)`
  have hpart :
      ∑ X ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (-1 : ℤ) ^ (S ∩ X).card =
      ∑ r ∈ Finset.range (S.card + 1),
        ∑ X ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun X => (S ∩ X).card = r),
          (-1 : ℤ) ^ r := by
    have hmap : ∀ X ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (S ∩ X).card ∈ Finset.range (S.card + 1) := by
      intro X _
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro X hX
    rw [(Finset.mem_filter.mp hX).2]
  rw [hpart]
  unfold krawSum
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hrk : r ≤ k
  · rw [if_pos hrk]
    have hcard :
        (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun X => (S ∩ X).card = r)).card =
        Nat.choose S.card r * Nat.choose (m - S.card) (k - r) := by
      have hprod_card :
          (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun X => (S ∩ X).card = r)).card =
          ((S.powersetCard r) ×ˢ ((Finset.univ \ S).powersetCard (k - r))).card := by
        refine Finset.card_bij (fun X _ => (S ∩ X, X \ S)) ?_ ?_ ?_
        · intro X hX
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hX
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          refine ⟨⟨Finset.inter_subset_left, hX.2⟩,
            ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ X) Finset.Subset.rfl, ?_⟩⟩
          have hu := Finset.card_inter_add_card_sdiff X S
          rw [Finset.inter_comm] at hu; dsimp only; omega
        · intro X₁ _ X₂ _ hEq
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          dsimp at h1 h2
          have hrec : ∀ X : Finset (Fin m), (S ∩ X) ∪ (X \ S) = X := fun X => by
            ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [← hrec X₁, ← hrec X₂, h1, h2]
        · intro p hp
          rcases p with ⟨A, B⟩
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
          have hdisjS : Disjoint S B := Finset.disjoint_of_subset_right hp.2.1 Finset.disjoint_sdiff
          have hdisjAB : Disjoint A B := Finset.disjoint_of_subset_left hp.1.1 hdisjS
          refine ⟨A ∪ B, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            refine ⟨by rw [Finset.card_union_of_disjoint hdisjAB, hp.1.2, hp.2.2]; omega, ?_⟩
            have hint : S ∩ (A ∪ B) = A := by
              rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hp.1.1,
                Finset.disjoint_iff_inter_eq_empty.mp hdisjS, Finset.union_empty]
            rw [hint, hp.1.2]
          · ext1
            · dsimp
              rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hp.1.1,
                Finset.disjoint_iff_inter_eq_empty.mp hdisjS, Finset.union_empty]
            · dsimp
              rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hp.1.1,
                Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hdisjS.symm]
      rw [hprod_card, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [hcard]; push_cast; ring
  · rw [if_neg hrk]
    have hemp : ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun X => (S ∩ X).card = r) = ∅ := by
      ext X; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hXk⟩, hSX⟩
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := X))
      omega
    rw [hemp, Finset.card_empty]; simp

/-- Factorize `Fin 13 → Bool` into `(Fin 3 → Bool) × (Fin 10 → Bool)` and compute the bi-graded
character sum over `(hwH = k, hwL = l)`. -/
private lemma sum_walshSign_bigraded (T : Finset (Fin 13)) (k l : ℕ) :
    (∑ x : Fin 13 → Bool,
      if heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l
      then walshSign T x else 0) =
    krawSum 3 (heavyCard13 T) k * krawSum 10 (lightCard13 T) l := by
  let splitVec : (Fin 13 → Bool) → (Fin 3 → Bool) × (Fin 10 → Bool) :=
    fun x => (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨3 + j.val, by omega⟩)
  let joinVec : (Fin 3 → Bool) × (Fin 10 → Bool) → (Fin 13 → Bool) :=
    fun p i => if h : i.val < 3 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 3, by omega⟩
  let TH : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 13) ∈ T)
  let TL : Finset (Fin 10) := Finset.univ.filter (fun j : Fin 10 => (⟨3 + j.val, by omega⟩ : Fin 13) ∈ T)
  have hTH_card : TH.card = heavyCard13 T := by
    unfold heavyCard13
    refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin 13)) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro i₁ _ i₂ _ hEq; ext; exact congrArg (Fin.val : Fin 13 → ℕ) hEq
    · intro i hi
      refine ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, ?_, by ext; rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩
  have hTL_card : TL.card = lightCard13 T := by
    unfold lightCard13
    refine Finset.card_bij (fun j _ => (⟨3 + j.val, by omega⟩ : Fin 13)) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by dsimp; omega⟩
    · intro j₁ _ j₂ _ hEq; have hv := congrArg Fin.val hEq; dsimp at hv; ext; omega
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val - 3, by omega⟩, ?_, by ext; dsimp; omega⟩
      have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 13) = i := by ext; dsimp; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hidx]; exact (Finset.mem_filter.mp hi).1⟩
  have hH_eq : ∀ x : Fin 13 → Bool, heavyCard13 (supportOf x) = (supportOf (splitVec x).1).card := by
    intro x; unfold heavyCard13
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩
    · intro i₁ _ i₂ _ hEq; ext; exact congrArg (Fin.val : Fin 3 → ℕ) hEq
    · intro i hi
      refine ⟨⟨i.val, by omega⟩, ?_, by ext; rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, i.isLt⟩
  have hL_eq : ∀ x : Fin 13 → Bool, lightCard13 (supportOf x) = (supportOf (splitVec x).2).card := by
    intro x; unfold lightCard13
    refine Finset.card_bij (fun i hi => ⟨i.val - 3, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 13) = i := by ext; dsimp; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [splitVec]; rw [hidx]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val hEq; dsimp at hv; ext; omega
    · intro j hj
      refine ⟨⟨3 + j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by dsimp; omega⟩
  have hwalsh_split : ∀ x : Fin 13 → Bool,
      walshSign T x = walshSign TH (splitVec x).1 * walshSign TL (splitVec x).2 := by
    intro x; unfold walshSign
    have hTpart : T = (T.filter (fun i : Fin 13 => i.val < 3)) ∪
        (T.filter (fun i : Fin 13 => 3 ≤ i.val)) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hi; by_cases h : i.val < 3 <;> [left; right] <;> exact ⟨hi, by omega⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hTdisj : Disjoint (T.filter (fun i : Fin 13 => i.val < 3))
        (T.filter (fun i : Fin 13 => 3 ≤ i.val)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [hTpart]
    rw [Finset.prod_union hTdisj]
    congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩
      · intro i₁ _ i₂ _ hEq; ext; exact congrArg (Fin.val : Fin 3 → ℕ) hEq
      · intro i hi
        refine ⟨⟨i.val, by omega⟩, ?_, by ext; rfl⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      · intro _ _; rfl
    · refine Finset.prod_bij (fun i hi => ⟨i.val - 3, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hge := (Finset.mem_filter.mp hi).2
        have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 13) = i := by ext; dsimp; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hidx]; exact (Finset.mem_filter.mp hi).1⟩
      · intro i₁ hi₁ i₂ hi₂ hEq
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val hEq; dsimp at hv; ext; omega
      · intro j hj
        refine ⟨⟨3 + j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by dsimp; omega⟩
      · intro i hi
        have hge := (Finset.mem_filter.mp hi).2
        have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 13) = i := by ext; dsimp; omega
        simp only [splitVec, hidx]
  have hbij :
      (∑ x : Fin 13 → Bool,
        if heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l
        then walshSign T x else 0) =
      ∑ p : (Fin 3 → Bool) × (Fin 10 → Bool),
        (if (supportOf p.1).card = k then walshSign TH p.1 else 0) *
        (if (supportOf p.2).card = l then walshSign TL p.2 else 0) := by
    refine Finset.sum_bij (fun x _ => splitVec x) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      funext i
      by_cases hi : i.val < 3
      · exact congrFun h1 ⟨i.val, hi⟩
      · have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 13) = i := by ext; dsimp; omega
        have := congrFun h2 ⟨i.val - 3, by omega⟩
        dsimp [splitVec] at this; rwa [hidx] at this
    · intro p _
      refine ⟨joinVec p, Finset.mem_univ _, ?_⟩
      ext1
      · funext i; simp [splitVec, joinVec, i.isLt]
      · funext j; simp only [splitVec, joinVec]
        have hnot : ¬ (3 + j.val < 3) := by omega
        rw [dif_neg hnot]
        exact congrArg p.2 (Fin.ext (by dsimp; omega))
    · intro x _
      rw [hH_eq x, hL_eq x, hwalsh_split x]
      split_ifs <;> simp_all
  rw [hbij, Fintype.sum_prod_type]
  dsimp only
  rw [← hTH_card, ← hTL_card, ← sum_walshSign_hamming_slice TH k, ← sum_walshSign_hamming_slice TL l,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]

/-! ### Part 3: Unconditional Pure-Integer Proof of `weighted_d6_no_2_3_1_10_poly` -/

/-- Active bi-graded dual `(k, l, W_{k,l})` triples (`M = 1296`) as a finite list (no `Nat` match splitter). -/
private def activeKL : List (ℕ × ℕ × ℤ) :=
  [(0, 0, 119313), (0, 1, -20412), (0, 2, 1918), (0, 8, 107), (0, 10, -5184),
   (1, 0, -54270), (1, 1, 5778), (1, 9, 216),
   (2, 0, 16308), (2, 3, -81), (2, 10, 1026),
   (3, 0, 243), (3, 2, -676), (3, 5, 135), (3, 8, -161)]

/-- Exact dual coefficient `∑_{(k,l,W)} W * K_a^{(3)}(k) * K_b^{(10)}(l)` for block `(a, b)`. -/
private def blockDualCoeff (a b : ℕ) : ℤ :=
  (activeKL.map (fun p => p.2.2 * krawSum 3 a p.1 * krawSum 10 b p.2.1)).sum

private lemma int_le_sq (u : ℤ) : u ≤ u ^ 2 := by
  rcases le_or_gt u 0 with h | h
  · nlinarith
  · have : 1 ≤ u := by omega
    nlinarith

private lemma neg_int_le_sq (u : ℤ) : -u ≤ u ^ 2 := by
  rcases lt_or_ge u 0 with h | h
  · have : u ≤ -1 := by omega
    nlinarith
  · nlinarith

/-- Exact integer verification of all 16 bi-graded Krawtchouk block coefficients (`M = 1296`). -/
private lemma blockDualCoeff_values :
    blockDualCoeff 0 0 = 37584 ∧
    blockDualCoeff 0 1 = 1296 ∧
    blockDualCoeff 0 2 = -1296 ∧
    blockDualCoeff 0 3 = -1296 ∧
    blockDualCoeff 0 4 = -1296 ∧
    blockDualCoeff 0 5 = 1296 ∧
    blockDualCoeff 0 6 = 1296 ∧
    blockDualCoeff 1 0 = 2592 ∧
    blockDualCoeff 1 1 = 2592 ∧
    blockDualCoeff 1 2 = -2592 ∧
    blockDualCoeff 1 3 = 1632 ∧
    blockDualCoeff 1 4 = 2592 ∧
    blockDualCoeff 2 0 = -15552 ∧
    blockDualCoeff 2 1 = -5184 ∧
    blockDualCoeff 2 2 = 5184 ∧
    blockDualCoeff 3 0 = 10368 := by
  unfold blockDualCoeff activeKL krawSum
  simp only [Nat.choose_eq_descFactorial_div_factorial, List.map, List.sum_cons, List.sum_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial, Nat.factorial]
  norm_num

/-- Standalone per-block Weighted Granular Parseval inequality (outside main theorem so `nlinarith`
has a tiny 4-variable context and runs instantaneously). -/
private lemma block_granular_ineq (a b : ℕ) (z u : ℤ) (ha_le : a ≤ 3) (hw : 2 * a + b ≤ 6)
    (hu : z = (2 : ℤ) ^ a * u) :
    blockDualCoeff a b * z ≤
      1296 * z ^ 2 + 1296 * (if a = 0 ∧ b = 0 then (210 : ℤ) else if a = 2 ∧ b = 0 then 32 else 0) := by
  have hbv := blockDualCoeff_values
  have ha_c : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha_c with rfl | rfl | rfl | rfl
  · have hb_c : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases hb_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hbv.1]; simp only [and_self, ↓reduceIte]
      rcases le_or_gt z 14 with h | h
      · nlinarith
      · have : 15 ≤ z := by omega
        nlinarith
    · rw [hbv.2.1]; simp only [Nat.one_ne_zero, and_false, ↓reduceIte, OfNat.zero_ne_ofNat, mul_zero, add_zero]
      linarith [int_le_sq z]
    · rw [hbv.2.2.1]; simp only [OfNat.ofNat_ne_zero, and_false, ↓reduceIte, OfNat.zero_ne_ofNat, mul_zero, add_zero]
      linarith [neg_int_le_sq z]
    · rw [hbv.2.2.2.1]; simp only [OfNat.ofNat_ne_zero, and_false, ↓reduceIte, OfNat.zero_ne_ofNat, mul_zero, add_zero]
      linarith [neg_int_le_sq z]
    · rw [hbv.2.2.2.2.1]; simp only [OfNat.ofNat_ne_zero, and_false, ↓reduceIte, OfNat.zero_ne_ofNat, mul_zero, add_zero]
      linarith [neg_int_le_sq z]
    · rw [hbv.2.2.2.2.2.1]; simp only [OfNat.ofNat_ne_zero, and_false, ↓reduceIte, OfNat.zero_ne_ofNat, mul_zero, add_zero]
      linarith [int_le_sq z]
    · rw [hbv.2.2.2.2.2.2.1]; simp only [OfNat.ofNat_ne_zero, and_false, ↓reduceIte, OfNat.zero_ne_ofNat, mul_zero, add_zero]
      linarith [int_le_sq z]
  · have hb_c : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases hb_c with rfl | rfl | rfl | rfl | rfl
    · rw [hbv.2.2.2.2.2.2.2.1, hu]; simp only [Nat.one_ne_zero, false_and, ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, pow_one]
      have := int_le_sq u; nlinarith
    · rw [hbv.2.2.2.2.2.2.2.2.1, hu]; simp only [Nat.one_ne_zero, false_and, ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, pow_one]
      have := int_le_sq u; nlinarith
    · rw [hbv.2.2.2.2.2.2.2.2.2.1, hu]; simp only [Nat.one_ne_zero, false_and, ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, pow_one]
      have := neg_int_le_sq u; nlinarith
    · rw [hbv.2.2.2.2.2.2.2.2.2.2.1, hu]; simp only [Nat.one_ne_zero, false_and, ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, pow_one]
      rcases le_or_gt u 0 with h | h
      · nlinarith [sq_nonneg u]
      · have : 1 ≤ u := by omega
        nlinarith
    · rw [hbv.2.2.2.2.2.2.2.2.2.2.2.1, hu]; simp only [Nat.one_ne_zero, false_and, ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, pow_one]
      have := int_le_sq u; nlinarith
  · have hb_c : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hb_c with rfl | rfl | rfl
    · rw [hbv.2.2.2.2.2.2.2.2.2.2.2.2.1, hu]; simp only [OfNat.ofNat_ne_zero, false_and, ↓reduceIte, and_self]
      rcases le_or_gt u (-2) with h | h
      · nlinarith
      · have : -1 ≤ u := by omega
        nlinarith
    · rw [hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.one_ne_zero, and_false, mul_zero, add_zero]
      have := neg_int_le_sq u; nlinarith
    · rw [hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, and_false, mul_zero, add_zero]
      have := int_le_sq u; nlinarith
  · have hb0 : b = 0 := by omega
    subst hb0
    rw [hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hu]; simp only [OfNat.ofNat_ne_zero, false_and, ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero]
    have := int_le_sq u; nlinarith

/-- Bi-graded Hamming-layer sum `Lsum F k l = ∑_{hwH x = k, hwL x = l} 32 * hInt F x`. -/
private def Lsum (F : BooleanFun 13) (k l : ℕ) : ℤ :=
  ∑ x : Fin 13 → Bool,
    if heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l
    then 32 * hInt F x else 0

private lemma bigraded_slice_card (k l : ℕ) :
    (Finset.univ.filter (fun x : Fin 13 → Bool =>
      heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l)).card =
    Nat.choose 3 k * Nat.choose 10 l := by
  have h1 := sum_walshSign_bigraded (∅ : Finset (Fin 13)) k l
  have hwalsh0 : ∀ x : Fin 13 → Bool, walshSign (∅ : Finset (Fin 13)) x = 1 := fun x => walshSign_empty x
  simp_rw [hwalsh0] at h1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have hH0 : heavyCard13 (∅ : Finset (Fin 13)) = 0 := by simp [heavyCard13]
  have hL0 : lightCard13 (∅ : Finset (Fin 13)) = 0 := by simp [lightCard13]
  rw [hH0, hL0] at h1
  have hk0 : ∀ m r : ℕ, krawSum m 0 r = (Nat.choose m r : ℤ) := by
    intro m r; unfold krawSum; simp [Nat.zero_le]
  rw [hk0, hk0] at h1
  exact_mod_cast h1

private lemma Lsum_bounds (F : BooleanFun 13) (k l : ℕ) :
    -(32 * (Nat.choose 3 k * Nat.choose 10 l : ℤ)) ≤ Lsum F k l ∧
    Lsum F k l ≤ 32 * (Nat.choose 3 k * Nat.choose 10 l : ℤ) := by
  unfold Lsum
  rw [← Finset.sum_filter]
  have hlo : ∑ _ ∈ Finset.univ.filter (fun x : Fin 13 → Bool =>
        heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l), (-32 : ℤ) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin 13 → Bool =>
        heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l), 32 * hInt F x := by
    apply Finset.sum_le_sum; intro x _
    unfold hInt boolToInt; cases F x <;> omega
  have hhi : ∑ x ∈ Finset.univ.filter (fun x : Fin 13 → Bool =>
        heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l), 32 * hInt F x ≤
      ∑ _ ∈ Finset.univ.filter (fun x : Fin 13 → Bool =>
        heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l), (32 : ℤ) := by
    apply Finset.sum_le_sum; intro x _
    unfold hInt boolToInt; cases F x <;> omega
  rw [Finset.sum_const, bigraded_slice_card, nsmul_eq_mul] at hlo hhi
  push_cast at hlo hhi
  constructor <;> linarith

private lemma Lsum_0_0 (F : BooleanFun 13) (hF0 : F (fun _ => false) = false) :
    Lsum F 0 0 = 32 := by
  unfold Lsum
  rw [Finset.sum_eq_single (fun _ : Fin 13 => false)]
  · have hs : supportOf (fun _ : Fin 13 => false) = ∅ := by ext i; simp [supportOf]
    rw [hs, show heavyCard13 ∅ = 0 by simp [heavyCard13],
      show lightCard13 ∅ = 0 by simp [lightCard13]]
    simp [hInt, boolToInt, hF0]
  · intro x _ hne
    rw [if_neg]; rintro ⟨hH, hL⟩
    have hc := heavyCard_add_lightCard (supportOf x)
    have h0 : (supportOf x).card = 0 := by omega
    apply hne; funext i
    by_contra hxi
    have htrue : x i = true := by cases hx : x i <;> simp_all
    have hpos : 0 < (supportOf x).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htrue⟩⟩
    omega
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma Lsum_1_0 (F : BooleanFun 13)
    (hF1 : ∀ i : Fin 13, F (fun j => decide (j = i)) = true) :
    Lsum F 1 0 = -96 := by
  unfold Lsum
  rw [← Finset.sum_filter]
  have hval : ∀ x ∈ Finset.univ.filter (fun x : Fin 13 → Bool =>
      heavyCard13 (supportOf x) = 1 ∧ lightCard13 (supportOf x) = 0), 32 * hInt F x = -32 := by
    intro x hx
    have hHL := (Finset.mem_filter.mp hx).2
    have hc := heavyCard_add_lightCard (supportOf x)
    have h1 : (supportOf x).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hxeq : x = fun j => decide (j = i) := by
      funext j
      have : j ∈ supportOf x ↔ j = i := by rw [hi]; simp
      simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases hxj : x j <;> simp_all
    rw [hxeq]; simp [hInt, boolToInt, hF1 i]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, bigraded_slice_card, nsmul_eq_mul]
  have : Nat.choose 3 1 * Nat.choose 10 0 = 3 := by decide
  rw [this]; norm_num

private lemma Lsum_0_1 (F : BooleanFun 13)
    (hF1 : ∀ i : Fin 13, F (fun j => decide (j = i)) = true) :
    Lsum F 0 1 = -320 := by
  unfold Lsum
  rw [← Finset.sum_filter]
  have hval : ∀ x ∈ Finset.univ.filter (fun x : Fin 13 → Bool =>
      heavyCard13 (supportOf x) = 0 ∧ lightCard13 (supportOf x) = 1), 32 * hInt F x = -32 := by
    intro x hx
    have hHL := (Finset.mem_filter.mp hx).2
    have hc := heavyCard_add_lightCard (supportOf x)
    have h1 : (supportOf x).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hxeq : x = fun j => decide (j = i) := by
      funext j
      have : j ∈ supportOf x ↔ j = i := by rw [hi]; simp
      simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases hxj : x j <;> simp_all
    rw [hxeq]; simp [hInt, boolToInt, hF1 i]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, bigraded_slice_card, nsmul_eq_mul]
  have : Nat.choose 3 0 * Nat.choose 10 1 = 10 := by decide
  rw [this]; norm_num

private lemma heavy_univ_card13 :
    (Finset.univ.filter (fun i : Fin 13 => i.val < 3)).card = 3 := by
  decide

private lemma choose_3_10_vals :
    Nat.choose 3 0 = 1 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 3 3 = 1 ∧
    Nat.choose 10 0 = 1 ∧ Nat.choose 10 1 = 10 ∧ Nat.choose 10 2 = 45 ∧ Nat.choose 10 3 = 120 ∧
    Nat.choose 10 5 = 252 ∧ Nat.choose 10 8 = 45 ∧ Nat.choose 10 9 = 10 ∧ Nat.choose 10 10 = 1 := by
  have h10_8 : Nat.choose 10 8 = Nat.choose 10 2 := by rw [← Nat.choose_symm (by omega : 8 ≤ 10)]
  have h10_9 : Nat.choose 10 9 = Nat.choose 10 1 := by rw [← Nat.choose_symm (by omega : 9 ≤ 10)]
  rw [h10_8, h10_9]
  simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  norm_num

private lemma phi_lb_arith (x00 x01 x02 x08 x010 x10 x11 x19 x20 x23 x210 x30 x32 x35 x38 : ℤ)
    (h00 : x00 = 32) (h10 : x10 = -96) (h01 : x01 = -320)
    (hb02 : -1440 ≤ x02 ∧ x02 ≤ 1440) (hb08 : -1440 ≤ x08 ∧ x08 ≤ 1440)
    (hb010 : -32 ≤ x010 ∧ x010 ≤ 32) (hb11 : -960 ≤ x11 ∧ x11 ≤ 960)
    (hb19 : -960 ≤ x19 ∧ x19 ≤ 960) (hb20 : -96 ≤ x20 ∧ x20 ≤ 96)
    (hb23 : -11520 ≤ x23 ∧ x23 ≤ 11520) (hb210 : -96 ≤ x210 ∧ x210 ≤ 96)
    (hb30 : -32 ≤ x30 ∧ x30 ≤ 32) (hb32 : -1440 ≤ x32 ∧ x32 ≤ 1440)
    (hb35 : -8064 ≤ x35 ∧ x35 ≤ 8064) (hb38 : -1440 ≤ x38 ∧ x38 ≤ 1440) :
    1824768 ≤
      119313 * x00 + (-20412 * x01 + (1918 * x02 + (107 * x08 + (-5184 * x010 +
      (-54270 * x10 + (5778 * x11 + (216 * x19 + (16308 * x20 + (-81 * x23 +
      (1026 * x210 + (243 * x30 + (-676 * x32 + (135 * x35 + (-161 * x38 + 0)))))))))))))) := by
  linarith

private lemma sum_constCost_13 :
    ∑ T ∈ subsetsW6,
      (if heavyCard13 T = 0 ∧ lightCard13 T = 0 then (210 : ℤ)
       else if heavyCard13 T = 2 ∧ lightCard13 T = 0 then 32
       else 0) = 306 := by
  have h00_set : subsetsW6.filter (fun T => heavyCard13 T = 0 ∧ lightCard13 T = 0) = {∅} := by
    ext T; simp only [subsetsW6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hH, hL⟩
      have hc := heavyCard_add_lightCard T
      exact Finset.card_eq_zero.mp (by omega)
    · rintro rfl; simp [wdeg13, heavyCard13, lightCard13]
  have h20_card : (subsetsW6.filter (fun T => heavyCard13 T = 2 ∧ lightCard13 T = 0)).card = 3 := by
    have hset : subsetsW6.filter (fun T => heavyCard13 T = 2 ∧ lightCard13 T = 0) =
        (Finset.univ.filter (fun i : Fin 13 => i.val < 3)).powersetCard 2 := by
      ext T
      simp only [subsetsW6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      constructor
      · rintro ⟨_, hH, hL⟩
        have hc := heavyCard_add_lightCard T
        refine ⟨?_, by omega⟩
        intro i hi
        by_contra hnot
        have hge : 3 ≤ i.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
        have hpos : 0 < lightCard13 T :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hge⟩⟩
        omega
      · rintro ⟨hsub, hc2⟩
        have hL0 : lightCard13 T = 0 := by
          apply Finset.card_eq_zero.mpr; ext i
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hi hge
          have := (Finset.mem_filter.mp (hsub hi)).2; omega
        have hH2 : heavyCard13 T = 2 := by have := heavyCard_add_lightCard T; omega
        exact ⟨by unfold wdeg13; omega, hH2, hL0⟩
    rw [hset, Finset.card_powersetCard, heavy_univ_card13]
    norm_num
  have hdecomp : ∀ T ∈ subsetsW6,
      (if heavyCard13 T = 0 ∧ lightCard13 T = 0 then (210 : ℤ)
       else if heavyCard13 T = 2 ∧ lightCard13 T = 0 then 32
       else 0) =
      (if heavyCard13 T = 0 ∧ lightCard13 T = 0 then (210 : ℤ) else 0) +
      (if heavyCard13 T = 2 ∧ lightCard13 T = 0 then (32 : ℤ) else 0) := by
    intro T _
    by_cases h1 : heavyCard13 T = 0 ∧ lightCard13 T = 0
    · have h2 : ¬ (heavyCard13 T = 2 ∧ lightCard13 T = 0) := by omega
      simp [h1, h2]
    · simp [h1]
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, h00_set, Finset.sum_singleton, Finset.sum_const, h20_card]
  norm_num

private def phiSum13 (F : BooleanFun 13) : ℤ :=
  (activeKL.map (fun p => p.2.2 * Lsum F p.1 p.2.1)).sum

private lemma phiSum13_lb (F : BooleanFun 13)
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 13, F (fun j => decide (j = i)) = true) :
    1824768 ≤ phiSum13 F := by
  have h00 := Lsum_0_0 F hF0
  have h10 := Lsum_1_0 F hF1
  have h01 := Lsum_0_1 F hF1
  have hb02 := Lsum_bounds F 0 2
  have hb08 := Lsum_bounds F 0 8
  have hb010 := Lsum_bounds F 0 10
  have hb11 := Lsum_bounds F 1 1
  have hb19 := Lsum_bounds F 1 9
  have hb20 := Lsum_bounds F 2 0
  have hb23 := Lsum_bounds F 2 3
  have hb210 := Lsum_bounds F 2 10
  have hb30 := Lsum_bounds F 3 0
  have hb32 := Lsum_bounds F 3 2
  have hb35 := Lsum_bounds F 3 5
  have hb38 := Lsum_bounds F 3 8
  have hch := choose_3_10_vals
  simp only [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1,
    hch.2.2.2.2.2.1, hch.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.1,
    hch.2.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.2.2] at hb02 hb08 hb010 hb11 hb19 hb20 hb23 hb210 hb30 hb32 hb35 hb38
  norm_num at hb02 hb08 hb010 hb11 hb19 hb20 hb23 hb210 hb30 hb32 hb35 hb38
  have hPhi_eq : phiSum13 F =
      119313 * Lsum F 0 0 + (-20412 * Lsum F 0 1 + (1918 * Lsum F 0 2 + (107 * Lsum F 0 8 +
      (-5184 * Lsum F 0 10 + (-54270 * Lsum F 1 0 + (5778 * Lsum F 1 1 + (216 * Lsum F 1 9 +
      (16308 * Lsum F 2 0 + (-81 * Lsum F 2 3 + (1026 * Lsum F 2 10 + (243 * Lsum F 3 0 +
      (-676 * Lsum F 3 2 + (135 * Lsum F 3 5 + (-161 * Lsum F 3 8 + 0)))))))))))))) := by
    unfold phiSum13 activeKL
    simp only [List.map, List.sum_cons, List.sum_nil]
  rw [hPhi_eq]
  exact phi_lb_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h00 h10 h01 hb02 hb08 hb010 hb11 hb19 hb20 hb23 hb210 hb30 hb32 hb35 hb38

private lemma phiSum13_eq_fourier (F : BooleanFun 13)
    (hzero : ∀ U : Finset (Fin 13), 6 < wdeg13 U → mobiusCoeff F U = 0) :
    phiSum13 F = ∑ T ∈ subsetsW6, blockDualCoeff (heavyCard13 T) (lightCard13 T) * zCoeff13 F T := by
  have hLsum_walsh : ∀ k l : ℕ,
      Lsum F k l = ∑ T ∈ subsetsW6,
        zCoeff13 F T * (krawSum 3 (heavyCard13 T) k * krawSum 10 (lightCard13 T) l) := by
    intro k l
    unfold Lsum
    calc ∑ x : Fin 13 → Bool,
          (if heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l then 32 * hInt F x else 0)
        = ∑ x : Fin 13 → Bool, ∑ T ∈ subsetsW6,
            zCoeff13 F T *
              (if heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l then walshSign T x else 0) := by
          apply Finset.sum_congr rfl; intro x _
          split_ifs
          · rw [walsh_expansion_wdeg6 F hzero x]
          · simp
      _ = ∑ T ∈ subsetsW6, zCoeff13 F T *
            (∑ x : Fin 13 → Bool,
              if heavyCard13 (supportOf x) = k ∧ lightCard13 (supportOf x) = l then walshSign T x else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro T _
          rw [Finset.mul_sum]
      _ = _ := by
          apply Finset.sum_congr rfl; intro T _
          rw [sum_walshSign_bigraded T k l]
  have hgen : ∀ L : List (ℕ × ℕ × ℤ),
      (L.map (fun p => p.2.2 * Lsum F p.1 p.2.1)).sum =
      ∑ T ∈ subsetsW6,
        (L.map (fun p => p.2.2 * krawSum 3 (heavyCard13 T) p.1 *
          krawSum 10 (lightCard13 T) p.2.1)).sum * zCoeff13 F T := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [hLsum_walsh hd.1 hd.2.1, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T _; ring
  exact hgen activeKL

private lemma phiSum13_ub (F : BooleanFun 13)
    (hzero : ∀ U : Finset (Fin 13), 6 < wdeg13 U → mobiusCoeff F U = 0) :
    phiSum13 F ≤ 1296 * 1024 + 1296 * 306 := by
  have hParseval := parseval_wdeg6 F hzero
  have hpt_ineq : ∀ T ∈ subsetsW6,
      blockDualCoeff (heavyCard13 T) (lightCard13 T) * zCoeff13 F T ≤
        1296 * (zCoeff13 F T) ^ 2 +
        1296 * (if heavyCard13 T = 0 ∧ lightCard13 T = 0 then (210 : ℤ)
                else if heavyCard13 T = 2 ∧ lightCard13 T = 0 then 32 else 0) := by
    intro T hT
    have hwT : wdeg13 T ≤ 6 := (Finset.mem_filter.mp hT).2
    obtain ⟨u, hu⟩ := weighted_fourier_granularity_d6 F hT
    have hHle : heavyCard13 T ≤ 3 := by
      have hsub : T.filter (fun i : Fin 13 => i.val < 3) ⊆ Finset.univ.filter (fun i : Fin 13 => i.val < 3) :=
        Finset.filter_subset_filter _ (Finset.subset_univ T)
      have := Finset.card_le_card hsub
      rw [heavy_univ_card13] at this
      exact this
    exact block_granular_ineq (heavyCard13 T) (lightCard13 T) (zCoeff13 F T) u hHle hwT hu
  rw [phiSum13_eq_fourier F hzero]
  calc ∑ T ∈ subsetsW6, blockDualCoeff (heavyCard13 T) (lightCard13 T) * zCoeff13 F T
      ≤ ∑ T ∈ subsetsW6, (1296 * (zCoeff13 F T) ^ 2 +
          1296 * (if heavyCard13 T = 0 ∧ lightCard13 T = 0 then (210 : ℤ)
                  else if heavyCard13 T = 2 ∧ lightCard13 T = 0 then 32 else 0)) :=
        Finset.sum_le_sum hpt_ineq
    _ = 1296 * (∑ T ∈ subsetsW6, (zCoeff13 F T) ^ 2) +
        1296 * (∑ T ∈ subsetsW6,
          (if heavyCard13 T = 0 ∧ lightCard13 T = 0 then (210 : ℤ)
           else if heavyCard13 T = 2 ∧ lightCard13 T = 0 then 32 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1296 * 1024 + 1296 * 306 := by rw [hParseval, sum_constCost_13]

/-- **Track B Unconditional Weighted Granular No-Go (`D = 6, w = (2^3, 1^{10})`)**:
No normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` admits a real
multivariate polynomial representation of weighted degree `≤ 6` under weights `(2^3, 1^{10})`. -/
theorem weighted_d6_no_2_3_1_10_poly_proof
    (F : BooleanFun 13)
    (P : MvPolynomial (Fin 13) ℝ)
    (hwdeg : ∀ m ∈ P.support,
      (∑ i : Fin 3, 2 * m ⟨i.val, by omega⟩) +
      (∑ j : Fin 10, m ⟨3 + j.val, by omega⟩) ≤ 6)
    (hrep : ∀ x : Fin 13 → Bool,
      MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 13, F (fun j => decide (j = i)) = true) : False := by
  have hzero : ∀ U : Finset (Fin 13), 6 < wdeg13 U → mobiusCoeff F U = 0 :=
    fun U hU => mobiusCoeff_eq_zero_of_wdeg13_gt6 F P hwdeg hrep hU
  have hlb := phiSum13_lb F hF0 hF1
  have hub := phiSum13_ub F hzero
  linarith

end DegreeSensitivity
