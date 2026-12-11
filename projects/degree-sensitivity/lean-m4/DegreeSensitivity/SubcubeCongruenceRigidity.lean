module

public import DegreeSensitivity.SupportExtensionAndD8Reduction

@[expose] public section

/-!
# Subcube Möbius–Krawtchouk Congruence Rigidity (Tier-11 `M4`)

Self-contained, solver-free, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:

1. **Universal Subcube Top-Evaluation Identity (`subcube_top_eval_mobius_layer_identity_raw`)**:
   For arbitrary `d < m` and any Boolean function `g : {0,1}^m → {0,1}` represented by a real
   polynomial of total degree `≤ d`:
     `g(1^m) = ∑_{k=0}^d (-1)^{d-k} * C(m - k - 1, d - k) * S_k(g)`.
   Proved via an elementary 10-line telescoping induction on the binomial identity
   `∑_{j=0}^r (-1)^{r-j} C(N - j - 1, r - j) C(N, j) = 1` (`r < N`).

2. **Universal Subcube Layer-`r` Identity (`subcube_layer_r_mobius_identity_raw`)**:
   For arbitrary `d < r ≤ m` and any `g : {0,1}^m → {0,1}` of degree `≤ d`:
     `S_r(g) = ∑_{k=0}^d (-1)^{d-k} * C(r - k - 1, d - k) * C(m - k, r - k) * S_k(g)`.

3. **Self-Dual `(14, 5)` Subcube Congruence Rigidity (`self_dual_deg5_dim14_subcube_congruences_raw`)**:
   Specializing to any coordinate subcube `J ⊆ Fin 14` of a normalized, origin-sensitive,
   pointwise self-dual degree-`≤ 5` Boolean function `f : {0,1}^14 → {0,1}`:
   - `|J| = 8`:  `S_5(J) ≡ 2 - e(J) - f(1_{J^c}) (mod 3)`
   - `|J| = 11`: `S_5(J) ≡ e(J) - f(1_{J^c}) (mod 3)`
   - `|J| = 13`: `S_4(J) + S_5(J) ≡ 0 (mod 3)`, `14 ∣ S_7(J)`, `S_8(J) ≡ 6 (mod 14)`, `S_9(J) ≡ 1 + 6 e(J) (mod 14)`
   - `m = 14`:   `S_5(f) ≡ 1 (mod 3)`
   - `|J| = 10`: `S_5(J) ≡ f(1_J) (mod 5)` and `5 ∣ S_6(J)`
   - `|J| = 12`: `7 ∣ S_6(J)`, `7 ∣ S_7(J)`, `S_8(J) ≡ 5 (mod 7)`, `S_9(J) ≡ 3 - e(J) (mod 7)`
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: Elementary Telescoping Binomial Identity -/

/-- Exact integer layer count `S_k(g) = |{y : {0,1}^m | |y| = k ∧ g(y) = true}|`. -/
def sliceS {m : ℕ} (g : BooleanFun m) (k : ℕ) : ℤ :=
  ((Finset.univ.filter (fun y : Fin m → Bool => (supportOf y).card = k ∧ g y = true)).card : ℤ)

/-- Sum of degree-`a` Möbius coefficients of `g : {0,1}^m → {0,1}`. -/
def sliceM {m : ℕ} (g : BooleanFun m) (a : ℕ) : ℤ :=
  ∑ U ∈ Finset.powersetCard a (Finset.univ : Finset (Fin m)), mobiusCoeff g U

private lemma choose_mul_choose_eq_choose_mul_choose (N r j : ℕ) (hjr : j ≤ r) (hrN : r ≤ N) :
    Nat.choose (N - j) (r - j) * Nat.choose N j = Nat.choose N r * Nat.choose r j := by
  have h1 := Nat.choose_mul (n := N) (k := r) (s := j) hjr
  linarith [h1, mul_comm (Nat.choose (N - j) (r - j)) (Nat.choose N j)]

private lemma alt_sum_choose_zero_clean (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) = 0 := by
  have h0 : ((1 : ℤ) + (-1 : ℤ)) ^ r = 0 := by
    have : (1 : ℤ) + (-1 : ℤ) = 0 := by ring
    rw [this]; exact zero_pow (by omega)
  rw [add_pow] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, one_mul]

/-- Core telescoping identity: for all `r < N`,
`∑_{j=0}^r (-1)^{r-j} C(N - j - 1, r - j) C(N, j) = 1`. -/
private lemma telescoping_mobius_binom_sum :
    ∀ r N : ℕ, r < N →
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - j) * (Nat.choose (N - j - 1) (r - j) : ℤ) * (Nat.choose N j : ℤ) = 1 := by
  intro r
  induction r with
  | zero =>
    intro N _
    simp
  | succ r ih =>
    intro N hrN
    have hrN' : r < N := by omega
    have hsplit :
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j - 1) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) =
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ)) +
        (∑ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r - j) * (Nat.choose (N - j - 1) (r - j) : ℤ) * (Nat.choose N j : ℤ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := r + 1)]
      have hlast :
          (-1 : ℤ) ^ (r + 1 - (r + 1)) * (Nat.choose (N - (r + 1) - 1) (r + 1 - (r + 1)) : ℤ) *
            (Nat.choose N (r + 1) : ℤ) =
          (-1 : ℤ) ^ (r + 1 - (r + 1)) * (Nat.choose (N - (r + 1)) (r + 1 - (r + 1)) : ℤ) *
            (Nat.choose N (r + 1) : ℤ) := by
        simp
      rw [hlast]
      have hbody :
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j - 1) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) =
          ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) +
             (-1 : ℤ) ^ (r - j) * (Nat.choose (N - j - 1) (r - j) : ℤ) * (Nat.choose N j : ℤ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hNj_pos : 1 ≤ N - j := by omega
        have hpas : Nat.choose (N - j) (r + 1 - j) =
            Nat.choose (N - j - 1) (r - j) + Nat.choose (N - j - 1) (r + 1 - j) := by
          have h1 : N - j = (N - j - 1) + 1 := by omega
          have h2 : r + 1 - j = (r - j) + 1 := by omega
          conv_lhs => rw [h1, h2, Nat.choose_succ_succ]
          rw [h2]
        have hpas_z : (Nat.choose (N - j - 1) (r + 1 - j) : ℤ) =
            (Nat.choose (N - j) (r + 1 - j) : ℤ) - (Nat.choose (N - j - 1) (r - j) : ℤ) := by
          have := congrArg (Int.ofNat) hpas; push_cast at this; linarith
        have hpow : (-1 : ℤ) ^ (r + 1 - j) = -((-1 : ℤ) ^ (r - j)) := by
          have h2 : r + 1 - j = (r - j) + 1 := by omega
          rw [h2, pow_succ]; ring
        rw [hpas_z]
        calc (-1 : ℤ) ^ (r + 1 - j) *
              ((Nat.choose (N - j) (r + 1 - j) : ℤ) - (Nat.choose (N - j - 1) (r - j) : ℤ)) *
              (Nat.choose N j : ℤ)
            = (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) -
              (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j - 1) (r - j) : ℤ) * (Nat.choose N j : ℤ) := by ring
          _ = (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) +
              (-1 : ℤ) ^ (r - j) * (Nat.choose (N - j - 1) (r - j) : ℤ) * (Nat.choose N j : ℤ) := by
                rw [hpow]; ring
      rw [hbody, Finset.sum_add_distrib]; ring
    rw [hsplit, ih N hrN']
    have hfirst_zero :
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) = 0 := by
      have hrew :
          ∑ j ∈ Finset.range (r + 2),
            (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) =
          (Nat.choose N (r + 1) : ℤ) *
            ∑ j ∈ Finset.range (r + 2), (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (r + 1) j : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjr : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hm := choose_mul_choose_eq_choose_mul_choose N (r + 1) j hjr (by omega)
        have hmz : (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ) =
            (Nat.choose N (r + 1) : ℤ) * (Nat.choose (r + 1) j : ℤ) := by exact_mod_cast hm
        calc (-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ)
            = (-1 : ℤ) ^ (r + 1 - j) * ((Nat.choose (N - j) (r + 1 - j) : ℤ) * (Nat.choose N j : ℤ)) := by ring
          _ = (-1 : ℤ) ^ (r + 1 - j) * ((Nat.choose N (r + 1) : ℤ) * (Nat.choose (r + 1) j : ℤ)) := by rw [hmz]
          _ = (Nat.choose N (r + 1) : ℤ) * ((-1 : ℤ) ^ (r + 1 - j) * (Nat.choose (r + 1) j : ℤ)) := by ring
      rw [hrew, alt_sum_choose_zero_clean (r + 1) (by omega), mul_zero]
    rw [hfirst_zero, zero_add]

/-! ### Part 2: General `m`-Cube Möbius Layer Decomposition & Universal Identities -/

lemma mobiusCoeff_eq_zero_of_totalDeg_gt {m d : ℕ} (g : BooleanFun m) (P : MvPolynomial (Fin m) ℝ)
    (hdegP : ∀ mon ∈ P.support, (∑ i : Fin m, mon i) ≤ d)
    (hrepP : ∀ y : Fin m → Bool, MvPolynomial.eval (fun i => boolToReal (y i)) P = boolToReal (g y))
    {U : Finset (Fin m)} (hU : d < U.card) :
    mobiusCoeff g U = 0 := by
  have hwdeg : ∀ mon ∈ P.support, (∑ i : Fin m, (1 : ℕ) * mon i) ≤ d := by
    intro mon hmon; simp only [one_mul]; exact hdegP mon hmon
  have hU' : d < ∑ _i ∈ U, (1 : ℕ) := by simp [hU]
  exact mobiusCoeff_eq_zero_of_wdeg_gt (fun _ => 1) g P hwdeg hrepP hU'

lemma sliceS_eq_sum_sliceM {m d : ℕ} (g : BooleanFun m)
    (hdeg : ∀ U : Finset (Fin m), d < U.card → mobiusCoeff g U = 0) (k : ℕ) :
    sliceS g k = ∑ a ∈ Finset.range (d + 1),
      (if a ≤ k then (Nat.choose (m - a) (k - a) : ℤ) else 0) * sliceM g a := by
  classical
  have hS : sliceS g k =
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => (supportOf y).card = k), boolToInt (g y) := by
    unfold sliceS
    have h1 : ∀ y : Fin m → Bool, boolToInt (g y) = if g y = true then (1 : ℤ) else 0 := by
      intro y; cases g y <;> rfl
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmob : ∀ y : Fin m → Bool,
      boolToInt (g y) = ∑ U ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun U => U.card ≤ d),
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
      have hgt : d < U.card := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      rw [hdeg U hgt]; simp
  rw [hS]; simp_rw [hmob]; rw [Finset.sum_comm]
  have hcnt : ∀ U : Finset (Fin m),
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => (supportOf y).card = k),
        (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff g U =
      (if U.card ≤ k then (Nat.choose (m - U.card) (k - U.card) : ℤ) else 0) * mobiusCoeff g U := by
    intro U; rw [← Finset.sum_mul]; congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    by_cases hUk : U.card ≤ k
    · rw [if_pos hUk]
      have hbij :
          (Finset.univ.filter (fun y : Fin m → Bool => (supportOf y).card = k ∧ U ⊆ supportOf y)).card =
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
      have hemp : Finset.univ.filter (fun y : Fin m → Bool => (supportOf y).card = k ∧ U ⊆ supportOf y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro y _ ⟨hyk, hUy⟩; have := Finset.card_le_card hUy; omega
      rw [hemp]; simp
  simp_rw [hcnt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))]
  · apply Finset.sum_congr rfl; intro a ha
    have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hflt : ((Finset.univ : Finset (Finset (Fin m))).filter (fun U => U.card ≤ d)).filter
        (fun U => U.card = a) = Finset.powersetCard a Finset.univ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    rw [hflt]; unfold sliceM; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro U hU; rw [(Finset.mem_powersetCard.mp hU).2]
  · intro U hU; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hU).2; omega

/-- **Universal Subcube Layer-`r` Möbius–Krawtchouk Identity (`d < r ≤ m`)**:
For any `g : {0,1}^m → {0,1}` represented by a real polynomial of total degree `≤ d`,
and any layer `r` with `d < r ≤ m`:
`S_r(g) = ∑_{k=0}^d (-1)^{d-k} * C(r - k - 1, d - k) * C(m - k, r - k) * S_k(g)`. -/
theorem subcube_layer_r_mobius_identity_raw {m d r : ℕ} (hdr : d < r) (hrm : r ≤ m)
    (g : BooleanFun m) (P : MvPolynomial (Fin m) ℝ)
    (hdegP : ∀ mon ∈ P.support, (∑ i : Fin m, mon i) ≤ d)
    (hrepP : ∀ y : Fin m → Bool, MvPolynomial.eval (fun i => boolToReal (y i)) P = boolToReal (g y)) :
    sliceS g r =
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - k) * (Nat.choose (r - k - 1) (d - k) : ℤ) *
          (Nat.choose (m - k) (r - k) : ℤ) * sliceS g k := by
  have hdeg : ∀ U : Finset (Fin m), d < U.card → mobiusCoeff g U = 0 :=
    fun U hU => mobiusCoeff_eq_zero_of_totalDeg_gt g P hdegP hrepP hU
  rw [sliceS_eq_sum_sliceM g hdeg r]
  simp_rw [sliceS_eq_sum_sliceM g hdeg]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have har : a ≤ r := by omega
  rw [if_pos har]
  have hfactor :
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - k) * (Nat.choose (r - k - 1) (d - k) : ℤ) *
          (Nat.choose (m - k) (r - k) : ℤ) *
          ((if a ≤ k then (Nat.choose (m - a) (k - a) : ℤ) else 0) * sliceM g a) =
      (∑ k ∈ Finset.range (d + 1),
        if a ≤ k then
          (-1 : ℤ) ^ (d - k) * (Nat.choose (r - k - 1) (d - k) : ℤ) *
            (Nat.choose (m - k) (r - k) : ℤ) * (Nat.choose (m - a) (k - a) : ℤ)
        else 0) * sliceM g a := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _; split_ifs <;> ring
  rw [hfactor]
  congr 1
  -- Reindex `k = a + j` for `j ∈ range (d - a + 1)`
  have hreindex :
      ∑ k ∈ Finset.range (d + 1),
        (if a ≤ k then
          (-1 : ℤ) ^ (d - k) * (Nat.choose (r - k - 1) (d - k) : ℤ) *
            (Nat.choose (m - k) (r - k) : ℤ) * (Nat.choose (m - a) (k - a) : ℤ)
        else 0) =
      ∑ j ∈ Finset.range (d - a + 1),
        (-1 : ℤ) ^ ((d - a) - j) * (Nat.choose ((r - a) - j - 1) ((d - a) - j) : ℤ) *
          ((Nat.choose (m - a) (r - a) : ℤ) * (Nat.choose (r - a) j : ℤ)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ hEq
      have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨a + j, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hka : a ≤ k := hk.2
      have hkd : k ≤ d := by omega
      have h1 : d - k = (d - a) - (k - a) := by omega
      have h2 : r - k - 1 = (r - a) - (k - a) - 1 := by omega
      have h3 : m - k = (m - a) - (k - a) := by omega
      have h4 : r - k = (r - a) - (k - a) := by omega
      rw [h1, h2, h3, h4]
      have hbin := choose_mul_choose_eq_choose_mul_choose (m - a) (r - a) (k - a) (by omega) (by omega)
      have hbin_z :
          (Nat.choose ((m - a) - (k - a)) ((r - a) - (k - a)) : ℤ) * (Nat.choose (m - a) (k - a) : ℤ) =
          (Nat.choose (m - a) (r - a) : ℤ) * (Nat.choose (r - a) (k - a) : ℤ) := by exact_mod_cast hbin
      calc (-1 : ℤ) ^ ((d - a) - (k - a)) * (Nat.choose ((r - a) - (k - a) - 1) ((d - a) - (k - a)) : ℤ) *
            (Nat.choose ((m - a) - (k - a)) ((r - a) - (k - a)) : ℤ) * (Nat.choose (m - a) (k - a) : ℤ)
          = (-1 : ℤ) ^ ((d - a) - (k - a)) * (Nat.choose ((r - a) - (k - a) - 1) ((d - a) - (k - a)) : ℤ) *
            ((Nat.choose ((m - a) - (k - a)) ((r - a) - (k - a)) : ℤ) * (Nat.choose (m - a) (k - a) : ℤ)) := by ring
        _ = _ := by rw [hbin_z]
  rw [hreindex]
  have hpull :
      ∑ j ∈ Finset.range (d - a + 1),
        (-1 : ℤ) ^ ((d - a) - j) * (Nat.choose ((r - a) - j - 1) ((d - a) - j) : ℤ) *
          ((Nat.choose (m - a) (r - a) : ℤ) * (Nat.choose (r - a) j : ℤ)) =
      (Nat.choose (m - a) (r - a) : ℤ) *
        ∑ j ∈ Finset.range (d - a + 1),
          (-1 : ℤ) ^ ((d - a) - j) * (Nat.choose ((r - a) - j - 1) ((d - a) - j) : ℤ) *
            (Nat.choose (r - a) j : ℤ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hpull, telescoping_mobius_binom_sum (d - a) (r - a) (by omega), mul_one]

/-- **Universal Subcube Top-Evaluation Identity (`d < m`)**:
For any `g : {0,1}^m → {0,1}` represented by a real polynomial of total degree `≤ d` (`d < m`):
`g(1^m) = ∑_{k=0}^d (-1)^{d-k} * C(m - k - 1, d - k) * S_k(g)`. -/
theorem subcube_top_eval_mobius_layer_identity_raw {m d : ℕ} (hdm : d < m)
    (g : BooleanFun m) (P : MvPolynomial (Fin m) ℝ)
    (hdegP : ∀ mon ∈ P.support, (∑ i : Fin m, mon i) ≤ d)
    (hrepP : ∀ y : Fin m → Bool, MvPolynomial.eval (fun i => boolToReal (y i)) P = boolToReal (g y)) :
    (boolToInt (g (fun _ => true)) : ℤ) =
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - k) * (Nat.choose (m - k - 1) (d - k) : ℤ) * sliceS g k := by
  have htop : sliceS g m = boolToInt (g (fun _ => true)) := by
    unfold sliceS
    have hflt : Finset.univ.filter (fun y : Fin m → Bool => (supportOf y).card = m ∧ g y = true) =
        if g (fun _ => true) = true then {fun _ => true} else ∅ := by
      ext y
      by_cases hgt : g (fun _ => true) = true
      · rw [if_pos hgt]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hycard, _⟩
          have hsupp : supportOf y = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [hycard, Fintype.card_fin])
          funext i
          have : i ∈ supportOf y := by rw [hsupp]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp this).2
        · rintro rfl
          have hsupp : supportOf (fun _ : Fin m => true) = Finset.univ := by ext i; simp [supportOf]
          exact ⟨by rw [hsupp, Finset.card_univ, Fintype.card_fin], hgt⟩
      · rw [if_neg hgt]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hycard, hgy⟩
        have hsupp : supportOf y = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hycard, Fintype.card_fin])
        have hy_all : y = fun _ => true := by
          funext i
          have : i ∈ supportOf y := by rw [hsupp]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp this).2
        rw [hy_all] at hgy; exact hgt hgy
    rw [hflt]
    cases hgt : g (fun _ => true) <;> simp [boolToInt]
  rw [← htop, subcube_layer_r_mobius_identity_raw hdm (le_refl m) g P hdegP hrepP]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  rw [Nat.choose_self (m - k)]; push_cast; ring

/-! ### Part 3: Subcube Restriction of `f : BooleanFun 14` to Any Coordinate Subset `J` -/

/-- Layer-`k` true count of `f : BooleanFun 14` restricted to the coordinate subcube `J`. -/
def subcubeS (f : BooleanFun 14) (J : Finset (Fin 14)) (k : ℕ) : ℤ :=
  ((Finset.univ.filter (fun x : Fin 14 → Bool =>
      supportOf x ⊆ J ∧ (supportOf x).card = k ∧ f x = true)).card : ℤ)

/-- Number of defect edges (`f(e_i + e_j) = false`) of `f` contained inside `J`. -/
def subcubeDefectEdges (f : BooleanFun 14) (J : Finset (Fin 14)) : ℤ :=
  ((Finset.univ.filter (fun x : Fin 14 → Bool =>
      supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = false)).card : ℤ)

/-- Restrict `f : BooleanFun 14` to a coordinate subset `J` of cardinality `m` via an
explicit embedding `ι : Fin m ↪ Fin 14` with image `J`. -/
private noncomputable def restrictToSubcube {m : ℕ} (f : BooleanFun 14) (ι : Fin m ↪ Fin 14) : BooleanFun m :=
  fun y => f (fun j => if h : ∃ i : Fin m, ι i = j then y (Classical.choose h) else false)

private lemma restrictToSubcube_eval_indicator {m : ℕ} (f : BooleanFun 14) (ι : Fin m ↪ Fin 14)
    (y : Fin m → Bool) :
    restrictToSubcube f ι y = f (indicator ((supportOf y).map ι)) := by
  unfold restrictToSubcube
  congr 1; funext j
  by_cases h : ∃ i : Fin m, ι i = j
  · rw [dif_pos h]
    set i₀ := Classical.choose h
    have hi₀ : ι i₀ = j := Classical.choose_spec h
    simp only [indicator, Finset.mem_map, supportOf, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hy : y i₀
    · symm; rw [decide_eq_false_iff_not]
      rintro ⟨i, hi, hEq⟩
      have : i = i₀ := ι.injective (hEq.trans hi₀.symm)
      subst this; rw [hy] at hi; exact Bool.false_ne_true hi
    · symm; rw [decide_eq_true_eq]
      exact ⟨i₀, hy, hi₀⟩
  · rw [dif_neg h]
    symm; simp only [indicator, decide_eq_false_iff_not, Finset.mem_map]
    rintro ⟨i, _, hEq⟩; exact h ⟨i, hEq⟩

private lemma restrictToSubcube_poly_deg {m d : ℕ} (f : BooleanFun 14) (ι : Fin m ↪ Fin 14)
    (P : MvPolynomial (Fin 14) ℝ)
    (hdegP : ∀ mon ∈ P.support, (∑ j : Fin 14, mon j) ≤ d)
    (hrepP : ∀ x : Fin 14 → Bool, MvPolynomial.eval (fun j => boolToReal (x j)) P = boolToReal (f x)) :
    ∃ Q : MvPolynomial (Fin m) ℝ,
      (∀ mon ∈ Q.support, (∑ i : Fin m, mon i) ≤ d) ∧
      (∀ y : Fin m → Bool,
        MvPolynomial.eval (fun i => boolToReal (y i)) Q = boolToReal (restrictToSubcube f ι y)) := by
  classical
  let φ : Fin 14 → MvPolynomial (Fin m) ℝ := fun j =>
    if h : ∃ i : Fin m, ι i = j then MvPolynomial.X (Classical.choose h) else 0
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.bind₁ φ P
  refine ⟨Q, ?_, ?_⟩
  · intro mon hmon
    have hmon_mem : mon ∈ (P.support.biUnion (fun m₀ =>
        (MvPolynomial.C (P.coeff m₀) * ∏ j ∈ m₀.support, (φ j) ^ (m₀ j)).support)) := by
      have hQeq : Q = ∑ m₀ ∈ P.support, MvPolynomial.C (P.coeff m₀) *
          ∏ j ∈ m₀.support, (φ j) ^ (m₀ j) := by
        change MvPolynomial.bind₁ φ P = _
        conv_lhs => rw [P.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro m₀ _
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
        congr 1; apply Finset.prod_congr rfl; intro j _
        rw [map_pow, MvPolynomial.bind₁_X_right]
      rw [hQeq] at hmon
      exact Finset.mem_biUnion.mpr (by
        have := MvPolynomial.support_sum (s := P.support) (f := fun m₀ =>
          MvPolynomial.C (P.coeff m₀) * ∏ j ∈ m₀.support, (φ j) ^ (m₀ j)) hmon
        exact Finset.mem_biUnion.mp this)
    rcases Finset.mem_biUnion.mp hmon_mem with ⟨m₀, hm₀, hmon_m₀⟩
    have hle_deg : (∑ i : Fin m, mon i) ≤
        (MvPolynomial.C (P.coeff m₀) * ∏ j ∈ m₀.support, (φ j) ^ (m₀ j)).totalDegree := by
      have h1 : (∑ i : Fin m, mon i) = mon.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype]; intro; rfl
      rw [h1]; exact MvPolynomial.le_totalDegree hmon_m₀
    have htd : (MvPolynomial.C (P.coeff m₀) * ∏ j ∈ m₀.support, (φ j) ^ (m₀ j)).totalDegree ≤
        ∑ j : Fin 14, m₀ j := by
      calc (MvPolynomial.C (P.coeff m₀) * ∏ j ∈ m₀.support, (φ j) ^ (m₀ j)).totalDegree
          ≤ (MvPolynomial.C (P.coeff m₀)).totalDegree +
            (∏ j ∈ m₀.support, (φ j) ^ (m₀ j)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = (∏ j ∈ m₀.support, (φ j) ^ (m₀ j)).totalDegree := by simp
        _ ≤ ∑ j ∈ m₀.support, ((φ j) ^ (m₀ j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ j ∈ m₀.support, m₀ j * (φ j).totalDegree := by
            apply Finset.sum_le_sum; intro j _; exact MvPolynomial.totalDegree_pow _ _
        _ ≤ ∑ j ∈ m₀.support, m₀ j := by
            apply Finset.sum_le_sum; intro j _
            have hφ1 : (φ j).totalDegree ≤ 1 := by
              dsimp only [φ]; split_ifs
              · rw [MvPolynomial.totalDegree_X]
              · simp
            calc m₀ j * (φ j).totalDegree ≤ m₀ j * 1 := Nat.mul_le_mul_left _ hφ1
              _ = m₀ j := mul_one _
        _ ≤ ∑ j : Fin 14, m₀ j := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    exact le_trans hle_deg (le_trans htd (hdegP m₀ hm₀))
  · intro y
    dsimp only [Q]
    rw [eval_bind1_d8]
    have hfun : (fun j : Fin 14 => MvPolynomial.eval (fun i => boolToReal (y i)) (φ j)) =
        (fun j : Fin 14 => boolToReal
          (if h : ∃ i : Fin m, ι i = j then y (Classical.choose h) else false)) := by
      funext j; dsimp only [φ]
      split_ifs with h
      · simp
      · simp [boolToReal]
    rw [hfun]
    exact hrepP _

private lemma sliceS_restrictToSubcube {m : ℕ} (f : BooleanFun 14) (J : Finset (Fin 14))
    (ι : Fin m ↪ Fin 14) (himg : Finset.univ.map ι = J) (k : ℕ) :
    sliceS (restrictToSubcube f ι) k = subcubeS f J k := by
  unfold sliceS subcubeS
  congr 1
  refine Finset.card_bij (fun y _ => indicator ((supportOf y).map ι)) ?_ ?_ ?_
  · intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hyk, hgy⟩
    rw [restrictToSubcube_eval_indicator] at hgy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, hgy⟩
    · rw [supportOf_indicator, ← himg]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · rw [supportOf_indicator, Finset.card_map, hyk]
  · intro y₁ _ y₂ _ hEq
    have hs : (supportOf y₁).map ι = (supportOf y₂).map ι := by
      have := congrArg supportOf hEq; simpa only [supportOf_indicator] using this
    have hs' : supportOf y₁ = supportOf y₂ := by
      ext i
      have : ι i ∈ (supportOf y₁).map ι ↔ ι i ∈ (supportOf y₂).map ι := by rw [hs]
      simpa only [Finset.mem_map, ι.injective.eq_iff, exists_eq_right] using this
    rw [← indicator_supportOf y₁, ← indicator_supportOf y₂, hs']
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxsub, hxk, hfx⟩
    let S : Finset (Fin m) := Finset.univ.filter (fun i => ι i ∈ supportOf x)
    have hmapS : S.map ι = supportOf x := by
      ext j
      simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj
        have hjJ : j ∈ Finset.univ.map ι := by rw [himg]; exact hxsub hj
        rcases Finset.mem_map.mp hjJ with ⟨i, _, rfl⟩
        exact ⟨i, hj, rfl⟩
    refine ⟨indicator S, ?_, ?_⟩
    · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [supportOf_indicator]
        have : S.card = (S.map ι).card := (Finset.card_map ι).symm
        rw [this, hmapS, hxk]
      · rw [restrictToSubcube_eval_indicator, supportOf_indicator, hmapS, indicator_supportOf]; exact hfx
    · rw [supportOf_indicator, hmapS, indicator_supportOf]

private lemma restrictToSubcube_top {m : ℕ} (f : BooleanFun 14) (J : Finset (Fin 14))
    (ι : Fin m ↪ Fin 14) (himg : Finset.univ.map ι = J) :
    restrictToSubcube f ι (fun _ => true) = f (indicator J) := by
  rw [restrictToSubcube_eval_indicator]
  have htop : supportOf (fun _ : Fin m => true) = Finset.univ := by ext i; simp [supportOf]
  rw [htop, himg]

private lemma subcube_base_counts_clean (f : BooleanFun 14)
    (hf0 : f (fun _ => false) = false)
    (hf1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (J : Finset (Fin 14)) :
    subcubeS f J 0 = 0 ∧
    subcubeS f J 1 = (J.card : ℤ) ∧
    subcubeS f J 2 = (Nat.choose J.card 2 : ℤ) - subcubeDefectEdges f J := by
  refine ⟨?_, ?_, ?_⟩
  · unfold subcubeS
    have hemp : Finset.univ.filter (fun x : Fin 14 → Bool =>
        supportOf x ⊆ J ∧ (supportOf x).card = 0 ∧ f x = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x _ ⟨_, hx0, hfx⟩
      have hx : x = fun _ => false := by
        have hse : supportOf x = ∅ := Finset.card_eq_zero.mp hx0
        funext i; cases hxi : x i
        · rfl
        · exfalso; have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          rw [hse] at this; exact Finset.notMem_empty i this
      rw [hx, hf0] at hfx; exact Bool.false_ne_true hfx
    rw [hemp]; simp
  · unfold subcubeS
    congr 1; symm
    refine Finset.card_bij (fun i _ => fun j => decide (j = i)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter]
      have hsupp : supportOf (fun j : Fin 14 => decide (j = i)) = {i} := by ext j; simp [supportOf]
      refine ⟨Finset.mem_univ _, ?_, ?_, hf1 i⟩
      · rw [hsupp]; exact Finset.singleton_subset_iff.mpr hi
      · rw [hsupp, Finset.card_singleton]
    · intro i₁ _ i₂ _ hEq
      have h := congrFun hEq i₁; simp at h; exact h
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxsub, hx1, _⟩
      obtain ⟨i, hsupp⟩ := Finset.card_eq_one.mp hx1
      refine ⟨i, hxsub (by rw [hsupp]; exact Finset.mem_singleton_self i), ?_⟩
      funext j
      have hmem : j ∈ supportOf x ↔ j = i := by rw [hsupp, Finset.mem_singleton]
      simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hxj : x j <;> simp_all
  · unfold subcubeS subcubeDefectEdges
    have htot :
        (Finset.univ.filter (fun x : Fin 14 → Bool =>
          supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = true)).card +
        (Finset.univ.filter (fun x : Fin 14 → Bool =>
          supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = false)).card =
        Nat.choose J.card 2 := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun x : Fin 14 → Bool => supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = true))
          (Finset.univ.filter (fun x : Fin 14 → Bool => supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = false)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.2.2
        have a2 := (Finset.mem_filter.mp h2).2.2.2
        rw [a1] at a2; exact Bool.false_ne_true a2.symm
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun :
          (Finset.univ.filter (fun x : Fin 14 → Bool => supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = true)) ∪
          (Finset.univ.filter (fun x : Fin 14 → Bool => supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = false)) =
          Finset.univ.filter (fun x : Fin 14 → Bool => supportOf x ⊆ J ∧ (supportOf x).card = 2) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases f x <;> simp
      rw [hun, ← Finset.card_powersetCard 2 J]
      refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
        exact Finset.mem_powersetCard.mpr ⟨h1, h2⟩
      · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
      · intro S hS; rcases Finset.mem_powersetCard.mp hS with ⟨hSJ, hS2⟩
        refine ⟨indicator S, ?_, supportOf_indicator S⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact ⟨hSJ, hS2⟩⟩
    have htot_z : ((Finset.univ.filter (fun x : Fin 14 → Bool =>
          supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = true)).card : ℤ) +
        ((Finset.univ.filter (fun x : Fin 14 → Bool =>
          supportOf x ⊆ J ∧ (supportOf x).card = 2 ∧ f x = false)).card : ℤ) =
        (Nat.choose J.card 2 : ℤ) := by exact_mod_cast htot
    linarith

private lemma exists_emb_of_card {m : ℕ} (J : Finset (Fin 14)) (hJ : J.card = m) :
    ∃ ι : Fin m ↪ Fin 14, Finset.univ.map ι = J := by
  let e := J.equivFinOfCardEq hJ
  refine ⟨⟨fun i => (e.symm i).1, fun a b h => e.symm.injective (Subtype.ext h)⟩, ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact (e.symm i).2
  · intro hx; exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩

/-! ### Part 4: Self-Dual `(14, 5)` Subcube Congruence Rigidity Theorem -/

/-- **Self-Dual `(14, 5)` Subcube Congruence Rigidity**:
For any normalized, origin-sensitive, pointwise self-dual Boolean function `f : {0,1}^14 → {0,1}`
represented by a real polynomial of total degree `≤ 5`:
1. `(m = 14)` `S_5(f) ≡ 1 (mod 3)`.
2. `(|J| = 8)` `S_5(J) ≡ 2 - e(J) - f(1_{J^c}) (mod 3)`.
3. `(|J| = 11)` `S_5(J) ≡ e(J) - f(1_{J^c}) (mod 3)`.
4. `(|J| = 13)` `S_4(J) + S_5(J) ≡ 0 (mod 3)`, `14 ∣ S_7(J)`, `S_8(J) ≡ 6 (mod 14)`,
   and `S_9(J) ≡ 1 + 6 * e(J) (mod 14)`.
5. `(|J| = 10)` `S_5(J) ≡ f(1_J) (mod 5)` and `5 ∣ S_6(J)`.
6. `(|J| = 12)` `7 ∣ S_6(J)`, `7 ∣ S_7(J)`, `S_8(J) ≡ 5 (mod 7)`, and `S_9(J) ≡ 3 - e(J) (mod 7)`. -/
theorem self_dual_deg5_dim14_subcube_congruences_raw (f : BooleanFun 14)
    (P : MvPolynomial (Fin 14) ℝ)
    (hdegP : ∀ mon ∈ P.support, (∑ i : Fin 14, mon i) ≤ 5)
    (hrepP : ∀ x : Fin 14 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (f x))
    (hf0 : f (fun _ => false) = false)
    (hf1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) :
    (sliceS f 5 ≡ 1 [ZMOD 3]) ∧
    (∀ J : Finset (Fin 14), J.card = 8 →
      subcubeS f J 5 ≡ 2 - subcubeDefectEdges f J - boolToInt (f (indicator Jᶜ)) [ZMOD 3]) ∧
    (∀ J : Finset (Fin 14), J.card = 11 →
      subcubeS f J 5 ≡ subcubeDefectEdges f J - boolToInt (f (indicator Jᶜ)) [ZMOD 3]) ∧
    (∀ J : Finset (Fin 14), J.card = 13 →
      (subcubeS f J 4 + subcubeS f J 5 ≡ 0 [ZMOD 3]) ∧
      (14 : ℤ) ∣ subcubeS f J 7 ∧
      (subcubeS f J 8 ≡ 6 [ZMOD 14]) ∧
      (subcubeS f J 9 ≡ 1 + 6 * subcubeDefectEdges f J [ZMOD 14])) ∧
    (∀ J : Finset (Fin 14), J.card = 10 →
      (subcubeS f J 5 ≡ boolToInt (f (indicator J)) [ZMOD 5]) ∧
      (5 : ℤ) ∣ subcubeS f J 6) ∧
    (∀ J : Finset (Fin 14), J.card = 12 →
      (7 : ℤ) ∣ subcubeS f J 6 ∧ (7 : ℤ) ∣ subcubeS f J 7 ∧
      (subcubeS f J 8 ≡ 5 [ZMOD 7]) ∧
      (subcubeS f J 9 ≡ 3 - subcubeDefectEdges f J [ZMOD 7])) := by
  have hsd_ind : ∀ J : Finset (Fin 14),
      boolToInt (f (indicator J)) = 1 - boolToInt (f (indicator Jᶜ)) := by
    intro J
    have hcomp : indicator J = (fun j => !(indicator Jᶜ j)) := by
      funext j; simp [indicator]
    rw [hcomp, hsd]
    cases f (indicator Jᶜ) <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. m = 14: S_5(f) ≡ 1 [ZMOD 3]
  · have htop := subcube_top_eval_mobius_layer_identity_raw (by omega : 5 < 14) f P hdegP hrepP
    have hf_all : f (fun _ => true) = true := by
      have := hsd (fun _ => false); simp [hf0] at this; exact this
    rw [hf_all] at htop
    simp only [boolToInt, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htop
    have hch14 :
        (Nat.choose 13 5 : ℤ) = 1287 ∧ (Nat.choose 12 4 : ℤ) = 495 ∧
        (Nat.choose 11 3 : ℤ) = 165 ∧ (Nat.choose 10 2 : ℤ) = 45 ∧ (Nat.choose 9 1 : ℤ) = 9 := by decide
    norm_num [hch14] at htop
    rw [Int.modEq_iff_dvd]
    refine ⟨-429 * sliceS f 0 + 165 * sliceS f 1 - 55 * sliceS f 2 + 15 * sliceS f 3 - 3 * sliceS f 4, ?_⟩
    linarith
  -- 2. |J| = 8: S_5(J) ≡ 2 - e(J) - f(1_{J^c}) [ZMOD 3]
  · intro J hJ
    obtain ⟨ι, himg⟩ := exists_emb_of_card J hJ
    obtain ⟨Q, hdegQ, hrepQ⟩ := restrictToSubcube_poly_deg f ι P hdegP hrepP
    have htop := subcube_top_eval_mobius_layer_identity_raw (by omega : 5 < 8) _ Q hdegQ hrepQ
    rw [restrictToSubcube_top f J ι himg, hsd_ind J] at htop
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htop
    simp_rw [sliceS_restrictToSubcube f J ι himg] at htop
    rcases subcube_base_counts_clean f hf0 hf1 J with ⟨hS0, hS1, hS2⟩
    have hch8 :
        (Nat.choose 8 2 : ℤ) = 28 ∧ (Nat.choose 7 5 : ℤ) = 21 ∧ (Nat.choose 6 4 : ℤ) = 15 ∧
        (Nat.choose 5 3 : ℤ) = 10 ∧ (Nat.choose 4 2 : ℤ) = 6 ∧ (Nat.choose 3 1 : ℤ) = 3 := by decide
    rw [hJ] at hS1 hS2; norm_num [hch8] at hS1 hS2 htop
    rw [hS0, hS1, hS2] at htop
    rw [Int.modEq_iff_dvd]
    refine ⟨-subcubeS f J 4 + 2 * subcubeS f J 3 + 3 * subcubeDefectEdges f J - 53, ?_⟩
    linarith
  -- 3. |J| = 11: S_5(J) ≡ e(J) - f(1_{J^c}) [ZMOD 3]
  · intro J hJ
    obtain ⟨ι, himg⟩ := exists_emb_of_card J hJ
    obtain ⟨Q, hdegQ, hrepQ⟩ := restrictToSubcube_poly_deg f ι P hdegP hrepP
    have htop := subcube_top_eval_mobius_layer_identity_raw (by omega : 5 < 11) _ Q hdegQ hrepQ
    rw [restrictToSubcube_top f J ι himg, hsd_ind J] at htop
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htop
    simp_rw [sliceS_restrictToSubcube f J ι himg] at htop
    rcases subcube_base_counts_clean f hf0 hf1 J with ⟨hS0, hS1, hS2⟩
    have hch11 :
        (Nat.choose 11 2 : ℤ) = 55 ∧ (Nat.choose 10 5 : ℤ) = 252 ∧ (Nat.choose 9 4 : ℤ) = 126 ∧
        (Nat.choose 8 3 : ℤ) = 56 ∧ (Nat.choose 7 2 : ℤ) = 21 ∧ (Nat.choose 6 1 : ℤ) = 6 := by decide
    rw [hJ] at hS1 hS2; norm_num [hch11] at hS1 hS2 htop
    rw [hS0, hS1, hS2] at htop
    rw [Int.modEq_iff_dvd]
    refine ⟨-2 * subcubeS f J 4 + 7 * subcubeS f J 3 + 19 * subcubeDefectEdges f J - 565, ?_⟩
    linarith
  -- 4. |J| = 13: S_4(J) + S_5(J) ≡ 0 [ZMOD 3], 14 ∣ S_7, S_8 ≡ 6 [ZMOD 14], S_9 ≡ 1 + 6 e(J) [ZMOD 14]
  · intro J hJ
    obtain ⟨ι, himg⟩ := exists_emb_of_card J hJ
    obtain ⟨Q, hdegQ, hrepQ⟩ := restrictToSubcube_poly_deg f ι P hdegP hrepP
    rcases subcube_base_counts_clean f hf0 hf1 J with ⟨hS0, hS1, hS2⟩
    have hch13 :
        (Nat.choose 13 2 : ℤ) = 78 ∧ (Nat.choose 12 5 : ℤ) = 792 ∧ (Nat.choose 11 4 : ℤ) = 330 ∧
        (Nat.choose 10 3 : ℤ) = 120 ∧ (Nat.choose 9 2 : ℤ) = 36 ∧ (Nat.choose 8 1 : ℤ) = 8 ∧
        (Nat.choose 12 6 : ℤ) = 924 ∧ (Nat.choose 11 5 : ℤ) = 462 ∧ (Nat.choose 10 4 : ℤ) = 210 ∧
        (Nat.choose 9 3 : ℤ) = 84 ∧ (Nat.choose 8 2 : ℤ) = 28 ∧
        (Nat.choose 6 4 : ℤ) = 15 ∧ (Nat.choose 5 3 : ℤ) = 10 ∧ (Nat.choose 4 2 : ℤ) = 6 ∧
        (Nat.choose 12 7 : ℤ) = 792 ∧ (Nat.choose 11 6 : ℤ) = 462 ∧ (Nat.choose 10 5 : ℤ) = 252 ∧
        (Nat.choose 9 4 : ℤ) = 126 ∧ (Nat.choose 8 3 : ℤ) = 56 ∧
        (Nat.choose 7 4 : ℤ) = 35 ∧ (Nat.choose 6 3 : ℤ) = 20 ∧ (Nat.choose 5 2 : ℤ) = 10 ∧
        (Nat.choose 12 8 : ℤ) = 495 ∧ (Nat.choose 11 7 : ℤ) = 330 ∧ (Nat.choose 10 6 : ℤ) = 210 ∧
        (Nat.choose 9 5 : ℤ) = 126 ∧ (Nat.choose 8 4 : ℤ) = 70 ∧
        (Nat.choose 5 4 : ℤ) = 5 ∧ (Nat.choose 4 3 : ℤ) = 4 ∧ (Nat.choose 3 2 : ℤ) = 3 ∧
        (Nat.choose 7 3 : ℤ) = 35 ∧ (Nat.choose 6 2 : ℤ) = 15 ∧ (Nat.choose 8 5 : ℤ) = 56 := by decide
    rw [hJ] at hS1 hS2; norm_num [hch13] at hS1 hS2
    have htop := subcube_top_eval_mobius_layer_identity_raw (by omega : 5 < 13) _ Q hdegQ hrepQ
    have hJc1 : Jᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hJ]
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hJc1
    have hfJc : f (indicator Jᶜ) = true := by
      have : indicator Jᶜ = fun j => decide (j = i₀) := by funext j; simp [indicator, hi₀]
      rw [this]; exact hf1 i₀
    rw [restrictToSubcube_top f J ι himg, hsd_ind J, hfJc] at htop
    simp only [boolToInt, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htop
    simp_rw [sliceS_restrictToSubcube f J ι himg] at htop
    norm_num [hch13] at htop
    have h7 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 7) (by omega : 7 ≤ 13) _ Q hdegQ hrepQ
    have h8 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 8) (by omega : 8 ≤ 13) _ Q hdegQ hrepQ
    have h9 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 9) (by omega : 9 ≤ 13) _ Q hdegQ hrepQ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h7 h8 h9
    simp_rw [sliceS_restrictToSubcube f J ι himg] at h7 h8 h9
    rw [hS0, hS1, hS2] at h7 h8 h9
    norm_num [hch13] at h7 h8 h9
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      refine ⟨-264 * subcubeS f J 0 + 110 * subcubeS f J 1 - 40 * subcubeS f J 2 +
        12 * subcubeS f J 3 - 3 * subcubeS f J 4, ?_⟩
      linarith
    · refine ⟨-6006 + 132 * subcubeDefectEdges f J + 45 * subcubeS f J 3 -
        12 * subcubeS f J 4 + 2 * subcubeS f J 5, ?_⟩
      linarith
    · rw [Int.modEq_iff_dvd]
      refine ⟨14709 - 330 * subcubeDefectEdges f J - 108 * subcubeS f J 3 +
        27 * subcubeS f J 4 - 4 * subcubeS f J 5, ?_⟩
      linarith
    · rw [Int.modEq_iff_dvd]
      refine ⟨20684 - 471 * subcubeDefectEdges f J - 150 * subcubeS f J 3 +
        36 * subcubeS f J 4 - 5 * subcubeS f J 5, ?_⟩
      linarith
  -- 5. |J| = 10: S_5(J) ≡ f(1_J) [ZMOD 5] and 5 ∣ S_6(J)
  · intro J hJ
    obtain ⟨ι, himg⟩ := exists_emb_of_card J hJ
    obtain ⟨Q, hdegQ, hrepQ⟩ := restrictToSubcube_poly_deg f ι P hdegP hrepP
    rcases subcube_base_counts_clean f hf0 hf1 J with ⟨hS0, hS1, hS2⟩
    have hch10 :
        (Nat.choose 10 2 : ℤ) = 45 ∧ (Nat.choose 9 5 : ℤ) = 126 ∧ (Nat.choose 8 4 : ℤ) = 70 ∧
        (Nat.choose 7 3 : ℤ) = 35 ∧ (Nat.choose 6 2 : ℤ) = 15 ∧ (Nat.choose 5 1 : ℤ) = 5 ∧
        (Nat.choose 8 3 : ℤ) = 56 ∧ (Nat.choose 7 2 : ℤ) = 21 ∧ (Nat.choose 6 1 : ℤ) = 6 := by decide
    rw [hJ] at hS1 hS2; norm_num [hch10] at hS1 hS2
    have htop := subcube_top_eval_mobius_layer_identity_raw (by omega : 5 < 10) _ Q hdegQ hrepQ
    rw [restrictToSubcube_top f J ι himg] at htop
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htop
    simp_rw [sliceS_restrictToSubcube f J ι himg] at htop
    rw [hS0] at htop; norm_num [hch10] at htop
    have h6 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 6) (by omega : 6 ≤ 10) _ Q hdegQ hrepQ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h6
    simp_rw [sliceS_restrictToSubcube f J ι himg] at h6
    rw [hS0, hS1, hS2] at h6; norm_num [hch10] at h6
    refine ⟨?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      refine ⟨14 * subcubeS f J 1 - 7 * subcubeS f J 2 + 3 * subcubeS f J 3 - subcubeS f J 4, ?_⟩
      linarith
    · refine ⟨-378 + 14 * subcubeDefectEdges f J + 7 * subcubeS f J 3 -
        3 * subcubeS f J 4 + subcubeS f J 5, ?_⟩
      linarith
  -- 6. |J| = 12: 7 ∣ S_6, 7 ∣ S_7, S_8 ≡ 5 [ZMOD 7], S_9 ≡ 3 - e(J) [ZMOD 7]
  · intro J hJ
    obtain ⟨ι, himg⟩ := exists_emb_of_card J hJ
    obtain ⟨Q, hdegQ, hrepQ⟩ := restrictToSubcube_poly_deg f ι P hdegP hrepP
    rcases subcube_base_counts_clean f hf0 hf1 J with ⟨hS0, hS1, hS2⟩
    have hch12 :
        (Nat.choose 12 2 : ℤ) = 66 ∧ (Nat.choose 11 5 : ℤ) = 462 ∧ (Nat.choose 10 4 : ℤ) = 210 ∧
        (Nat.choose 9 3 : ℤ) = 84 ∧ (Nat.choose 8 2 : ℤ) = 28 ∧
        (Nat.choose 11 6 : ℤ) = 462 ∧ (Nat.choose 10 5 : ℤ) = 252 ∧ (Nat.choose 9 4 : ℤ) = 126 ∧
        (Nat.choose 8 3 : ℤ) = 56 ∧ (Nat.choose 7 2 : ℤ) = 21 ∧
        (Nat.choose 6 4 : ℤ) = 15 ∧ (Nat.choose 11 7 : ℤ) = 330 ∧ (Nat.choose 5 3 : ℤ) = 10 ∧
        (Nat.choose 10 6 : ℤ) = 210 ∧ (Nat.choose 4 2 : ℤ) = 6 ∧ (Nat.choose 9 5 : ℤ) = 126 ∧
        (Nat.choose 8 4 : ℤ) = 70 ∧ (Nat.choose 7 3 : ℤ) = 35 ∧
        (Nat.choose 7 4 : ℤ) = 35 ∧ (Nat.choose 11 8 : ℤ) = 165 ∧ (Nat.choose 6 3 : ℤ) = 20 ∧
        (Nat.choose 10 7 : ℤ) = 120 ∧ (Nat.choose 5 2 : ℤ) = 10 ∧ (Nat.choose 9 6 : ℤ) = 84 ∧
        (Nat.choose 8 5 : ℤ) = 56 := by decide
    rw [hJ] at hS1 hS2; norm_num [hch12] at hS1 hS2
    have h6 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 6) (by omega : 6 ≤ 12) _ Q hdegQ hrepQ
    have h7 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 7) (by omega : 7 ≤ 12) _ Q hdegQ hrepQ
    have h8 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 8) (by omega : 8 ≤ 12) _ Q hdegQ hrepQ
    have h9 := subcube_layer_r_mobius_identity_raw (by omega : 5 < 9) (by omega : 9 ≤ 12) _ Q hdegQ hrepQ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h6 h7 h8 h9
    simp_rw [sliceS_restrictToSubcube f J ι himg] at h6 h7 h8 h9
    rw [hS0, hS1, hS2] at h6 h7 h8 h9
    norm_num [hch12] at h6 h7 h8 h9
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨-1188 + 30 * subcubeDefectEdges f J + 12 * subcubeS f J 3 -
        4 * subcubeS f J 4 + subcubeS f J 5, ?_⟩; linarith
    · refine ⟨-5544 + 144 * subcubeDefectEdges f J + 54 * subcubeS f J 3 -
        16 * subcubeS f J 4 + 3 * subcubeS f J 5, ?_⟩; linarith
    · rw [Int.modEq_iff_dvd]
      refine ⟨11315 - 300 * subcubeDefectEdges f J - 108 * subcubeS f J 3 +
        30 * subcubeS f J 4 - 5 * subcubeS f J 5, ?_⟩; linarith
    · rw [Int.modEq_iff_dvd]
      refine ⟨12729 - 343 * subcubeDefectEdges f J - 120 * subcubeS f J 3 +
        32 * subcubeS f J 4 - 5 * subcubeS f J 5, ?_⟩; linarith

end DegreeSensitivity
