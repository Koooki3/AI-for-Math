module

public import DegreeSensitivity.AntipodalSpectralRigidity
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-!
# Unconditional Pure-Integer Lean 4 No-Go for `D = 12, w = (3^6, 2^7)` (`M2 → M4` Upgrade)

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) upgrading our Tier-5
exact-rational bi-graded Krawtchouk–Farkas exclusion (`4093/5899 ≤ F(1^13) ≤ 53/70`) to
an unconditional end-to-end `M4` theorem:

There does NOT exist a normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}`
represented by a real multivariate polynomial of weighted degree `≤ 12` under weights
`w = (3^6, 2^7)`.

Proof:
1. Cleared pure-integer bi-graded dual `dualNoF0` (`20` nonzero integer weights on
   `L(k, l) = ∑_{|x|=k, |y|=l} (1 - 2 F(x, y))`, orthogonal to all 21 allowed Fourier blocks
   `3a + 2b ≤ 12` verified by `decide`) forces `17697 * L(6, 7) ≤ -6861 < 17697`, ruling out
   `L(6, 7) = 1` (i.e., `F(1^{13}) = false`).
2. Cleared pure-integer bi-graded dual `dualNoF1` (`19` nonzero integer weights, orthogonal
   to all 21 allowed blocks verified by `decide`) forces `-140 * L(6, 7) ≤ 72 < 140`, ruling
   out `L(6, 7) = -1` (i.e., `F(1^{13}) = true`).
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-- Exact integer layer sum `∑_{|x| = k} χ_T(x)` in `Fin n → Bool` for any `|T| = a`. -/
private def krawSumGen (n a k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (a + 1),
    (-1 : ℤ) ^ r * (Nat.choose a r : ℤ) * (Nat.choose (n - a) (k - r) : ℤ) *
      (if r ≤ k then (1 : ℤ) else 0)

private lemma sum_layer_walshSign_gen {n : ℕ} (T : Finset (Fin n)) (k : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k), walshSign T x =
      krawSumGen n T.card k := by
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k), walshSign T x =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (-1 : ℤ) ^ (S ∩ T).card := by
    refine Finset.sum_bij (fun x _ => supportOf x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
    · intro S hS
      refine ⟨indicator S, ?_, supportOf_indicator S⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2⟩
    · intro x _
      unfold walshSign
      have hprod : ∏ i ∈ T, (if x i = true then (-1 : ℤ) else 1) =
          ∏ i ∈ T.filter (fun i => x i = true), (-1 : ℤ) := by rw [Finset.prod_filter]
      rw [hprod, Finset.prod_const]
      congr 1; congr 1; ext i; simp [supportOf, and_comm]
  rw [hbij]
  have hpart :
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (-1 : ℤ) ^ (S ∩ T).card =
      ∑ r ∈ Finset.range (T.card + 1),
        ∑ S ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r),
          (-1 : ℤ) ^ r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S ∩ T).card) (t := Finset.range (T.card + 1))]
    · apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro S hS; rw [(Finset.mem_filter.mp hS).2]
    · intro S _; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)
  rw [hpart]; unfold krawSumGen
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hrk : r ≤ k
  · rw [if_pos hrk, mul_one]
    have hcard :
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r)).card =
        Nat.choose T.card r * Nat.choose (n - T.card) (k - r) := by
      have hbij2 :
          ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r)).card =
          (Finset.powersetCard r T ×ˢ Finset.powersetCard (k - r) Tᶜ).card := by
        refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSk, hSr⟩
          have hcardS : S.card = k := (Finset.mem_powersetCard.mp hSk).2
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          refine ⟨⟨Finset.inter_subset_right, hSr⟩, ⟨?_, ?_⟩⟩
          · intro x hx; rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hx).2
          · dsimp only; have hs := Finset.card_sdiff_add_card_inter S T; rw [hSr, hcardS] at hs; omega
        · intro S₁ _ S₂ _ hEq
          have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
          dsimp only at h1 h2
          rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T, h1, h2]
        · rintro ⟨A, B⟩ hAB
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
          rcases hAB with ⟨⟨hAT, hAc⟩, ⟨hBTc, hBc⟩⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]; intro x hxA hxB; exact Finset.mem_compl.mp (hBTc hxB) (hAT hxA)
          refine ⟨A ∪ B, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
            · have hinter : (A ∪ B) ∩ T = A := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                exact ⟨fun ⟨hx, hxT⟩ => hx.elim id (fun hxB => absurd hxT (Finset.mem_compl.mp (hBTc hxB))),
                  fun hxA => ⟨Or.inl hxA, hAT hxA⟩⟩
              rw [hinter, hAc]
          · ext x
            · simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨hx, hxT⟩ => hx.elim id (fun hxB => absurd hxT (Finset.mem_compl.mp (hBTc hxB))),
                fun hxA => ⟨Or.inl hxA, hAT hxA⟩⟩
            · simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun ⟨hx, hxT⟩ => hx.elim (fun hxA => absurd (hAT hxA) hxT) id,
                fun hxB => ⟨Or.inr hxB, Finset.mem_compl.mp (hBTc hxB)⟩⟩
      rw [hbij2, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin]
    rw [hcard]; push_cast; ring
  · rw [if_neg hrk, mul_zero]
    have hempty : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => (S ∩ T).card = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro S hS hEq
      have hle : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      have hcardS : S.card = k := (Finset.mem_powersetCard.mp hS).2; omega
    rw [hempty, Finset.card_empty]; simp

/-- Un-averaged bi-graded signed layer sum `L(k, l) = ∑_{|x|=k, |y|=l} (1 - 2 F(x, y))` on `Fin 6 × Fin 7`. -/
private def layerH67 (F : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool) (k l : ℕ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k),
    ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l),
      hInt (F x) y

private lemma card_layer_gen (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k)).card = Nat.choose n k := by
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
    · intro S hS
      refine ⟨indicator S, ?_, supportOf_indicator S⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma abs_layerH67_le (F : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool) (k l : ℕ) :
    -((Nat.choose 6 k * Nat.choose 7 l : ℕ) : ℤ) ≤ layerH67 F k l ∧
      layerH67 F k l ≤ ((Nat.choose 6 k * Nat.choose 7 l : ℕ) : ℤ) := by
  unfold layerH67
  have hle1 : ∀ x y, hInt (F x) y ≤ 1 := fun x y => by cases hf : F x y <;> simp [hf, hInt, boolToInt]
  have hge1 : ∀ x y, (-1 : ℤ) ≤ hInt (F x) y := fun x y => by cases hf : F x y <;> simp [hf, hInt, boolToInt]
  have hub : ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l), hInt (F x) y ≤
      ∑ _x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k),
        ∑ _y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l), (1 : ℤ) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hle1 x y))
  have hlb : ∑ _x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k),
      ∑ _y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l), (-1 : ℤ) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k),
        ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l), hInt (F x) y :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hge1 x y))
  simp only [Finset.sum_const, nsmul_eq_mul, card_layer_gen] at hub hlb
  push_cast
  constructor <;> linarith

private lemma eval_bind1_d12 {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (x : τ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) = MvPolynomial.eval (fun s => MvPolynomial.eval x (f s)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.eval_C,
      map_mul, MvPolynomial.eval_C, Finsupp.prod, map_prod, map_prod, map_prod]
    congr 1; apply Finset.prod_congr rfl; intro s _
    rw [map_pow, map_pow, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- Bi-graded Walsh orthogonality for `D = 12, w = (3^6, 2^7)` on `Fin 6 ⊕ Fin 7`. -/
private lemma walsh_orthogonality_d12_67
    (F : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool)
    (P : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 6, 3 * m (Sum.inl i)) + (∑ j : Fin 7, 2 * m (Sum.inr j)) ≤ 12)
    (hrep : ∀ (x : Fin 6 → Bool) (y : Fin 7 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P =
        boolToReal (F x y))
    (W : Fin 7 → Fin 8 → ℤ)
    (horth : ∀ (a : Fin 5) (b : Fin 7), 3 * a.val + 2 * b.val ≤ 12 →
      ∑ k : Fin 7, ∑ l : Fin 8, W k l * (krawSumGen 6 a.val k.val * krawSumGen 7 b.val l.val) = 0) :
    ∑ k : Fin 7, ∑ l : Fin 8, W k l * layerH67 F k.val l.val = 0 := by
  -- Express `Q(z) = 1 - 2 P((1 - z)/2)` as a polynomial in `z_v ∈ {-1, 1}` with `3a + 2b ≤ 12`!
  let toZ : (Fin 6 ⊕ Fin 7) → MvPolynomial (Fin 6 ⊕ Fin 7) ℝ := fun v => (1 / 2 : ℝ) • (1 - MvPolynomial.X v)
  let Q : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ := 1 - (2 : ℝ) • MvPolynomial.bind₁ toZ P
  have hQ_deg : ∀ m ∈ Q.support, (∑ i : Fin 6, 3 * m (Sum.inl i)) + (∑ j : Fin 7, 2 * m (Sum.inr j)) ≤ 12 := by
    let wd : ((Fin 6 ⊕ Fin 7) →₀ ℕ) → ℕ := fun m => (∑ i : Fin 6, 3 * m (Sum.inl i)) + (∑ j : Fin 7, 2 * m (Sum.inr j))
    have hwd_add : ∀ {p q : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ} {d : ℕ},
        (∀ m ∈ p.support, wd m ≤ d) → (∀ m ∈ q.support, wd m ≤ d) → ∀ m ∈ (p + q).support, wd m ≤ d := by
      intro p q d hp hq m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hp m h
      · exact hq m h
    have hwd_smul : ∀ {p : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ} {d : ℕ} (c : ℝ),
        (∀ m ∈ p.support, wd m ≤ d) → ∀ m ∈ (c • p).support, wd m ≤ d := by
      intro p d c hp m hm
      have hne : (c • p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
      exact hp m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    have hwd_mul : ∀ {p q : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ} {d₁ d₂ : ℕ},
        (∀ m ∈ p.support, wd m ≤ d₁) → (∀ m ∈ q.support, wd m ≤ d₂) →
        ∀ m ∈ (p * q).support, wd m ≤ d₁ + d₂ := by
      intro p q d₁ d₂ hp hq m hm
      rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have h1 := hp m₁ hm₁; have h2 := hq m₂ hm₂
      have hs1 : ∑ i : Fin 6, 3 * (m₁ + m₂) (Sum.inl i) =
          (∑ i : Fin 6, 3 * m₁ (Sum.inl i)) + (∑ i : Fin 6, 3 * m₂ (Sum.inl i)) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp [mul_add]
      have hs2 : ∑ j : Fin 7, 2 * (m₁ + m₂) (Sum.inr j) =
          (∑ j : Fin 7, 2 * m₁ (Sum.inr j)) + (∑ j : Fin 7, 2 * m₂ (Sum.inr j)) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; simp [mul_add]
      dsimp only [wd] at h1 h2 ⊢; omega
    have hwd_C : ∀ (d : ℕ) (c : ℝ), ∀ m ∈ (MvPolynomial.C c : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ).support, wd m ≤ d := by
      intro d c m hm
      have hm0 : m = 0 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hne))])
      subst hm0; simp [wd]
    have hwd_pow : ∀ {p : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ} {d : ℕ},
        (∀ m ∈ p.support, wd m ≤ d) → ∀ (e : ℕ), ∀ m ∈ (p ^ e).support, wd m ≤ d * e := by
      intro p d hp e; induction e with
      | zero => simpa [MvPolynomial.C_1] using hwd_C 0 (1 : ℝ)
      | succ k ih => rw [pow_succ, Nat.mul_succ]; exact hwd_mul ih hp
    have hwd_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 6 ⊕ Fin 7) ℝ) (d : ℕ),
        (∀ x ∈ s, ∀ m ∈ (f x).support, wd m ≤ d) → ∀ m ∈ (∑ x ∈ s, f x).support, wd m ≤ d := by
      classical
      intro ι s f d hf
      induction s using Finset.induction_on with
      | empty => intro m hm; simp at hm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hwd_add (hf a (Finset.mem_insert_self a s)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    have hwd_prod : ∀ {ι : Type} (s : Finset ι) (d : ι → ℕ) (f : ι → MvPolynomial (Fin 6 ⊕ Fin 7) ℝ),
        (∀ x ∈ s, ∀ m ∈ (f x).support, wd m ≤ d x) → ∀ m ∈ (∏ x ∈ s, f x).support, wd m ≤ ∑ x ∈ s, d x := by
      classical
      intro ι s d f hf
      induction s using Finset.induction_on with
      | empty => simpa [MvPolynomial.C_1] using hwd_C 0 (1 : ℝ)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact hwd_mul (hf a (Finset.mem_insert_self a s)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    let wt : (Fin 6 ⊕ Fin 7) → ℕ := Sum.elim (fun _ => 3) (fun _ => 2)
    have htoZ_wd : ∀ v : Fin 6 ⊕ Fin 7, ∀ m ∈ (toZ v).support, wd m ≤ wt v := by
      intro v; apply hwd_smul
      rw [sub_eq_add_neg, ← neg_one_smul ℝ]
      apply hwd_add (by simpa [MvPolynomial.C_1] using hwd_C (wt v) (1 : ℝ))
      apply hwd_smul
      intro m hm
      have hm_eq : m = Finsupp.single v 1 := Finset.mem_singleton.mp (by simpa [MvPolynomial.support_X] using hm)
      subst hm_eq
      cases v with
      | inl i =>
        have h1 : ∑ a : Fin 6, 3 * (Finsupp.single (Sum.inl i) 1 : (Fin 6 ⊕ Fin 7) →₀ ℕ) (Sum.inl a) = 3 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro a _ hne; simp [Finsupp.single_apply, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h2 : ∑ j : Fin 7, 2 * (Finsupp.single (Sum.inl i) 1 : (Fin 6 ⊕ Fin 7) →₀ ℕ) (Sum.inr j) = 0 :=
          Finset.sum_eq_zero (fun j _ => by simp)
        simp only [wd, wt, Sum.elim_inl]; omega
      | inr j =>
        have h1 : ∑ i : Fin 6, 3 * (Finsupp.single (Sum.inr j) 1 : (Fin 6 ⊕ Fin 7) →₀ ℕ) (Sum.inl i) = 0 :=
          Finset.sum_eq_zero (fun i _ => by simp)
        have h2 : ∑ b : Fin 7, 2 * (Finsupp.single (Sum.inr j) 1 : (Fin 6 ⊕ Fin 7) →₀ ℕ) (Sum.inr b) = 2 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hne; simp [Finsupp.single_apply, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        simp only [wd, wt, Sum.elim_inr]; omega
    have hbind_wd : ∀ m ∈ (MvPolynomial.bind₁ toZ P).support, wd m ≤ 12 := by
      rw [MvPolynomial.as_sum (p := P), map_sum]
      apply hwd_sum; intro m hm
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
      have hpeq : ∏ v ∈ m.support, MvPolynomial.bind₁ toZ (MvPolynomial.X v ^ m v) =
          ∏ v ∈ m.support, toZ v ^ m v :=
        Finset.prod_congr rfl (fun v _ => by rw [map_pow, MvPolynomial.bind₁_X_right])
      rw [hpeq]
      have hterm := hwd_mul (hwd_C 0 (P.coeff m))
        (hwd_prod m.support (fun v => wt v * m v) (fun v => toZ v ^ m v) (fun v _ => hwd_pow (htoZ_wd v) (m v)))
      intro m' hm'
      have hle := hterm m' hm'
      have hsum_eq : ∑ v ∈ m.support, wt v * m v = wd m := by
        have hfull : ∑ v ∈ m.support, wt v * m v = ∑ v : Fin 6 ⊕ Fin 7, wt v * m v := by
          apply Finset.sum_subset (Finset.subset_univ _); intro v _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
        rw [hfull, Fintype.sum_sum_type]; rfl
      have hmw : wd m ≤ 12 := hwdeg m hm
      omega
    unfold Q; rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    exact hwd_add (by simpa [MvPolynomial.C_1] using hwd_C 12 (1 : ℝ)) (hwd_smul (-1) (hwd_smul 2 hbind_wd))
  have hQ_eval : ∀ (x : Fin 6 → Bool) (y : Fin 7 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1)) Q =
        (hInt (F x) y : ℝ) := by
    intro x y; unfold Q
    rw [MvPolynomial.smul_eq_C_mul, map_sub, map_one, map_mul, MvPolynomial.eval_C, eval_bind1_d12]
    have hfn : (fun s => MvPolynomial.eval
        (Sum.elim (fun i : Fin 6 => if x i then (-1 : ℝ) else 1) (fun j : Fin 7 => if y j then (-1 : ℝ) else 1)) (toZ s)) =
        Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) := by
      funext v; cases v with
      | inl i =>
        simp only [toZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl]
        cases x i <;> norm_num [boolToReal]
      | inr j =>
        simp only [toZ, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
        cases y j <;> norm_num [boolToReal]
    rw [hfn, hrep x y]; cases hf : F x y <;> norm_num [hf, hInt, boolToInt, boolToReal]
  suffices hR : ((∑ k : Fin 7, ∑ l : Fin 8, W k l * layerH67 F k.val l.val : ℤ) : ℝ) = 0 by exact_mod_cast hR
  push_cast
  have hterm_zero : ∀ m ∈ Q.support,
      ∑ k : Fin 7, ∑ l : Fin 8, (W k l : ℝ) *
        (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k.val),
          ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m))) = 0 := by
    intro m hm
    have hmw := hQ_deg m hm
    let S : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => m (Sum.inl i) % 2 = 1)
    let T : Finset (Fin 7) := Finset.univ.filter (fun j : Fin 7 => m (Sum.inr j) % 2 = 1)
    have hS_le : 3 * S.card ≤ ∑ i : Fin 6, 3 * m (Sum.inl i) := by
      calc 3 * S.card = ∑ _i ∈ S, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ S, 3 * m (Sum.inl i) := Finset.sum_le_sum (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega)
        _ ≤ ∑ i : Fin 6, 3 * m (Sum.inl i) := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hT_le : 2 * T.card ≤ ∑ j : Fin 7, 2 * m (Sum.inr j) := by
      calc 2 * T.card = ∑ _j ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ T, 2 * m (Sum.inr j) := Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
        _ ≤ ∑ j : Fin 7, 2 * m (Sum.inr j) := Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    have h32 : 3 * S.card + 2 * T.card ≤ 12 := by omega
    have hS_lt5 : S.card < 5 := by omega
    have hT_lt7 : T.card < 7 := by omega
    have hev_m : ∀ (x : Fin 6 → Bool) (y : Fin 7 → Bool),
        MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
          (MvPolynomial.monomial m (Q.coeff m)) =
        Q.coeff m * (walshSign S x : ℝ) * (walshSign T y : ℝ) := by
      intro x y
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      have hfull : ∏ v ∈ m.support, (Sum.elim (fun i : Fin 6 => if x i then (-1 : ℝ) else 1)
            (fun j : Fin 7 => if y j then (-1 : ℝ) else 1) v) ^ m v =
          ∏ v : Fin 6 ⊕ Fin 7, (Sum.elim (fun i : Fin 6 => if x i then (-1 : ℝ) else 1)
            (fun j : Fin 7 => if y j then (-1 : ℝ) else 1) v) ^ m v := by
        apply Finset.prod_subset (Finset.subset_univ _); intro v _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
      rw [hfull, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hpm : ∀ (s : Bool) (e : ℕ), (if s then (-1 : ℝ) else 1) ^ e = (if s then (-1 : ℝ) ^ (e % 2) else 1) := by
        intro s e; cases s
        · simp
        · simp only [↓reduceIte]; conv_lhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul]; norm_num
      have hL : ∏ i : Fin 6, (if x i then (-1 : ℝ) else 1) ^ m (Sum.inl i) = (walshSign S x : ℝ) := by
        unfold walshSign; push_cast
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · apply Finset.prod_congr rfl; intro i hi
          rw [hpm (x i) (m (Sum.inl i)), (Finset.mem_filter.mp hi).2, pow_one]
        · intro i _ hnot
          have h0 : m (Sum.inl i) % 2 = 0 := by
            have hne : m (Sum.inl i) % 2 ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            omega
          rw [hpm (x i) (m (Sum.inl i)), h0, pow_zero]; cases x i <;> rfl
      have hR : ∏ j : Fin 7, (if y j then (-1 : ℝ) else 1) ^ m (Sum.inr j) = (walshSign T y : ℝ) := by
        unfold walshSign; push_cast
        rw [← Finset.prod_subset (Finset.subset_univ T)]
        · apply Finset.prod_congr rfl; intro j hj
          rw [hpm (y j) (m (Sum.inr j)), (Finset.mem_filter.mp hj).2, pow_one]
        · intro j _ hnot
          have h0 : m (Sum.inr j) % 2 = 0 := by
            have hne : m (Sum.inr j) % 2 ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            omega
          rw [hpm (y j) (m (Sum.inr j)), h0, pow_zero]; cases y j <;> rfl
      rw [hL, hR]; ring
    have hfactor :
        ∑ k : Fin 7, ∑ l : Fin 8, (W k l : ℝ) *
          (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k.val),
            ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m (Q.coeff m))) =
        Q.coeff m * ((∑ k : Fin 7, ∑ l : Fin 8, W k l * (krawSumGen 6 S.card k.val * krawSumGen 7 T.card l.val) : ℤ) : ℝ) := by
      push_cast; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      have hinner :
          ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k.val),
            ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m (Q.coeff m)) =
          Q.coeff m * (krawSumGen 6 S.card k.val : ℝ) * (krawSumGen 7 T.card l.val : ℝ) := by
        simp_rw [hev_m, ← Finset.mul_sum, ← Finset.sum_mul]
        have hx : (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k.val), (walshSign S x : ℝ)) =
            (krawSumGen 6 S.card k.val : ℝ) := by exact_mod_cast sum_layer_walshSign_gen S k.val
        have hy : (∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l.val), (walshSign T y : ℝ)) =
            (krawSumGen 7 T.card l.val : ℝ) := by exact_mod_cast sum_layer_walshSign_gen T l.val
        rw [hy, ← Finset.mul_sum, hx]
      rw [hinner]; ring
    rw [hfactor]
    have h0 := horth ⟨S.card, hS_lt5⟩ ⟨T.card, hT_lt7⟩ h32
    rw [h0]; simp
  have hsum_eq :
      ∑ k : Fin 7, ∑ l : Fin 8, (W k l : ℝ) * (layerH67 F k.val l.val : ℝ) =
      ∑ m ∈ Q.support, ∑ k : Fin 7, ∑ l : Fin 8, (W k l : ℝ) *
        (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k.val),
          ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l.val),
            MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
              (MvPolynomial.monomial m (Q.coeff m))) := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    have hL : (layerH67 F k.val l.val : ℝ) =
        ∑ m ∈ Q.support,
          ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k.val),
            ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l.val),
              MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
                (MvPolynomial.monomial m (Q.coeff m)) := by
      unfold layerH67; push_cast
      have h1 : ∀ x y, (hInt (F x) y : ℝ) = ∑ m ∈ Q.support,
          MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
            (MvPolynomial.monomial m (Q.coeff m)) := by
        intro x y; rw [← hQ_eval x y]; conv_lhs => rw [MvPolynomial.as_sum (p := Q)]; rw [map_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = k.val),
        ∑ m ∈ Q.support, ∑ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = l.val),
          MvPolynomial.eval (Sum.elim (fun i => if x i then (-1 : ℝ) else 1) (fun j => if y j then (-1 : ℝ) else 1))
            (MvPolynomial.monomial m (Q.coeff m)))
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    rw [hL, Finset.mul_sum]
  rw [hsum_eq]
  exact Finset.sum_eq_zero hterm_zero

/-- Cleared pure-integer dual `dualNoF0` (`20` nonzero weights) ruling out `L(6, 7) = +1` (`F(1^{13}) = false`). -/
private def dualD12NoF0 (k : Fin 7) (l : Fin 8) : ℤ :=
  match k.val, l.val with
  | 0, 0 => -383256
  | 0, 1 => 63540
  | 0, 2 => -6023
  | 0, 4 => 774
  | 0, 7 => -11082
  | 1, 0 => 126504
  | 1, 1 => -12789
  | 2, 0 => -26010
  | 2, 7 => 999
  | 3, 1 => 621
  | 3, 2 => 383
  | 3, 7 => 651
  | 4, 6 => -153
  | 5, 5 => -129
  | 5, 6 => -1170
  | 6, 0 => 15156
  | 6, 2 => -863
  | 6, 3 => -774
  | 6, 6 => 10089
  | 6, 7 => -17697
  | _, _ => 0

private lemma dualD12NoF0_orth : ∀ (a : Fin 5) (b : Fin 7), 3 * a.val + 2 * b.val ≤ 12 →
    ∑ k : Fin 7, ∑ l : Fin 8, dualD12NoF0 k l * (krawSumGen 6 a.val k.val * krawSumGen 7 b.val l.val) = 0 := by
  decide

/-- Cleared pure-integer dual `dualNoF1` (`19` nonzero weights) ruling out `L(6, 7) = -1` (`F(1^{13}) = true`). -/
private def dualD12NoF1 (k : Fin 7) (l : Fin 8) : ℤ :=
  match k.val, l.val with
  | 0, 0 => -9810
  | 0, 1 => 1560
  | 0, 2 => -135
  | 0, 4 => 18
  | 0, 7 => -256
  | 1, 0 => 3339
  | 1, 1 => -330
  | 2, 0 => -711
  | 2, 7 => 4
  | 3, 1 => 21
  | 3, 2 => 9
  | 3, 7 => 49
  | 4, 6 => -9
  | 5, 4 => -3
  | 5, 7 => -154
  | 6, 0 => 441
  | 6, 2 => -45
  | 6, 6 => 135
  | 6, 7 => 140
  | _, _ => 0

private lemma dualD12NoF1_orth : ∀ (a : Fin 5) (b : Fin 7), 3 * a.val + 2 * b.val ≤ 12 →
    ∑ k : Fin 7, ∑ l : Fin 8, dualD12NoF1 k l * (krawSumGen 6 a.val k.val * krawSumGen 7 b.val l.val) = 0 := by
  decide

private lemma layerH67_00 (F : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool) :
    layerH67 F 0 0 = hInt (F (fun _ => false)) (fun _ => false) := by
  unfold layerH67
  have hz : ∀ n : ℕ, Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = 0) = {fun _ => false} := by
    intro n; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro h; funext i; by_contra hne
      have ht : x i = true := by cases hx : x i <;> simp_all
      have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩
      rw [h] at this; exact Finset.notMem_empty i this
    · intro h; subst h; ext i; simp [supportOf]
  rw [hz 6, hz 7, Finset.sum_singleton, Finset.sum_singleton]

private lemma layerH67_67 (F : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool) :
    layerH67 F 6 7 = hInt (F (fun _ => true)) (fun _ => true) := by
  unfold layerH67
  have hf : ∀ n : ℕ, Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = n) = {fun _ => true} := by
    intro n; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; funext i
      have hsub : supportOf x = Finset.univ := Finset.eq_univ_of_card _ (by rw [h, Fintype.card_fin])
      have : i ∈ supportOf x := by rw [hsub]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2
    · intro h; subst h
      have : supportOf (fun _ : Fin n => true) = Finset.univ := by ext i; simp [supportOf]
      rw [this, Finset.card_univ, Fintype.card_fin]
  rw [hf 6, hf 7, Finset.sum_singleton, Finset.sum_singleton]

private lemma layerH67_10 (F : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool)
    (h10 : ∀ i : Fin 6, F (fun a => decide (a = i)) (fun _ => false) = true) :
    layerH67 F 1 0 = -6 := by
  unfold layerH67
  have hz7 : Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 0) = {fun _ => false} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro h; funext i; by_contra hne
      have ht : y i = true := by cases hy : y i <;> simp_all
      have : i ∈ supportOf y := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩
      rw [h] at this; exact Finset.notMem_empty i this
    · intro h; subst h; ext i; simp [supportOf]
  simp_rw [hz7, Finset.sum_singleton]
  have hall : ∀ x ∈ Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = 1),
      hInt (F x) (fun _ => false) = -1 := by
    intro x hx
    rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩
    have hxeq : x = fun a => decide (a = i) := by
      funext a
      have hm : x a = true ↔ a = i := by
        have : a ∈ supportOf x ↔ a = i := by rw [hi, Finset.mem_singleton]
        simpa [supportOf] using this
      by_cases hai : a = i
      · rw [hm.mpr hai]; simp [hai]
      · cases hxa : x a
        · simp [hai]
        · exact absurd (hm.mp hxa) hai
    rw [hxeq]; unfold hInt; rw [h10 i]; rfl
  rw [Finset.sum_congr rfl hall, Finset.sum_const, card_layer_gen, nsmul_eq_mul]; decide

private lemma layerH67_01 (F : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool)
    (h01 : ∀ j : Fin 7, F (fun _ => false) (fun b => decide (b = j)) = true) :
    layerH67 F 0 1 = -7 := by
  unfold layerH67
  have hz6 : Finset.univ.filter (fun x : Fin 6 → Bool => (supportOf x).card = 0) = {fun _ => false} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro h; funext i; by_contra hne
      have ht : x i = true := by cases hx : x i <;> simp_all
      have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩
      rw [h] at this; exact Finset.notMem_empty i this
    · intro h; subst h; ext i; simp [supportOf]
  rw [hz6, Finset.sum_singleton]
  have hall : ∀ y ∈ Finset.univ.filter (fun y : Fin 7 → Bool => (supportOf y).card = 1),
      hInt (F (fun _ => false)) y = -1 := by
    intro y hy
    rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hy).2 with ⟨j, hj⟩
    have hyeq : y = fun b => decide (b = j) := by
      funext b
      have hm : y b = true ↔ b = j := by
        have : b ∈ supportOf y ↔ b = j := by rw [hj, Finset.mem_singleton]
        simpa [supportOf] using this
      by_cases hbj : b = j
      · rw [hm.mpr hbj]; simp [hbj]
      · cases hyb : y b
        · simp [hbj]
        · exact absurd (hm.mp hyb) hbj
    rw [hyeq]; unfold hInt; rw [h01 j]; rfl
  rw [Finset.sum_congr rfl hall, Finset.sum_const, card_layer_gen, nsmul_eq_mul]; decide

private lemma sum_fin7_fin8_dualD12NoF0 (g : ℕ → ℕ → ℤ) :
    ∑ k : Fin 7, ∑ l : Fin 8, dualD12NoF0 k l * g k.val l.val =
    -383256 * g 0 0 + 63540 * g 0 1 - 6023 * g 0 2 + 774 * g 0 4 - 11082 * g 0 7 +
    126504 * g 1 0 - 12789 * g 1 1 - 26010 * g 2 0 + 999 * g 2 7 +
    621 * g 3 1 + 383 * g 3 2 + 651 * g 3 7 - 153 * g 4 6 -
    129 * g 5 5 - 1170 * g 5 6 + 15156 * g 6 0 - 863 * g 6 2 -
    774 * g 6 3 + 10089 * g 6 6 - 17697 * g 6 7 := by
  have hr0 : ∑ l : Fin 8, dualD12NoF0 0 l * g 0 l.val =
      -383256 * g 0 0 + 63540 * g 0 1 - 6023 * g 0 2 + 774 * g 0 4 - 11082 * g 0 7 := by
    rw [Fin.sum_univ_eight]
    change -383256 * g 0 0 + 63540 * g 0 1 + -6023 * g 0 2 + 0 * g 0 3 + 774 * g 0 4 + 0 * g 0 5 + 0 * g 0 6 + -11082 * g 0 7 = _
    ring
  have hr1 : ∑ l : Fin 8, dualD12NoF0 1 l * g 1 l.val = 126504 * g 1 0 - 12789 * g 1 1 := by
    rw [Fin.sum_univ_eight]
    change 126504 * g 1 0 + -12789 * g 1 1 + 0 * g 1 2 + 0 * g 1 3 + 0 * g 1 4 + 0 * g 1 5 + 0 * g 1 6 + 0 * g 1 7 = _
    ring
  have hr2 : ∑ l : Fin 8, dualD12NoF0 2 l * g 2 l.val = -26010 * g 2 0 + 999 * g 2 7 := by
    rw [Fin.sum_univ_eight]
    change -26010 * g 2 0 + 0 * g 2 1 + 0 * g 2 2 + 0 * g 2 3 + 0 * g 2 4 + 0 * g 2 5 + 0 * g 2 6 + 999 * g 2 7 = _
    ring
  have hr3 : ∑ l : Fin 8, dualD12NoF0 3 l * g 3 l.val = 621 * g 3 1 + 383 * g 3 2 + 651 * g 3 7 := by
    rw [Fin.sum_univ_eight]
    change 0 * g 3 0 + 621 * g 3 1 + 383 * g 3 2 + 0 * g 3 3 + 0 * g 3 4 + 0 * g 3 5 + 0 * g 3 6 + 651 * g 3 7 = _
    ring
  have hr4 : ∑ l : Fin 8, dualD12NoF0 4 l * g 4 l.val = -153 * g 4 6 := by
    rw [Fin.sum_univ_eight]
    change 0 * g 4 0 + 0 * g 4 1 + 0 * g 4 2 + 0 * g 4 3 + 0 * g 4 4 + 0 * g 4 5 + -153 * g 4 6 + 0 * g 4 7 = _
    ring
  have hr5 : ∑ l : Fin 8, dualD12NoF0 5 l * g 5 l.val = -129 * g 5 5 - 1170 * g 5 6 := by
    rw [Fin.sum_univ_eight]
    change 0 * g 5 0 + 0 * g 5 1 + 0 * g 5 2 + 0 * g 5 3 + 0 * g 5 4 + -129 * g 5 5 + -1170 * g 5 6 + 0 * g 5 7 = _
    ring
  have hr6 : ∑ l : Fin 8, dualD12NoF0 6 l * g 6 l.val =
      15156 * g 6 0 - 863 * g 6 2 - 774 * g 6 3 + 10089 * g 6 6 - 17697 * g 6 7 := by
    rw [Fin.sum_univ_eight]
    change 15156 * g 6 0 + 0 * g 6 1 + -863 * g 6 2 + -774 * g 6 3 + 0 * g 6 4 + 0 * g 6 5 + 10089 * g 6 6 + -17697 * g 6 7 = _
    ring
  rw [Fin.sum_univ_seven]
  change (∑ l : Fin 8, dualD12NoF0 0 l * g 0 l.val) + (∑ l : Fin 8, dualD12NoF0 1 l * g 1 l.val) +
    (∑ l : Fin 8, dualD12NoF0 2 l * g 2 l.val) + (∑ l : Fin 8, dualD12NoF0 3 l * g 3 l.val) +
    (∑ l : Fin 8, dualD12NoF0 4 l * g 4 l.val) + (∑ l : Fin 8, dualD12NoF0 5 l * g 5 l.val) +
    (∑ l : Fin 8, dualD12NoF0 6 l * g 6 l.val) = _
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6]; ring

private lemma sum_fin7_fin8_dualD12NoF1 (g : ℕ → ℕ → ℤ) :
    ∑ k : Fin 7, ∑ l : Fin 8, dualD12NoF1 k l * g k.val l.val =
    -9810 * g 0 0 + 1560 * g 0 1 - 135 * g 0 2 + 18 * g 0 4 - 256 * g 0 7 +
    3339 * g 1 0 - 330 * g 1 1 - 711 * g 2 0 + 4 * g 2 7 +
    21 * g 3 1 + 9 * g 3 2 + 49 * g 3 7 - 9 * g 4 6 -
    3 * g 5 4 - 154 * g 5 7 + 441 * g 6 0 - 45 * g 6 2 +
    135 * g 6 6 + 140 * g 6 7 := by
  have hr0 : ∑ l : Fin 8, dualD12NoF1 0 l * g 0 l.val =
      -9810 * g 0 0 + 1560 * g 0 1 - 135 * g 0 2 + 18 * g 0 4 - 256 * g 0 7 := by
    rw [Fin.sum_univ_eight]
    change -9810 * g 0 0 + 1560 * g 0 1 + -135 * g 0 2 + 0 * g 0 3 + 18 * g 0 4 + 0 * g 0 5 + 0 * g 0 6 + -256 * g 0 7 = _
    ring
  have hr1 : ∑ l : Fin 8, dualD12NoF1 1 l * g 1 l.val = 3339 * g 1 0 - 330 * g 1 1 := by
    rw [Fin.sum_univ_eight]
    change 3339 * g 1 0 + -330 * g 1 1 + 0 * g 1 2 + 0 * g 1 3 + 0 * g 1 4 + 0 * g 1 5 + 0 * g 1 6 + 0 * g 1 7 = _
    ring
  have hr2 : ∑ l : Fin 8, dualD12NoF1 2 l * g 2 l.val = -711 * g 2 0 + 4 * g 2 7 := by
    rw [Fin.sum_univ_eight]
    change -711 * g 2 0 + 0 * g 2 1 + 0 * g 2 2 + 0 * g 2 3 + 0 * g 2 4 + 0 * g 2 5 + 0 * g 2 6 + 4 * g 2 7 = _
    ring
  have hr3 : ∑ l : Fin 8, dualD12NoF1 3 l * g 3 l.val = 21 * g 3 1 + 9 * g 3 2 + 49 * g 3 7 := by
    rw [Fin.sum_univ_eight]
    change 0 * g 3 0 + 21 * g 3 1 + 9 * g 3 2 + 0 * g 3 3 + 0 * g 3 4 + 0 * g 3 5 + 0 * g 3 6 + 49 * g 3 7 = _
    ring
  have hr4 : ∑ l : Fin 8, dualD12NoF1 4 l * g 4 l.val = -9 * g 4 6 := by
    rw [Fin.sum_univ_eight]
    change 0 * g 4 0 + 0 * g 4 1 + 0 * g 4 2 + 0 * g 4 3 + 0 * g 4 4 + 0 * g 4 5 + -9 * g 4 6 + 0 * g 4 7 = _
    ring
  have hr5 : ∑ l : Fin 8, dualD12NoF1 5 l * g 5 l.val = -3 * g 5 4 - 154 * g 5 7 := by
    rw [Fin.sum_univ_eight]
    change 0 * g 5 0 + 0 * g 5 1 + 0 * g 5 2 + 0 * g 5 3 + -3 * g 5 4 + 0 * g 5 5 + 0 * g 5 6 + -154 * g 5 7 = _
    ring
  have hr6 : ∑ l : Fin 8, dualD12NoF1 6 l * g 6 l.val =
      441 * g 6 0 - 45 * g 6 2 + 135 * g 6 6 + 140 * g 6 7 := by
    rw [Fin.sum_univ_eight]
    change 441 * g 6 0 + 0 * g 6 1 + -45 * g 6 2 + 0 * g 6 3 + 0 * g 6 4 + 0 * g 6 5 + 135 * g 6 6 + 140 * g 6 7 = _
    ring
  rw [Fin.sum_univ_seven]
  change (∑ l : Fin 8, dualD12NoF1 0 l * g 0 l.val) + (∑ l : Fin 8, dualD12NoF1 1 l * g 1 l.val) +
    (∑ l : Fin 8, dualD12NoF1 2 l * g 2 l.val) + (∑ l : Fin 8, dualD12NoF1 3 l * g 3 l.val) +
    (∑ l : Fin 8, dualD12NoF1 4 l * g 4 l.val) + (∑ l : Fin 8, dualD12NoF1 5 l * g 5 l.val) +
    (∑ l : Fin 8, dualD12NoF1 6 l * g 6 l.val) = _
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6]; ring

set_option maxHeartbeats 800000 in
/-- **Unconditional End-to-End No-Go for `D = 12, w = (3^6, 2^7)`**:
No normalized, origin-sensitive Boolean function `F : {0,1}^{13} → {0,1}` admits a real
polynomial representation of weighted degree `≤ 12` under weights `w = (3^6, 2^7)`. -/
theorem weighted_d12_no_3_6_2_7_poly_proof
    (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ)
    (hwdeg : ∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 6 then 3 else 2) * m i) ≤ 12)
    (hrep : ∀ x : Fin 13 → Bool, MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x))
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 13, F (fun j => decide (j = i)) = true) :
    False := by
  let equiv13 : Fin 13 ≃ (Fin 6 ⊕ Fin 7) :=
    { toFun := fun i => if h : i.val < 6 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 6, by omega⟩
      invFun := Sum.elim (fun a => ⟨a.val, by omega⟩) (fun b => ⟨b.val + 6, by omega⟩)
      left_inv := fun i => by
        by_cases h : i.val < 6
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; simp; omega
      right_inv := fun v => by
        cases v with
        | inl a => simp [a.isLt]
        | inr b =>
          have hnot : ¬ (b.val + 6 < 6) := by omega
          simp [hnot] }
  let F2 : (Fin 6 → Bool) → (Fin 7 → Bool) → Bool := fun x y =>
    F (fun i => Sum.elim x y (equiv13 i))
  let P2 : MvPolynomial (Fin 6 ⊕ Fin 7) ℝ := MvPolynomial.rename equiv13 P
  have hP2_deg : ∀ m ∈ P2.support, (∑ i : Fin 6, 3 * m (Sum.inl i)) + (∑ j : Fin 7, 2 * m (Sum.inr j)) ≤ 12 := by
    intro m hm; unfold P2 at hm
    have hmem : ∃ m0 ∈ P.support, Finsupp.mapDomain equiv13 m0 = m := by
      refine ⟨Finsupp.mapDomain equiv13.symm m, ?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff] at hm ⊢
        have hcomp : Finsupp.mapDomain equiv13 (Finsupp.mapDomain equiv13.symm m) = m := by
          rw [← Finsupp.mapDomain_comp, show (⇑equiv13 ∘ ⇑equiv13.symm) = id from funext equiv13.apply_symm_apply,
            Finsupp.mapDomain_id]
        have hc := MvPolynomial.coeff_rename_mapDomain equiv13 equiv13.injective P (Finsupp.mapDomain equiv13.symm m)
        rw [hcomp] at hc; rw [← hc]; exact hm
      · rw [← Finsupp.mapDomain_comp, show (⇑equiv13 ∘ ⇑equiv13.symm) = id from funext equiv13.apply_symm_apply,
          Finsupp.mapDomain_id]
    rcases hmem with ⟨m0, hm0, rfl⟩
    have hle := hwdeg m0 hm0
    have heq : (∑ i : Fin 6, 3 * (Finsupp.mapDomain equiv13 m0) (Sum.inl i)) +
        (∑ j : Fin 7, 2 * (Finsupp.mapDomain equiv13 m0) (Sum.inr j)) =
        ∑ i : Fin 13, (if i.val < 6 then 3 else 2) * m0 i := by
      have hmap : ∀ (m : Fin 13 →₀ ℕ) (i : Fin 13), (Finsupp.mapDomain equiv13 m) (equiv13 i) = m i := by
        intro m; induction m using Finsupp.induction with
        | zero => intro i; simp
        | single_add a b f _ _ ih =>
          intro i; rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih i]
          simp [Finsupp.single_apply, equiv13.injective.eq_iff]
      have hsum := (Fintype.sum_equiv equiv13
        (fun i : Fin 13 => (if i.val < 6 then 3 else 2) * m0 i)
        (fun v : Fin 6 ⊕ Fin 7 => (Sum.elim (fun _ => 3) (fun _ => 2) v) * (Finsupp.mapDomain equiv13 m0) v)
        (fun i => by
          rw [hmap m0 i]
          by_cases h : i.val < 6 <;> simp [equiv13, h])).symm
      rw [← hsum, Fintype.sum_sum_type]; rfl
    omega
  have hP2_rep : ∀ (x : Fin 6 → Bool) (y : Fin 7 → Bool),
      MvPolynomial.eval (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j))) P2 =
        boolToReal (F2 x y) := by
    intro x y; unfold P2 F2
    rw [MvPolynomial.eval_rename, ← hrep (fun i => Sum.elim x y (equiv13 i))]
    have hfn : (Sum.elim (fun i => boolToReal (x i)) (fun j => boolToReal (y j)) ∘ equiv13) =
        (fun i => boolToReal (Sum.elim x y (equiv13 i))) := by
      funext i; simp only [Function.comp_apply]; cases equiv13 i <;> rfl
    rw [hfn]
  have h00 : layerH67 F2 0 0 = 1 := by
    rw [layerH67_00]; unfold F2
    have : (fun i : Fin 13 => Sum.elim (fun _ : Fin 6 => false) (fun _ : Fin 7 => false) (equiv13 i)) = (fun _ => false) := by
      funext i; cases equiv13 i <;> rfl
    unfold hInt; dsimp only; rw [this, hF0]; rfl
  have h10 : layerH67 F2 1 0 = -6 := by
    apply layerH67_10; intro a; unfold F2
    have : (fun i : Fin 13 => Sum.elim (fun a' : Fin 6 => decide (a' = a)) (fun _ : Fin 7 => false) (equiv13 i)) =
        (fun i : Fin 13 => decide (i = equiv13.symm (Sum.inl a))) := by
      funext i
      have hiff : equiv13 i = Sum.inl a ↔ i = equiv13.symm (Sum.inl a) := equiv13.apply_eq_iff_eq_symm_apply
      cases hv : equiv13 i with
      | inl a' =>
        simp only [Sum.elim_inl]
        have : a' = a ↔ i = equiv13.symm (Sum.inl a) := by rw [← hiff, hv]; simp
        simp [this]
      | inr b' =>
        simp only [Sum.elim_inr]
        have hne : i ≠ equiv13.symm (Sum.inl a) := by intro h; rw [← hiff] at h; rw [hv] at h; cases h
        simp [hne]
    rw [this]; exact hF1 _
  have h01 : layerH67 F2 0 1 = -7 := by
    apply layerH67_01; intro b; unfold F2
    have : (fun i : Fin 13 => Sum.elim (fun _ : Fin 6 => false) (fun b' : Fin 7 => decide (b' = b)) (equiv13 i)) =
        (fun i : Fin 13 => decide (i = equiv13.symm (Sum.inr b))) := by
      funext i
      have hiff : equiv13 i = Sum.inr b ↔ i = equiv13.symm (Sum.inr b) := equiv13.apply_eq_iff_eq_symm_apply
      cases hv : equiv13 i with
      | inl a' =>
        simp only [Sum.elim_inl]
        have hne : i ≠ equiv13.symm (Sum.inr b) := by intro h; rw [← hiff] at h; rw [hv] at h; cases h
        simp [hne]
      | inr b' =>
        simp only [Sum.elim_inr]
        have : b' = b ↔ i = equiv13.symm (Sum.inr b) := by rw [← hiff, hv]; simp
        simp [this]
    rw [this]; exact hF1 _
  -- Dual #1: rules out `layerH67 F2 6 7 = 1`!
  have horth0 := walsh_orthogonality_d12_67 F2 P2 hP2_deg hP2_rep dualD12NoF0 dualD12NoF0_orth
  -- Dual #2: rules out `layerH67 F2 6 7 = -1`!
  have horth1 := walsh_orthogonality_d12_67 F2 P2 hP2_deg hP2_rep dualD12NoF1 dualD12NoF1_orth
  rw [sum_fin7_fin8_dualD12NoF0 (layerH67 F2)] at horth0
  rw [sum_fin7_fin8_dualD12NoF1 (layerH67 F2)] at horth1
  -- Layer bounds for all nonzero free layers
  have hb02 := abs_layerH67_le F2 0 2; have hb04 := abs_layerH67_le F2 0 4; have hb07 := abs_layerH67_le F2 0 7
  have hb11 := abs_layerH67_le F2 1 1; have hb20 := abs_layerH67_le F2 2 0; have hb27 := abs_layerH67_le F2 2 7
  have hb31 := abs_layerH67_le F2 3 1; have hb32 := abs_layerH67_le F2 3 2; have hb37 := abs_layerH67_le F2 3 7
  have hb46 := abs_layerH67_le F2 4 6; have hb54 := abs_layerH67_le F2 5 4; have hb55 := abs_layerH67_le F2 5 5
  have hb56 := abs_layerH67_le F2 5 6; have hb57 := abs_layerH67_le F2 5 7; have hb60 := abs_layerH67_le F2 6 0
  have hb62 := abs_layerH67_le F2 6 2; have hb63 := abs_layerH67_le F2 6 3; have hb66 := abs_layerH67_le F2 6 6
  norm_num [Nat.choose] at hb02 hb04 hb07 hb11 hb20 hb27 hb31 hb32 hb37 hb46 hb54 hb55 hb56 hb57 hb60 hb62 hb63 hb66
  rw [h00, h10, h01] at horth0 horth1
  have h67_pm : layerH67 F2 6 7 = 1 ∨ layerH67 F2 6 7 = -1 := by
    rw [layerH67_67]; unfold hInt; cases F2 (fun _ => true) (fun _ => true) <;> simp [boolToInt]
  rcases h67_pm with hpos | hneg
  · rw [hpos] at horth0; linarith
  · rw [hneg] at horth1; linarith

theorem weighted_d12_no_3_6_2_7_poly_raw :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 6 then 3 else 2) * m i) ≤ 12) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      False := by
  intro F P hwdeg hrep hF0 hF1
  exact weighted_d12_no_3_6_2_7_poly_proof F P hwdeg hrep hF0 hF1

end DegreeSensitivity
