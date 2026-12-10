module

public import Mathlib.Data.ZMod.Basic
public import DegreeSensitivity.P19P21CosetRigidity

@[expose] public section

/-
Copyright (c) 2026 Project A (DegreeSensitivity). All rights reserved.
Self-contained, elementary Lean 4 formalization of the Kasami–Tokura (1970)
low-weight Reed–Muller dichotomy for `0 < wt(h) < (7/4) * 2^(n - r)`,
eliminating all external coding-theory dependencies and completing the
unconditional 3-kernel M4 proofs of:
  1. `layer13_le_one_deg5_dim14`: `S_13(f) ≤ 1` for every normalized `(14, 5)` Boolean function.
  2. `full_self_dual_reduction_deg5_dim14`: `∃ normalized (14, 5) f → ∃ self-dual normalized (14, 5) F`.

No `sorry`, no `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

open scoped BigOperators

namespace DegreeSensitivity

/-! ### Part 1: `F2Vec n = Fin n → ZMod 2`, Dot Products, and Iterated Directional Derivatives -/

abbrev F2Vec (n : ℕ) := Fin n → ZMod 2

private lemma z2_two : (2 : ZMod 2) = 0 := rfl
private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma z2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by revert a; decide
private lemma z2_add_eq_zero {a b : ZMod 2} : a + b = 0 ↔ a = b := by revert a b; decide
private lemma z2_add_eq_one {a b : ZMod 2} : a + b = 1 ↔ a ≠ b := by revert a b; decide
private lemma z2_ne_add_one (a : ZMod 2) : a ≠ a + 1 := by revert a; decide
private lemma z2_add_right_cancel {a b c : ZMod 2} (h : a + b = c) : a = c + b := by revert a b c; decide
private lemma z2_eq_of_add_eq {a b c d : ZMod 2} (h : a + b = c + d) : a + c = b + d := by revert a b c d; decide
private lemma z2_four_eq {a b c d e : ZMod 2} (h : a + b + (c + d) = e) : a = b + c + d + e := by revert a b c d e; decide
private lemma z2_add_one_add (a : ZMod 2) : a + 1 + a = 1 := by revert a; decide
private lemma z2_add_or_eq (a b : ZMod 2) : a = b + 1 ∨ a = b := by revert a b; decide
private lemma z2_iff_add_cancel (x c b : ZMod 2) : x + (b + 1) = c + b + 1 ↔ x = c := by revert x c b; decide
private lemma z2_coset_sum (c0 cu cv : ZMod 2) :
    (∑ a : ZMod 2, ∑ b : ZMod 2, if c0 + a * cu + b * cv + a * b ≠ 0 then (1 : ℕ) else 0) =
      1 + if c0 + cu * cv ≠ 0 then 2 else 0 := by revert c0 cu cv; decide

private lemma f2Vec_add_self {n : ℕ} (x : F2Vec n) : x + x = 0 := by
  funext i; exact z2_add_self (x i)

private lemma f2Vec_add_cancel_right {n : ℕ} (x y : F2Vec n) : x + y + y = x := by
  rw [add_assoc, f2Vec_add_self, add_zero]

private lemma f2Vec_add_cancel_left {n : ℕ} (x y : F2Vec n) : x + (x + y) = y := by
  rw [← add_assoc, f2Vec_add_self, zero_add]

def f2Dot {n : ℕ} (a x : F2Vec n) : ZMod 2 := ∑ i : Fin n, a i * x i

private lemma f2Dot_comm {n : ℕ} (a x : F2Vec n) : f2Dot a x = f2Dot x a := by
  unfold f2Dot; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _

private lemma f2Dot_zero_left {n : ℕ} (x : F2Vec n) : f2Dot 0 x = 0 := by
  simp [f2Dot]

private lemma f2Dot_zero_right {n : ℕ} (a : F2Vec n) : f2Dot a 0 = 0 := by
  simp [f2Dot]

private lemma f2Dot_add_right {n : ℕ} (a x y : F2Vec n) :
    f2Dot a (x + y) = f2Dot a x + f2Dot a y := by
  unfold f2Dot; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; simp [mul_add]

private lemma f2Dot_add_left {n : ℕ} (a b x : F2Vec n) :
    f2Dot (a + b) x = f2Dot a x + f2Dot b x := by
  rw [f2Dot_comm, f2Dot_add_right, f2Dot_comm x a, f2Dot_comm x b]

private lemma f2Dot_smul_left {n : ℕ} (c : ZMod 2) (a x : F2Vec n) :
    f2Dot (c • a) x = c * f2Dot a x := by
  unfold f2Dot; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; simp [mul_assoc]

private lemma f2Dot_smul_right {n : ℕ} (c : ZMod 2) (a x : F2Vec n) :
    f2Dot a (c • x) = c * f2Dot a x := by
  rw [f2Dot_comm, f2Dot_smul_left, f2Dot_comm]

private lemma f2Dot_single_left {n : ℕ} (i : Fin n) (x : F2Vec n) :
    f2Dot (Pi.single i (1 : ZMod 2)) x = x i := by
  unfold f2Dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma f2Dot_single_right {n : ℕ} (a : F2Vec n) (i : Fin n) :
    f2Dot a (Pi.single i (1 : ZMod 2)) = a i := by
  rw [f2Dot_comm, f2Dot_single_left]

private lemma f2Dot_sum_left {n m : ℕ} (f : Fin m → F2Vec n) (x : F2Vec n) :
    f2Dot (∑ k : Fin m, f k) x = ∑ k : Fin m, f2Dot (f k) x := by
  unfold f2Dot
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma f2Vec_eq_sum_single {n : ℕ} (x : F2Vec n) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Any additive map `L : F2Vec n → ZMod 2` equals `f2Dot a` where `a i = L (Pi.single i 1)`. -/
private lemma f2_additive_eq_dot {n : ℕ} (L : F2Vec n → ZMod 2)
    (hL0 : L 0 = 0) (hLadd : ∀ x y, L (x + y) = L x + L y) (x : F2Vec n) :
    L x = f2Dot (fun i => L (Pi.single i 1)) x := by
  unfold f2Dot
  have hsum : ∀ s : Finset (Fin n),
      L (∑ i ∈ s, x i • Pi.single i (1 : ZMod 2)) = ∑ i ∈ s, L (Pi.single i 1) * x i := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using hL0
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, hLadd, ih, Finset.sum_insert hi]
        congr 1
        rcases z2_eq_zero_or_one (x i) with hxi | hxi
        · simp [hxi, hL0]
        · simp [hxi]
  rw [← hsum Finset.univ, ← f2Vec_eq_sum_single x]

/-- Directional derivative over `F_2`: `(D_v h)(x) = h(x + v) + h(x)`. -/
def f2Deriv {n : ℕ} (v : F2Vec n) (h : F2Vec n → ZMod 2) : F2Vec n → ZMod 2 :=
  fun x => h (x + v) + h x

/-- Coordinate-free Reed–Muller degree bound `deg_{F_2}(h) ≤ r` via iterated derivatives. -/
def rmDegLe {n : ℕ} : ℕ → (F2Vec n → ZMod 2) → Prop
  | 0, h => ∀ x y, h x = h y
  | r + 1, h => ∀ v, rmDegLe r (f2Deriv v h)

private lemma rmDegLe_mono {n : ℕ} : ∀ {r : ℕ} {h : F2Vec n → ZMod 2},
    rmDegLe r h → rmDegLe (r + 1) h
  | 0, h, h0 => fun v x y => by
      simp only [f2Deriv, h0 (x + v) 0, h0 x 0, h0 (y + v) 0, h0 y 0]
  | r + 1, h, hr => fun v => rmDegLe_mono (hr v)

private lemma rmDegLe_add {n : ℕ} : ∀ {r : ℕ} {h₁ h₂ : F2Vec n → ZMod 2},
    rmDegLe r h₁ → rmDegLe r h₂ → rmDegLe r (fun x => h₁ x + h₂ x)
  | 0, h₁, h₂, h1, h2 => fun x y => by dsimp only; rw [h1 x y, h2 x y]
  | r + 1, h₁, h₂, h1, h2 => fun v => by
      have heq : f2Deriv v (fun x => h₁ x + h₂ x) = fun x => f2Deriv v h₁ x + f2Deriv v h₂ x := by
        funext x; simp only [f2Deriv]; ring
      rw [heq]; exact rmDegLe_add (h1 v) (h2 v)

private lemma rmDegLe_const {n : ℕ} (r : ℕ) (c : ZMod 2) :
    rmDegLe r (fun _ : F2Vec n => c) := by
  induction r with
  | zero => intro _ _; rfl
  | succ r ih => exact rmDegLe_mono ih

private lemma rmDegLe_comp_affine {n m : ℕ} (L : F2Vec m → F2Vec n) (c : F2Vec n)
    (hL : ∀ x y, L (x + y) = L x + L y) :
    ∀ {r : ℕ} {h : F2Vec n → ZMod 2}, rmDegLe r h → rmDegLe r (fun y => h (L y + c))
  | 0, h, h0 => fun x y => h0 _ _
  | r + 1, h, hr => fun v => by
      have heq : f2Deriv v (fun y => h (L y + c)) = fun y => f2Deriv (L v) h (L y + c) := by
        funext y; simp only [f2Deriv, hL y v]; congr 2; abel
      rw [heq]; exact rmDegLe_comp_affine L c hL (hr (L v))

/-- Hamming weight `|{x ∈ F_2^n : h(x) ≠ 0}|`. -/
def f2Wt {n : ℕ} (h : F2Vec n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x : F2Vec n => h x ≠ 0)).card

private lemma f2Wt_eq_zero_iff {n : ℕ} (h : F2Vec n → ZMod 2) :
    f2Wt h = 0 ↔ ∀ x, h x = 0 := by
  unfold f2Wt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

private lemma f2Wt_pos_iff {n : ℕ} (h : F2Vec n → ZMod 2) :
    0 < f2Wt h ↔ ∃ x, h x ≠ 0 := by
  unfold f2Wt
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

private lemma f2Wt_add_mod2 {n : ℕ} (h₁ h₂ : F2Vec n → ZMod 2) :
    f2Wt (fun x => h₁ x + h₂ x) +
      2 * (Finset.univ.filter (fun x : F2Vec n => h₁ x ≠ 0 ∧ h₂ x ≠ 0)).card =
    f2Wt h₁ + f2Wt h₂ := by
  unfold f2Wt
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rcases z2_eq_zero_or_one (h₁ x) with h1 | h1 <;> rcases z2_eq_zero_or_one (h₂ x) with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, z2_add_self]

/-! ### Part 2: Linear Independence & Affine Hyperplane Embeddings via `Fin.insertNth` -/

def LinIndep {n r : ℕ} (vs : Fin r → F2Vec n) : Prop :=
  ∀ μ : F2Vec r, (∑ k : Fin r, μ k • vs k) = 0 → μ = 0

def HasAffSupp {n k : ℕ} (h : F2Vec n → ZMod 2) : Prop :=
  ∃ (vs : Fin k → F2Vec n) (c : F2Vec k), LinIndep vs ∧ ∀ x, h x ≠ 0 → ∀ j, f2Dot (vs j) x = c j

def EqAffSubspace {n k : ℕ} (h : F2Vec n → ZMod 2) : Prop :=
  ∃ (vs : Fin k → F2Vec n) (c : F2Vec k), LinIndep vs ∧ ∀ x, h x ≠ 0 ↔ ∀ j, f2Dot (vs j) x = c j

/-- Embed `y : F2Vec n` into the affine hyperplane `{x : F2Vec (n + 1) | f2Dot a x = b}`
by solving for coordinate `i₀` (where `a i₀ = 1`). -/
def hpEmbed {n : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) (b : ZMod 2) (y : F2Vec n) :
    F2Vec (n + 1) :=
  Fin.insertNth i₀ (b + ∑ j : Fin n, a (i₀.succAbove j) * y j) y

def hpProj {n : ℕ} (i₀ : Fin (n + 1)) (x : F2Vec (n + 1)) : F2Vec n :=
  fun j => x (i₀.succAbove j)

private lemma hpProj_hpEmbed {n : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) (b : ZMod 2)
    (y : F2Vec n) : hpProj i₀ (hpEmbed a i₀ b y) = y := by
  funext j; simp [hpProj, hpEmbed, Fin.insertNth_apply_succAbove]

private lemma hpEmbed_zero_zero {n : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) :
    hpEmbed a i₀ 0 0 = 0 := by
  funext i
  by_cases hi : i = i₀
  · rw [hi]; simp [hpEmbed, Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [hpEmbed, Fin.insertNth_apply_succAbove]

private lemma f2Dot_hpEmbed {n : ℕ} {a : F2Vec (n + 1)} {i₀ : Fin (n + 1)} (ha : a i₀ = 1)
    (b : ZMod 2) (y : F2Vec n) : f2Dot a (hpEmbed a i₀ b y) = b := by
  unfold f2Dot
  rw [Fin.sum_univ_succAbove _ i₀]
  simp only [hpEmbed, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ha, one_mul]
  rw [add_assoc, z2_add_self, add_zero]

private lemma hpEmbed_hpProj {n : ℕ} {a : F2Vec (n + 1)} {i₀ : Fin (n + 1)} (ha : a i₀ = 1)
    {b : ZMod 2} {x : F2Vec (n + 1)} (hx : f2Dot a x = b) :
    hpEmbed a i₀ b (hpProj i₀ x) = x := by
  funext i
  by_cases hi : i = i₀
  · rw [hi]
    simp only [hpEmbed, hpProj, Fin.insertNth_apply_same]
    have hsum : f2Dot a x = a i₀ * x i₀ + ∑ j : Fin n, a (i₀.succAbove j) * x (i₀.succAbove j) :=
      Fin.sum_univ_succAbove (fun k => a k * x k) i₀
    rw [ha, one_mul] at hsum
    rw [← hx, hsum, add_assoc, z2_add_self, add_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [hpEmbed, hpProj, Fin.insertNth_apply_succAbove]

private lemma hpEmbed_add {n : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) (b : ZMod 2)
    (y v : F2Vec n) : hpEmbed a i₀ b (y + v) = hpEmbed a i₀ b y + hpEmbed a i₀ 0 v := by
  funext i
  by_cases hi : i = i₀
  · rw [hi]
    simp only [hpEmbed, Pi.add_apply, Fin.insertNth_apply_same, zero_add]
    have : ∑ j : Fin n, a (i₀.succAbove j) * (y j + v j) =
        (∑ j : Fin n, a (i₀.succAbove j) * y j) + ∑ j : Fin n, a (i₀.succAbove j) * v j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this, add_assoc]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [hpEmbed, Fin.insertNth_apply_succAbove]

private lemma hpEmbed_eq_add_const {n : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) (b : ZMod 2)
    (y : F2Vec n) : hpEmbed a i₀ b y = hpEmbed a i₀ 0 y + b • Pi.single i₀ (1 : ZMod 2) := by
  funext i
  by_cases hi : i = i₀
  · rw [hi]; simp [hpEmbed, Fin.insertNth_apply_same, add_comm]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [hpEmbed, Fin.insertNth_apply_succAbove]

private lemma hpEmbed_flip {n : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) (b : ZMod 2)
    (y : F2Vec n) : hpEmbed a i₀ b y + Pi.single i₀ (1 : ZMod 2) = hpEmbed a i₀ (b + 1) y := by
  funext i
  by_cases hi : i = i₀
  · rw [hi]; simp [hpEmbed, Fin.insertNth_apply_same]; ring
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [hpEmbed, Fin.insertNth_apply_succAbove]

/-- Pull back a linear functional `f2Dot w ·` along `hpEmbed a i₀ b`:
`f2Dot w (hpEmbed a i₀ b y) = f2Dot w' y + b * w i₀`. -/
private lemma f2Dot_comp_hpEmbed {n : ℕ} (w a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) (b : ZMod 2)
    (y : F2Vec n) :
    f2Dot w (hpEmbed a i₀ b y) =
      f2Dot (fun j => f2Dot w (hpEmbed a i₀ 0 (Pi.single j 1))) y + b * w i₀ := by
  rw [hpEmbed_eq_add_const, f2Dot_add_right, f2Dot_smul_right, f2Dot_single_right]
  congr 1
  exact f2_additive_eq_dot (fun z => f2Dot w (hpEmbed a i₀ 0 z))
    (by rw [hpEmbed_zero_zero, f2Dot_zero_right])
    (fun z₁ z₂ => by rw [hpEmbed_add, f2Dot_add_right]) y

private lemma rmDegLe_comp_hpEmbed {n r : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1)) (b : ZMod 2)
    {h : F2Vec (n + 1) → ZMod 2} (hdeg : rmDegLe r h) :
    rmDegLe r (fun y => h (hpEmbed a i₀ b y)) := by
  have heq : (fun y => h (hpEmbed a i₀ b y)) =
      fun y => h (hpEmbed a i₀ 0 y + b • Pi.single i₀ (1 : ZMod 2)) := by
    funext y; rw [hpEmbed_eq_add_const]
  rw [heq]
  exact rmDegLe_comp_affine (hpEmbed a i₀ 0) (b • Pi.single i₀ (1 : ZMod 2))
    (fun x y => hpEmbed_add a i₀ 0 x y) hdeg

/-- **Degree drop on vanishing hyperplane**: if `h` has degree `≤ r + 1` and vanishes on
`{f2Dot a x = b + 1}`, then its restriction to `{f2Dot a x = b}` has degree `≤ r`! -/
private lemma rmDegLe_vanish_hyperplane {n r : ℕ} {a : F2Vec (n + 1)} {i₀ : Fin (n + 1)}
    (ha : a i₀ = 1) (b : ZMod 2) {h : F2Vec (n + 1) → ZMod 2} (hdeg : rmDegLe (r + 1) h)
    (hvan : ∀ x, f2Dot a x = b + 1 → h x = 0) :
    rmDegLe r (fun y => h (hpEmbed a i₀ b y)) := by
  have heq : (fun y => h (hpEmbed a i₀ b y)) =
      fun y => f2Deriv (Pi.single i₀ (1 : ZMod 2)) h (hpEmbed a i₀ b y) := by
    funext y
    simp only [f2Deriv, hpEmbed_flip]
    rw [hvan _ (f2Dot_hpEmbed ha (b + 1) y), zero_add]
  rw [heq]
  exact rmDegLe_comp_hpEmbed a i₀ b (hdeg (Pi.single i₀ 1))

/-- Weight splitting across any affine hyperplane `{f2Dot a x = 0} ⊔ {f2Dot a x = 1}`. -/
private lemma f2Wt_split_hyperplane {n : ℕ} {a : F2Vec (n + 1)} {i₀ : Fin (n + 1)}
    (ha : a i₀ = 1) (h : F2Vec (n + 1) → ZMod 2) :
    f2Wt h = f2Wt (fun y => h (hpEmbed a i₀ 0 y)) + f2Wt (fun y => h (hpEmbed a i₀ 1 y)) := by
  have hpart :
      (Finset.univ.filter (fun x : F2Vec (n + 1) => h x ≠ 0)).card =
        (Finset.univ.filter (fun x : F2Vec (n + 1) => h x ≠ 0 ∧ f2Dot a x = 0)).card +
        (Finset.univ.filter (fun x : F2Vec (n + 1) => h x ≠ 0 ∧ f2Dot a x = 1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases z2_eq_zero_or_one (f2Dot a x) with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [Finset.disjoint_left]; intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2.2
      have h1 := (Finset.mem_filter.mp hx1).2.2
      rw [h0] at h1; exact absurd h1 (by decide)
  have hbij : ∀ b : ZMod 2,
      (Finset.univ.filter (fun x : F2Vec (n + 1) => h x ≠ 0 ∧ f2Dot a x = b)).card =
        f2Wt (fun y => h (hpEmbed a i₀ b y)) := by
    intro b; unfold f2Wt; symm
    apply Finset.card_bij (fun y _ => hpEmbed a i₀ b y)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, f2Dot_hpEmbed ha b y⟩
    · intro y₁ _ y₂ _ hEq
      have := congrArg (hpProj i₀) hEq
      rwa [hpProj_hpEmbed, hpProj_hpEmbed] at this
    · intro x hx
      obtain ⟨_, hne, hdot⟩ := Finset.mem_filter.mp hx
      refine ⟨hpProj i₀ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpEmbed_hpProj ha hdot⟩
      dsimp only; rwa [hpEmbed_hpProj ha hdot]
  change (Finset.univ.filter (fun x : F2Vec (n + 1) => h x ≠ 0)).card = _
  rw [hpart, hbij 0, hbij 1]

/-- Lift a vector `v : F2Vec n` to `F2Vec (n + 1)` by inserting `0` at coordinate `i₀`. -/
def hpLiftVec {n : ℕ} (i₀ : Fin (n + 1)) (v : F2Vec n) : F2Vec (n + 1) :=
  Fin.insertNth i₀ (0 : ZMod 2) v

private lemma f2Dot_hpLiftVec_hpEmbed {n : ℕ} (a : F2Vec (n + 1)) (i₀ : Fin (n + 1))
    (b : ZMod 2) (v y : F2Vec n) :
    f2Dot (hpLiftVec i₀ v) (hpEmbed a i₀ b y) = f2Dot v y := by
  unfold f2Dot
  rw [Fin.sum_univ_succAbove _ i₀]
  simp [hpLiftVec, hpEmbed, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma f2Dot_hpLiftVec {n : ℕ} (i₀ : Fin (n + 1)) (v : F2Vec n) (x : F2Vec (n + 1)) :
    f2Dot (hpLiftVec i₀ v) x = f2Dot v (hpProj i₀ x) := by
  unfold f2Dot hpProj
  rw [Fin.sum_univ_succAbove _ i₀]
  simp [hpLiftVec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma linIndep_cons_hyperplane {n k : ℕ} {a : F2Vec (n + 1)} {i₀ : Fin (n + 1)}
    (ha : a i₀ = 1) {vs : Fin k → F2Vec n} (hli : LinIndep vs) :
    LinIndep (Fin.cons a (fun j => hpLiftVec i₀ (vs j))) := by
  intro μ hsum
  have hi0 : μ 0 = 0 := by
    have h0 := congrFun hsum i₀
    rw [Finset.sum_apply, Fin.sum_univ_succ] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, ha, mul_one,
      hpLiftVec, Fin.insertNth_apply_same, mul_zero, Finset.sum_const_zero, add_zero,
      Pi.zero_apply] at h0
    exact h0
  have htail : (fun j : Fin k => μ j.succ) = 0 := by
    apply hli
    funext idx
    have hi := congrFun hsum (i₀.succAbove idx)
    rw [Finset.sum_apply, Fin.sum_univ_succ] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, hi0, zero_mul, zero_add,
      hpLiftVec, Fin.insertNth_apply_succAbove, Pi.zero_apply] at hi
    simpa [Finset.sum_apply] using hi
  funext j
  refine Fin.cases hi0 (fun m => ?_) j
  exact congrFun htail m

private lemma linIndep_lift_nonzero {n r : ℕ} {i₀ : Fin (n + 1)} {vs : Fin r → F2Vec n}
    (hli : LinIndep vs) {μ : F2Vec r} (hμ : μ ≠ 0) :
    (∑ k : Fin r, μ k • hpLiftVec i₀ (vs k)) ≠ 0 := by
  intro h0
  apply hμ
  apply hli
  funext idx
  have hi := congrFun h0 (i₀.succAbove idx)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpLiftVec,
    Fin.insertNth_apply_succAbove, Pi.zero_apply] at hi ⊢
  exact hi

/-! ### Part 3: Minimum Distance and Parity of Reed–Muller Codewords -/

private lemma rm_deg0_wt {n : ℕ} {h : F2Vec n → ZMod 2} (h0 : rmDegLe 0 h) :
    f2Wt h = 0 ∨ f2Wt h = 2 ^ n := by
  rcases z2_eq_zero_or_one (h 0) with hc | hc
  · left; rw [f2Wt_eq_zero_iff]; intro x; rw [h0 x 0, hc]
  · right; unfold f2Wt
    have : Finset.univ.filter (fun x : F2Vec n => h x ≠ 0) = Finset.univ := by
      ext x; simp [h0 x 0, hc]
    rw [this, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma rm_deg1_affine {n : ℕ} {h : F2Vec n → ZMod 2} (h1 : rmDegLe 1 h) :
    ∃ a : F2Vec n, ∀ x : F2Vec n, h x = f2Dot a x + h 0 := by
  have hlin : ∀ u w : F2Vec n, f2Deriv (u + w) h 0 = f2Deriv u h 0 + f2Deriv w h 0 := by
    intro u w
    have h1' := h1 u w 0
    simp only [f2Deriv, zero_add] at h1' ⊢
    rw [add_comm w u] at h1'
    have : h (u + w) + h 0 = (h u + h 0) + (h w + h 0) := by
      generalize h (u + w) = a, h w = b, h u = c, h 0 = d at h1' ⊢
      revert a b c d h1'; decide
    exact this
  let a : F2Vec n := fun i => f2Deriv (Pi.single i 1) h 0
  refine ⟨a, fun x => ?_⟩
  have hdot : f2Deriv x h 0 = f2Dot a x :=
    f2_additive_eq_dot (fun v => f2Deriv v h 0) (by simp [f2Deriv, z2_add_self]) hlin x
  simp only [f2Deriv, zero_add] at hdot
  exact z2_add_right_cancel hdot

private lemma rm_deg1_wt {n : ℕ} {h : F2Vec n → ZMod 2} (h1 : rmDegLe 1 h) :
    f2Wt h = 0 ∨ f2Wt h = 2 ^ n ∨ (1 ≤ n ∧ f2Wt h = 2 ^ (n - 1)) := by
  obtain ⟨a, ha_eq⟩ := rm_deg1_affine h1
  by_cases ha0 : a = 0
  · have h0 : rmDegLe 0 h := fun x y => by rw [ha_eq x, ha_eq y, ha0, f2Dot_zero_left, f2Dot_zero_left]
    rcases rm_deg0_wt h0 with hz | hf
    · exact Or.inl hz
    · exact Or.inr (Or.inl hf)
  · have hex_i : ∃ i₀ : Fin n, a i₀ = 1 := by
      by_contra hall; push Not at hall; apply ha0; funext i
      rcases z2_eq_zero_or_one (a i) with h0 | h1'; exact h0; exact absurd h1' (hall i)
    obtain ⟨i₀, hi₀⟩ := hex_i
    cases n with
    | zero => exact Fin.elim0 i₀
    | succ m =>
        rw [f2Wt_split_hyperplane hi₀ h]
        have h0_c : ∀ y : F2Vec m, h (hpEmbed a i₀ 0 y) = h 0 := by
          intro y; rw [ha_eq, f2Dot_hpEmbed hi₀ 0 y, zero_add]
        have h1_c : ∀ y : F2Vec m, h (hpEmbed a i₀ 1 y) = 1 + h 0 := by
          intro y; rw [ha_eq, f2Dot_hpEmbed hi₀ 1 y]
        right; right; refine ⟨by omega, ?_⟩
        rcases z2_eq_zero_or_one (h 0) with hc | hc
        · have w0 : f2Wt (fun y => h (hpEmbed a i₀ 0 y)) = 0 := by
            rw [f2Wt_eq_zero_iff]; intro y; rw [h0_c y, hc]
          have w1 : f2Wt (fun y => h (hpEmbed a i₀ 1 y)) = 2 ^ m := by
            unfold f2Wt
            have : Finset.univ.filter (fun y : F2Vec m => h (hpEmbed a i₀ 1 y) ≠ 0) = Finset.univ := by
              ext y; simp [h1_c y, hc]
            rw [this, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          simp [w0, w1]
        · have w0 : f2Wt (fun y => h (hpEmbed a i₀ 0 y)) = 2 ^ m := by
            unfold f2Wt
            have : Finset.univ.filter (fun y : F2Vec m => h (hpEmbed a i₀ 0 y) ≠ 0) = Finset.univ := by
              ext y; simp [h0_c y, hc]
            rw [this, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          have w1 : f2Wt (fun y => h (hpEmbed a i₀ 1 y)) = 0 := by
            rw [f2Wt_eq_zero_iff]; intro y; rw [h1_c y, hc]; decide
          simp [w0, w1]

/-- **Minimum Distance of `RM(r, n)`**: every nonzero `h` with `rmDegLe r h` has `2^(n-r) ≤ f2Wt h`. -/
theorem rm_min_weight :
    ∀ {n r : ℕ} {h : F2Vec n → ZMod 2}, r ≤ n → rmDegLe r h → 0 < f2Wt h → 2 ^ (n - r) ≤ f2Wt h
  | 0, r, h, hrn, _, hpos => by
      have : r = 0 := by omega
      subst this; simp only [Nat.sub_zero, pow_zero]; omega
  | n + 1, 0, h, _, hdeg, hpos => by
      rcases rm_deg0_wt hdeg with hz | hf
      · omega
      · rw [hf]; simp
  | n + 1, r + 1, h, hrn, hdeg, hpos => by
      let a : F2Vec (n + 1) := Pi.single (0 : Fin (n + 1)) (1 : ZMod 2)
      have ha : a 0 = 1 := by simp [a]
      let h0 : F2Vec n → ZMod 2 := fun y => h (hpEmbed a 0 0 y)
      let h1 : F2Vec n → ZMod 2 := fun y => h (hpEmbed a 0 1 y)
      have hsp : f2Wt h = f2Wt h0 + f2Wt h1 := f2Wt_split_hyperplane ha h
      by_cases hw0 : f2Wt h0 = 0
      · have hvan : ∀ x, f2Dot a x = 1 + 1 → h x = 0 := by
          intro x hx
          have hx0 : f2Dot a x = 0 := by simpa [z2_add_self] using hx
          rw [← hpEmbed_hpProj ha hx0]
          exact (f2Wt_eq_zero_iff h0).mp hw0 (hpProj 0 x)
        have hd1 : rmDegLe r h1 := rmDegLe_vanish_hyperplane ha 1 hdeg hvan
        have := rm_min_weight (by omega : r ≤ n) hd1 (by omega : 0 < f2Wt h1)
        have hsub : (n + 1) - (r + 1) = n - r := by omega
        rw [hsub, hsp, hw0, zero_add]; exact this
      · by_cases hw1 : f2Wt h1 = 0
        · have hvan : ∀ x, f2Dot a x = 0 + 1 → h x = 0 := by
            intro x hx
            have hx1 : f2Dot a x = 1 := by simpa using hx
            rw [← hpEmbed_hpProj ha hx1]
            exact (f2Wt_eq_zero_iff h1).mp hw1 (hpProj 0 x)
          have hd0 : rmDegLe r h0 := rmDegLe_vanish_hyperplane ha 0 hdeg hvan
          have := rm_min_weight (by omega : r ≤ n) hd0 (by omega : 0 < f2Wt h0)
          have hsub : (n + 1) - (r + 1) = n - r := by omega
          rw [hsub, hsp, hw1, add_zero]; exact this
        · by_cases hlt : r + 1 ≤ n
          · have hw0_pos : 0 < f2Wt h0 := Nat.pos_of_ne_zero hw0
            have hw1_pos : 0 < f2Wt h1 := Nat.pos_of_ne_zero hw1
            have d0 := rm_min_weight hlt (rmDegLe_comp_hpEmbed a 0 0 hdeg) hw0_pos
            have d1 := rm_min_weight hlt (rmDegLe_comp_hpEmbed a 0 1 hdeg) hw1_pos
            have hpow : 2 ^ ((n + 1) - (r + 1)) = 2 ^ (n - (r + 1)) + 2 ^ (n - (r + 1)) := by
              have : (n + 1) - (r + 1) = (n - (r + 1)) + 1 := by omega
              rw [this, pow_succ]; ring
            dsimp only [h0, h1] at hsp
            omega
          · have heq : (n + 1) - (r + 1) = 0 := by omega
            rw [heq, pow_zero]; omega

/-- **Parity of `RM(n, n + 1)`**: every degree `≤ n` Boolean function on `n + 1` bits has EVEN weight. -/
private lemma rm_even_weight_of_deg_lt_n :
    ∀ {n : ℕ} {h : F2Vec (n + 1) → ZMod 2}, rmDegLe n h → Even (f2Wt h)
  | 0, h, hdeg => by
      rcases rm_deg0_wt hdeg with hz | hf
      · rw [hz]; exact ⟨0, rfl⟩
      · rw [hf]; exact ⟨1, by norm_num⟩
  | n + 1, h, hdeg => by
      let a : F2Vec (n + 2) := Pi.single (0 : Fin (n + 2)) (1 : ZMod 2)
      have ha : a 0 = 1 := by simp [a]
      let h0 : F2Vec (n + 1) → ZMod 2 := fun y => h (hpEmbed a 0 0 y)
      let h1 : F2Vec (n + 1) → ZMod 2 := fun y => h (hpEmbed a 0 1 y)
      have hsp : f2Wt h = f2Wt h0 + f2Wt h1 := f2Wt_split_hyperplane ha h
      have hdiff_eq : (fun y => h0 y + h1 y) =
          fun y => f2Deriv (Pi.single 0 (1 : ZMod 2)) h (hpEmbed a 0 0 y) := by
        funext y
        simp only [h0, h1, f2Deriv, hpEmbed_flip, zero_add]
        exact add_comm _ _
      have hd : rmDegLe n (fun y => h0 y + h1 y) := by
        rw [hdiff_eq]; exact rmDegLe_comp_hpEmbed a 0 0 (hdeg (Pi.single 0 1))
      obtain ⟨k, hk⟩ := rm_even_weight_of_deg_lt_n hd
      have hm := f2Wt_add_mod2 h0 h1
      rw [hk] at hm
      refine ⟨k + (Finset.univ.filter (fun x : F2Vec (n + 1) => h0 x ≠ 0 ∧ h1 x ≠ 0)).card, ?_⟩
      omega

/-! ### Part 4: Elementary `n = r` and `n = r + 1` Subspace Characterizations -/

private lemma eqAffSubspace_of_wt_one {n : ℕ} {h : F2Vec n → ZMod 2} (hw : f2Wt h = 1) :
    EqAffSubspace (k := n) h := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hw
  refine ⟨fun k => Pi.single k (1 : ZMod 2), x₀, ?_, ?_⟩
  · intro μ hsum; funext k
    have hk := congrFun hsum k
    rw [Finset.sum_apply, Finset.sum_eq_single k] at hk
    · simpa using hk
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  · intro x
    have hmem : x ∈ Finset.univ.filter (fun y : F2Vec n => h y ≠ 0) ↔ x = x₀ := by
      rw [hx₀, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem]
    constructor
    · intro hx j; rw [hx]; exact f2Dot_single_left j x₀
    · intro hall; funext j; simpa [f2Dot_single_left] using hall j

private lemma eqAffSubspace_of_wt_two {r : ℕ} {h : F2Vec (r + 1) → ZMod 2} (hw : f2Wt h = 2) :
    EqAffSubspace (k := r) h := by
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hw
  have hex : ∃ i₀ : Fin (r + 1), p i₀ ≠ q i₀ := by
    by_contra hall; push Not at hall; exact hpq (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let vs : Fin r → F2Vec (r + 1) := fun j =>
    Pi.single (i₀.succAbove j) (1 : ZMod 2) +
      (p (i₀.succAbove j) + q (i₀.succAbove j)) • Pi.single i₀ (1 : ZMod 2)
  let c : F2Vec r := fun j => f2Dot (vs j) p
  refine ⟨vs, c, ?_, ?_⟩
  · intro μ hsum; funext j
    have hj := congrFun hsum (i₀.succAbove j)
    rw [Finset.sum_apply, Finset.sum_eq_single j] at hj
    · simp only [Pi.smul_apply, smul_eq_mul, vs, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Fin.succAbove_ne i₀ j), mul_zero, add_zero, mul_one, Pi.zero_apply] at hj
      exact hj
    · intro m _ hmj
      simp only [Pi.smul_apply, smul_eq_mul, vs, Pi.add_apply,
        Pi.single_eq_of_ne (fun h' => hmj ((Fin.succAbove_right_injective h').symm)),
        Pi.single_eq_of_ne (Fin.succAbove_ne i₀ j), mul_zero, add_zero]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · intro x
    have hmem : x ∈ Finset.univ.filter (fun y : F2Vec (r + 1) => h y ≠ 0) ↔ x = p ∨ x = q := by
      rw [hset]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem]
    have hdot_v : ∀ (j : Fin r) (y : F2Vec (r + 1)),
        f2Dot (vs j) y = y (i₀.succAbove j) + (p (i₀.succAbove j) + q (i₀.succAbove j)) * y i₀ := by
      intro j y
      simp only [vs, f2Dot_add_left, f2Dot_smul_left, f2Dot_single_left]
    have hpq_i0 : p i₀ + q i₀ = 1 := z2_add_eq_one.mpr hi₀
    have hdot_q : ∀ j : Fin r, f2Dot (vs j) q = c j := by
      intro j; dsimp only [c]; rw [hdot_v, hdot_v, ← z2_add_eq_zero]
      calc q (i₀.succAbove j) + (p (i₀.succAbove j) + q (i₀.succAbove j)) * q i₀ +
            (p (i₀.succAbove j) + (p (i₀.succAbove j) + q (i₀.succAbove j)) * p i₀)
          = (p (i₀.succAbove j) + q (i₀.succAbove j)) * (1 + (p i₀ + q i₀)) := by ring
        _ = (p (i₀.succAbove j) + q (i₀.succAbove j)) * (1 + 1) := by rw [hpq_i0]
        _ = 0 := by rw [z2_add_self, mul_zero]
    constructor
    · rintro (rfl | rfl)
      · intro j; rfl
      · exact hdot_q
    · intro hall
      rcases z2_eq_zero_or_one (x i₀ + p i₀) with hxp | hxp
      · left; funext i
        have hxi0 : x i₀ = p i₀ := z2_add_eq_zero.mp hxp
        by_cases hi : i = i₀
        · rw [hi]; exact hxi0
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have hj := hall j
          dsimp only [c] at hj
          rw [hdot_v, hdot_v, hxi0] at hj
          have := z2_add_right_cancel hj
          rwa [add_assoc, z2_add_self, add_zero] at this
      · right; funext i
        have hxi0 : x i₀ = q i₀ := by
          have : x i₀ + q i₀ = (x i₀ + p i₀) + (p i₀ + q i₀) := by
            rw [add_assoc, ← add_assoc (p i₀), z2_add_self, zero_add]
          rw [hxp, hpq_i0, z2_add_self] at this
          exact z2_add_eq_zero.mp this
        by_cases hi : i = i₀
        · rw [hi]; exact hxi0
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have hj := (hall j).trans (hdot_q j).symm
          rw [hdot_v, hdot_v, hxi0] at hj
          have := z2_add_right_cancel hj
          rwa [add_assoc, z2_add_self, add_zero] at this

/-! ### Part 5: Elementary Degree-2 (`r = 2`) Dichotomy via `W = 2^(n-2) + 2 W'` -/

private lemma rm_deg2_low_weight :
    ∀ {n : ℕ} {h : F2Vec n → ZMod 2},
      2 ≤ n → rmDegLe 2 h → 0 < f2Wt h → 4 * f2Wt h < 7 * 2 ^ (n - 2) →
      (f2Wt h = 2 ^ (n - 2) ∧ EqAffSubspace (k := 2) h) ∨
      (4 ≤ n ∧ 2 * f2Wt h = 3 * 2 ^ (n - 2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h hn2 hdeg hpos hlt
    by_cases hn2eq : n = 2
    · subst hn2eq
      have hw1 : f2Wt h = 1 := by omega
      exact Or.inl ⟨hw1, eqAffSubspace_of_wt_one hw1⟩
    · by_cases hn3eq : n = 3
      · subst hn3eq
        have hev : Even (f2Wt h) := rm_even_weight_of_deg_lt_n hdeg
        obtain ⟨k, hk⟩ := hev
        have hw2 : f2Wt h = 2 := by omega
        exact Or.inl ⟨hw2, eqAffSubspace_of_wt_two hw2⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hm2 : 2 ≤ m := by omega
        let B : F2Vec (m + 2) → F2Vec (m + 2) → ZMod 2 := fun u v => f2Deriv u (f2Deriv v h) 0
        have hB_const : ∀ u v x : F2Vec (m + 2), f2Deriv u (f2Deriv v h) x = B u v :=
          fun u v x => hdeg v u x 0
        have hB_expand : ∀ u v x : F2Vec (m + 2),
            h (x + u + v) = h (x + u) + h (x + v) + h x + B u v := by
          intro u v x
          have h1 := hB_const u v x
          simp only [f2Deriv] at h1
          exact z2_four_eq h1
        have hB_self : ∀ u : F2Vec (m + 2), B u u = 0 := by
          intro u
          simp only [B, f2Deriv, zero_add, f2Vec_add_self]
          generalize h 0 = a, h u = b; revert a b; decide
        have hB_zero : ∀ u : F2Vec (m + 2), B u 0 = 0 := by
          intro u
          simp only [B, f2Deriv, add_zero, zero_add]
          generalize h u = a, h 0 = b; revert a b; decide
        have hB_comm : ∀ u v : F2Vec (m + 2), B u v = B v u := by
          intro u v
          simp only [B, f2Deriv, zero_add, add_comm u v]; ring
        have hB_add_right : ∀ u v₁ v₂ : F2Vec (m + 2), B u (v₁ + v₂) = B u v₁ + B u v₂ := by
          intro u v₁ v₂
          have h1 := hB_const u v₁ v₂
          have h2 := hB_const u v₂ 0
          simp only [f2Deriv, zero_add] at h1 h2
          have e1 : v₂ + u + v₁ = u + (v₁ + v₂) := by abel
          have e2 : v₂ + u = u + v₂ := add_comm _ _
          have e3 : v₂ + v₁ = v₁ + v₂ := add_comm _ _
          rw [e1, e2, e3] at h1
          rw [← h1, ← h2]
          simp only [B, f2Deriv, zero_add]
          generalize h (u + (v₁ + v₂)) = a, h (u + v₂) = b, h (v₁ + v₂) = c, h v₂ = d, h u = e, h 0 = f
          revert a b c d e f; decide
        have hB_smul_right : ∀ (u : F2Vec (m + 2)) (c : ZMod 2) (v : F2Vec (m + 2)),
            B u (c • v) = c * B u v := by
          intro u c v
          rcases z2_eq_zero_or_one c with rfl | rfl
          · simp [hB_zero]
          · simp
        by_cases hB0 : ∀ u v : F2Vec (m + 2), B u v = 0
        · exfalso
          have hdeg1 : rmDegLe 1 h := by
            intro v x y
            have := hB_const (x + y) v y
            rw [hB0] at this
            simp only [f2Deriv, add_comm y (x + y), f2Vec_add_cancel_right] at this
            exact z2_add_eq_zero.mp this
          rcases rm_deg1_wt hdeg1 with hz | hf | ⟨_, hhalf⟩
          · omega
          · have hsub : m + 2 - 2 = m := by omega
            rw [hsub] at hlt
            have : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
            omega
          · have hsub : m + 2 - 2 = m := by omega
            rw [hsub] at hlt
            have : 2 ^ (m + 2 - 1) = 2 * 2 ^ m := by
              have : m + 2 - 1 = m + 1 := by omega
              rw [this, pow_succ]; ring
            omega
        · push Not at hB0
          obtain ⟨u, v, huv_ne⟩ := hB0
          have huv : B u v = 1 := (z2_ne_zero_iff _).mp huv_ne
          have hvu : B v u = 1 := by rw [hB_comm]; exact huv
          let a₁ : F2Vec (m + 2) := fun i => B u (Pi.single i 1)
          let a₂ : F2Vec (m + 2) := fun i => B v (Pi.single i 1)
          have ha1_eq : ∀ x, f2Dot a₁ x = B u x :=
            fun x => (f2_additive_eq_dot (B u) (hB_zero u) (hB_add_right u) x).symm
          have ha2_eq : ∀ x, f2Dot a₂ x = B v x :=
            fun x => (f2_additive_eq_dot (B v) (hB_zero v) (hB_add_right v) x).symm
          have hex_i1 : ∃ i₁ : Fin (m + 2), a₁ i₁ = 1 := by
            by_contra hall; push Not at hall
            have ha0 : a₁ = 0 := funext (fun i => by
              rcases z2_eq_zero_or_one (a₁ i) with h0 | h1; exact h0; exact absurd h1 (hall i))
            have := ha1_eq v; rw [ha0, f2Dot_zero_left, huv] at this; exact absurd this (by decide)
          obtain ⟨i₁, hi₁⟩ := hex_i1
          let a₂' : F2Vec (m + 1) := fun j => B v (hpEmbed a₁ i₁ 0 (Pi.single j 1))
          have ha2'_eq : ∀ y : F2Vec (m + 1), f2Dot a₂' y = B v (hpEmbed a₁ i₁ 0 y) := by
            intro y
            have := f2Dot_comp_hpEmbed a₂ a₁ i₁ 0 y
            simp only [zero_mul, add_zero, ha2_eq] at this
            exact this.symm
          have hex_i2 : ∃ i₂ : Fin (m + 1), a₂' i₂ = 1 := by
            by_contra hall; push Not at hall
            have ha0 : a₂' = 0 := funext (fun j => by
              rcases z2_eq_zero_or_one (a₂' j) with h0 | h1; exact h0; exact absurd h1 (hall j))
            have hu_in : hpEmbed a₁ i₁ 0 (hpProj i₁ u) = u :=
              hpEmbed_hpProj hi₁ (by rw [ha1_eq, hB_self])
            have := ha2'_eq (hpProj i₁ u)
            rw [ha0, f2Dot_zero_left, hu_in, hvu] at this
            exact absurd this (by decide)
          obtain ⟨i₂, hi₂⟩ := hex_i2
          let emb : F2Vec m → F2Vec (m + 2) := fun w => hpEmbed a₁ i₁ 0 (hpEmbed a₂' i₂ 0 w)
          have hemb_add : ∀ w₁ w₂ : F2Vec m, emb (w₁ + w₂) = emb w₁ + emb w₂ := by
            intro w₁ w₂; simp only [emb, hpEmbed_add]
          have hemb_Bu : ∀ w : F2Vec m, B u (emb w) = 0 := by
            intro w; rw [← ha1_eq]; exact f2Dot_hpEmbed hi₁ 0 _
          have hemb_Bv : ∀ w : F2Vec m, B v (emb w) = 0 := by
            intro w; rw [← ha2'_eq]; exact f2Dot_hpEmbed hi₂ 0 w
          let cu : ZMod 2 := h u + h 0
          let cv : ZMod 2 := h v + h 0
          let h' : F2Vec m → ZMod 2 := fun w => h (emb w) + cu * cv
          have hcoset_val : ∀ (w : F2Vec m) (a b : ZMod 2),
              h (emb w + a • u + b • v) = h (emb w) + a * cu + b * cv + a * b := by
            intro w a b
            have hu_step : h (emb w + u) = h (emb w) + cu := by
              have := hB_expand (emb w) u 0
              rw [zero_add, zero_add, hB_comm (emb w) u, hemb_Bu w, add_zero] at this
              rw [this]; dsimp only [cu]; rw [add_assoc]
            have hv_step : h (emb w + v) = h (emb w) + cv := by
              have := hB_expand (emb w) v 0
              rw [zero_add, zero_add, hB_comm (emb w) v, hemb_Bv w, add_zero] at this
              rw [this]; dsimp only [cv]; rw [add_assoc]
            have huv_step : h (emb w + u + v) = h (emb w) + cu + cv + 1 := by
              rw [hB_expand u v (emb w), hu_step, hv_step, huv]
              generalize h (emb w) = c0, cu = a, cv = b; revert c0 a b; decide
            rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl
            · simp
            · simp [hv_step]
            · simp [hu_step]
            · simp [huv_step]
          -- Decomposition `x = emb w + (B v x) • u + (B u x) • v`
          have hdecomp : ∀ x : F2Vec (m + 2), ∃ w : F2Vec m, x = emb w + (B v x) • u + (B u x) • v := by
            intro x
            let a := B v x; let b := B u x
            let z := x + a • u + b • v
            have hz_Bu : B u z = 0 := by
              simp only [z, hB_add_right, hB_smul_right, hB_self, huv, mul_zero, mul_one, add_zero]
              exact z2_add_self _
            have hz_Bv : B v z = 0 := by
              simp only [z, hB_add_right, hB_smul_right, hB_self, hvu, mul_zero, mul_one, add_zero]
              exact z2_add_self _
            let y₁ := hpProj i₁ z
            have hy₁ : hpEmbed a₁ i₁ 0 y₁ = z := hpEmbed_hpProj hi₁ (by rw [ha1_eq]; exact hz_Bu)
            let w := hpProj i₂ y₁
            have hw : hpEmbed a₂' i₂ 0 w = y₁ := hpEmbed_hpProj hi₂ (by rw [ha2'_eq, hy₁]; exact hz_Bv)
            refine ⟨w, ?_⟩
            simp only [emb, hw, hy₁, z]
            have : x + a • u + b • v + a • u + b • v = x + (a • u + a • u) + (b • v + b • v) := by abel
            rw [this, f2Vec_add_self, f2Vec_add_self, add_zero, add_zero]
          have hwt_formula : f2Wt h = 2 ^ m + 2 * f2Wt h' := by
            let Φ : (F2Vec m × ZMod 2 × ZMod 2) → F2Vec (m + 2) :=
              fun p => emb p.1 + p.2.1 • u + p.2.2 • v
            have hΦ_inj : Function.Injective Φ := by
              intro ⟨w, a, b⟩ ⟨w', a', b'⟩ hEq
              have hBu : b = b' := by
                have h1 := congrArg (B u) hEq
                simpa [Φ, hB_add_right, hB_smul_right, hemb_Bu, hB_self, huv] using h1
              have hBv : a = a' := by
                have h1 := congrArg (B v) hEq
                simpa [Φ, hB_add_right, hB_smul_right, hemb_Bv, hB_self, hvu] using h1
              subst hBu hBv
              have hemb_eq : emb w = emb w' := by
                have := congrArg (· + a • u + b • v) hEq
                have e1 : ∀ z : F2Vec (m + 2), z + a • u + b • v + a • u + b • v = z := fun z => by
                  have : z + a • u + b • v + a • u + b • v = z + (a • u + a • u) + (b • v + b • v) := by abel
                  rw [this, f2Vec_add_self, f2Vec_add_self, add_zero, add_zero]
                simpa [Φ, e1] using this
              have hw_eq : w = w' := by
                have h1 := congrArg (hpProj i₁) hemb_eq
                simp only [emb, hpProj_hpEmbed] at h1
                have h2 := congrArg (hpProj i₂) h1
                simpa [hpProj_hpEmbed] using h2
              rw [hw_eq]
            have hΦ_surj : Function.Surjective Φ := by
              intro x; obtain ⟨w, hw⟩ := hdecomp x; exact ⟨(w, B v x, B u x), hw.symm⟩
            have hcard_bij :
                f2Wt h = ∑ w : F2Vec m,
                  ∑ a : ZMod 2, ∑ b : ZMod 2, if h (emb w + a • u + b • v) ≠ 0 then 1 else 0 := by
              unfold f2Wt
              rw [Finset.card_filter]
              have h1 := Fintype.sum_equiv (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)
                (fun p => if h (Φ p) ≠ 0 then (1 : ℕ) else 0)
                (fun x => if h x ≠ 0 then (1 : ℕ) else 0)
                (fun _ => rfl)
              rw [← h1, Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro w _
              rw [Fintype.sum_prod_type]
            have hinner : ∀ w : F2Vec m,
                (∑ a : ZMod 2, ∑ b : ZMod 2, if h (emb w + a • u + b • v) ≠ 0 then (1 : ℕ) else 0) =
                  1 + if h' w ≠ 0 then 2 else 0 := by
              intro w
              simp_rw [hcoset_val w]
              exact z2_coset_sum (h (emb w)) cu cv
            rw [hcard_bij]
            simp_rw [hinner]
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              ZMod.card, Fintype.card_fin, smul_eq_mul, mul_one]
            congr 1
            unfold f2Wt; rw [Finset.card_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _; split_ifs <;> simp
          have hdeg' : rmDegLe 2 h' := by
            have h1 : rmDegLe 2 (fun w => h (emb w)) := by
              have : (fun w => h (emb w)) = fun w => h (emb w + 0) := by funext w; simp
              rw [this]; exact rmDegLe_comp_affine emb 0 hemb_add hdeg
            exact rmDegLe_add h1 (rmDegLe_const 2 (cu * cv))
          by_cases hw'0 : f2Wt h' = 0
          · left
            have hw_eq : f2Wt h = 2 ^ m := by rw [hwt_formula, hw'0]; simp
            refine ⟨by simpa using hw_eq, ?_⟩
            have hh'0 : ∀ w : F2Vec m, h (emb w) = cu * cv :=
              fun w => z2_add_eq_zero.mp ((f2Wt_eq_zero_iff h').mp hw'0 w)
            refine ⟨![a₂, a₁], ![cv + 1, cu + 1], ?_, ?_⟩
            · intro μ hsum
              have h0 : μ 0 = 0 := by
                have := congrArg (fun z => f2Dot z u) hsum
                rw [f2Dot_zero_left, f2Dot_sum_left, Fin.sum_univ_two] at this
                simp only [f2Dot_smul_left, Matrix.cons_val_zero, Matrix.cons_val_one,
                  ha2_eq, ha1_eq, hvu, hB_self, mul_one, mul_zero, add_zero] at this
                exact this
              have h1 : μ 1 = 0 := by
                have := congrArg (fun z => f2Dot z v) hsum
                rw [f2Dot_zero_left, f2Dot_sum_left, Fin.sum_univ_two] at this
                simp only [f2Dot_smul_left, Matrix.cons_val_zero, Matrix.cons_val_one,
                  ha2_eq, ha1_eq, hB_self, huv, mul_zero, mul_one, zero_add] at this
                exact this
              funext j; fin_cases j <;> assumption
            · intro x
              obtain ⟨w, hx_eq⟩ := hdecomp x
              let a := B v x; let b := B u x
              have hdot0 : f2Dot a₂ x = a := ha2_eq x
              have hdot1 : f2Dot a₁ x = b := ha1_eq x
              rw [hx_eq, hcoset_val w a b, hh'0 w]
              have hprod : cu * cv + a * cu + b * cv + a * b = (a + cv) * (b + cu) := by ring
              rw [hprod]
              constructor
              · intro hne j
                have hne1 : a + cv ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
                have hne2 : b + cu ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
                have ha_eq' : a = cv + 1 := z2_add_right_cancel ((z2_ne_zero_iff _).mp hne1) |>.trans (add_comm 1 cv)
                have hb_eq' : b = cu + 1 := z2_add_right_cancel ((z2_ne_zero_iff _).mp hne2) |>.trans (add_comm 1 cu)
                fin_cases j
                · simpa [← hx_eq, hdot0] using ha_eq'
                · simpa [← hx_eq, hdot1] using hb_eq'
              · intro hall
                have h0 := hall 0; have h1 := hall 1
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hx_eq, hdot0, hdot1] at h0 h1
                rw [h0, h1, z2_add_one_add, z2_add_one_add]; decide
          · have hpow_m : 2 ^ m = 4 * 2 ^ (m - 2) := by
              have : m = (m - 2) + 2 := by omega
              (conv_lhs => rw [this, pow_add]); ring
            have hlt' : 4 * f2Wt h' < 7 * 2 ^ (m - 2) := by
              have hsub : m + 2 - 2 = m := by omega
              rw [hsub, hwt_formula] at hlt
              omega
            rcases ih m (by omega) hm2 hdeg' (by omega) hlt' with ⟨hw'1, _⟩ | ⟨_, hw'2⟩
            · right; refine ⟨by omega, ?_⟩
              have hsub : m + 2 - 2 = m := by omega
              rw [hsub, hwt_formula, hw'1, hpow_m]; ring
            · exfalso
              have hsub : m + 2 - 2 = m := by omega
              rw [hsub, hwt_formula] at hlt
              omega

/-! ### Part 6: Walsh Inversion on `F2Vec r` (for Subcase (a)) -/

private lemma f2_walsh_const_of_balanced {r : ℕ} (cnt : F2Vec r → ℕ) (d : ℕ)
    (hsum : ∑ b : F2Vec r, cnt b = 2 * d)
    (hbal : ∀ μ : F2Vec r, μ ≠ 0 →
      (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 0), cnt b) = d) :
    ∀ c : F2Vec r, 2 ^ r * cnt c = 2 * d := by
  intro c
  let χ : F2Vec r → F2Vec r → ℤ := fun μ b => if f2Dot μ b = 1 then -1 else 1
  have hχ_mul : ∀ μ b c : F2Vec r, χ μ c * χ μ b = χ μ (b + c) := by
    intro μ b c; simp only [χ, f2Dot_add_right]
    rcases z2_eq_zero_or_one (f2Dot μ b) with h1 | h1 <;>
      rcases z2_eq_zero_or_one (f2Dot μ c) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, z2_add_self]
  have hχ_orth : ∀ v : F2Vec r, (∑ μ : F2Vec r, χ μ v) = if v = 0 then (2 ^ r : ℤ) else 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp only [↓reduceIte, χ, f2Dot_zero_right]
      simp [Finset.card_univ, ZMod.card, Fintype.card_fin]
    · simp only [hv, ↓reduceIte]
      have hex : ∃ i₀ : Fin r, v i₀ = 1 := by
        by_contra hall; push Not at hall; apply hv; funext i
        rcases z2_eq_zero_or_one (v i) with h0 | h1; exact h0; exact absurd h1 (hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      have hneg : ∑ μ : F2Vec r, χ μ v = -∑ μ : F2Vec r, χ μ v := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.addRight (Pi.single i₀ (1 : ZMod 2))) _ _ (fun μ => ?_)
        simp only [Equiv.coe_addRight, χ, f2Dot_add_left, f2Dot_single_left, hi₀]
        rcases z2_eq_zero_or_one (f2Dot μ v) with h0 | h1
        · simp [h0]
        · simp [h1, z2_add_self]
      linarith
  have hμ_zero : ∀ μ : F2Vec r, μ ≠ 0 → ∑ b : F2Vec r, χ μ b * (cnt b : ℤ) = 0 := by
    intro μ hμ
    have hsplit :
        ∑ b : F2Vec r, χ μ b * (cnt b : ℤ) =
          (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 0), (cnt b : ℤ)) -
          (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 1), (cnt b : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun b : F2Vec r => f2Dot μ b = 0)]
      have h1' : ∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 0), χ μ b * (cnt b : ℤ) =
          ∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 0), (cnt b : ℤ) := by
        apply Finset.sum_congr rfl; intro b hb
        simp [χ, (Finset.mem_filter.mp hb).2]
      have h2' : ∑ b ∈ Finset.univ.filter (fun b : F2Vec r => ¬ f2Dot μ b = 0), χ μ b * (cnt b : ℤ) =
          -∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 1), (cnt b : ℤ) := by
        have hf : Finset.univ.filter (fun b : F2Vec r => ¬ f2Dot μ b = 0) =
            Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 1) := by
          ext b; simp [z2_ne_zero_iff]
        rw [hf, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro b hb
        simp [χ, (Finset.mem_filter.mp hb).2]
      rw [h1', h2']; ring
    have htot :
        (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 0), cnt b) +
        (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 1), cnt b) = 2 * d := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun b : F2Vec r => f2Dot μ b = 0)]
      congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext b; simp [z2_ne_zero_iff]
    have h0' := hbal μ hμ
    have h1' : ∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 1), cnt b = d := by omega
    rw [hsplit, ← Nat.cast_sum, ← Nat.cast_sum, h0', h1', sub_self]
  have hdouble : (2 ^ r : ℤ) * (cnt c : ℤ) = (2 * d : ℤ) := by
    have hlhs :
        ∑ μ : F2Vec r, χ μ c * ∑ b : F2Vec r, χ μ b * (cnt b : ℤ) = (2 ^ r : ℤ) * (cnt c : ℤ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ b : F2Vec r,
          ∑ μ : F2Vec r, χ μ c * (χ μ b * (cnt b : ℤ)) =
            (if b = c then (2 ^ r : ℤ) else 0) * (cnt b : ℤ) := by
        intro b
        have : ∑ μ : F2Vec r, χ μ c * (χ μ b * (cnt b : ℤ)) =
            (∑ μ : F2Vec r, χ μ (b + c)) * (cnt b : ℤ) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro μ _; rw [← mul_assoc, hχ_mul]
        rw [this, hχ_orth (b + c)]
        have hbc : (b + c = 0) ↔ b = c := by
          constructor
          · intro h; funext i; exact z2_add_eq_zero.mp (congrFun h i)
          · intro h; subst h; exact f2Vec_add_self b
        simp [hbc]
      simp_rw [hterm]
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hbc; simp [hbc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have hrhs :
        ∑ μ : F2Vec r, χ μ c * ∑ b : F2Vec r, χ μ b * (cnt b : ℤ) = (2 * d : ℤ) := by
      rw [Finset.sum_eq_single (0 : F2Vec r)]
      · simp only [χ, f2Dot_zero_left, zero_ne_one, ↓reduceIte, one_mul]
        rw [← Nat.cast_sum, hsum]; push_cast; rfl
      · intro μ _ hμ; rw [hμ_zero μ hμ, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    linarith
  exact_mod_cast hdouble

/-! ### Part 7: Factored Helpers for Subcase (a) & Subcase (b), and Main Theorem -/

/-- Helper: if `h : F2Vec (m + 1) → ZMod 2` (`rmDegLe (r + 1) h`) vanishes on
`{f2Dot L x = bL} ∩ {f2Dot a x = b₀}` where `L j₁ = 1`, `a i₀ = 1`, and there exists `k`
such that `f2Dot a (hpEmbed L j₁ 0 (Pi.single k 1)) = 1`, then the restriction of `h` to
`{f2Dot L x = bL}` has the SAME weight as a function `g : F2Vec (m - 1) → ZMod 2` of degree `≤ r`! -/
private lemma deg_drop_on_codim2_slice {m' r : ℕ} {h : F2Vec (m' + 2) → ZMod 2}
    (hdeg : rmDegLe (r + 1) h)
    {L a : F2Vec (m' + 2)} {j₁ : Fin (m' + 2)} (hLj : L j₁ = 1) (bL b₀ : ZMod 2)
    (k₁ : Fin (m' + 1)) (hk₁ : f2Dot a (hpEmbed L j₁ 0 (Pi.single k₁ 1)) = 1)
    (hvan : ∀ x, f2Dot L x = bL → f2Dot a x = b₀ → h x = 0) :
    ∃ g : F2Vec m' → ZMod 2, rmDegLe r g ∧ f2Wt g = f2Wt (fun y => h (hpEmbed L j₁ bL y)) := by
  let hK : F2Vec (m' + 1) → ZMod 2 := fun y => h (hpEmbed L j₁ bL y)
  let aK : F2Vec (m' + 1) := fun j => f2Dot a (hpEmbed L j₁ 0 (Pi.single j 1))
  let b_van : ZMod 2 := b₀ + bL * a j₁
  have hvan_K : ∀ y : F2Vec (m' + 1), f2Dot aK y = (b_van + 1) + 1 → hK y = 0 := by
    intro y hy
    have hy' : f2Dot aK y = b_van := by simpa [add_assoc, z2_add_self] using hy
    apply hvan _ (f2Dot_hpEmbed hLj bL y)
    rw [f2Dot_comp_hpEmbed a L j₁ bL y]
    change f2Dot aK y + bL * a j₁ = b₀
    rw [hy']; dsimp only [b_van]; rw [add_assoc, z2_add_self, add_zero]
  let g : F2Vec m' → ZMod 2 := fun z => hK (hpEmbed aK k₁ (b_van + 1) z)
  have hk₁' : aK k₁ = 1 := hk₁
  have hg_deg : rmDegLe r g :=
    rmDegLe_vanish_hyperplane hk₁' (b_van + 1) (rmDegLe_comp_hpEmbed L j₁ bL hdeg) hvan_K
  have hg_wt : f2Wt g = f2Wt hK := by
    have hsp' := f2Wt_split_hyperplane hk₁' hK
    have h0' : f2Wt (fun z => hK (hpEmbed aK k₁ b_van z)) = 0 := by
      rw [f2Wt_eq_zero_iff]; intro z
      exact hvan_K _ (by rw [f2Dot_hpEmbed hk₁' b_van z, add_assoc, z2_add_self, add_zero])
    rcases z2_eq_zero_or_one b_van with hb' | hb'
    · rw [hb'] at h0'; simp only [g, hb', zero_add] at *; omega
    · rw [hb'] at h0'; simp only [g, hb', z2_add_self] at *; omega
  exact ⟨g, hg_deg, hg_wt⟩

/-- Weight bijection between `{x : f2Dot L x = bL ∧ h x ≠ 0}` and
`{y : h1 y ≠ 0 ∧ f2Dot v y = target}` when `h` vanishes on `{f2Dot L x = bL ∧ f2Dot a x = b₀}`! -/
private lemma hp_slice_wt_eq {m : ℕ} {h : F2Vec (m + 1) → ZMod 2}
    {a L : F2Vec (m + 1)} {i₀ j₁ : Fin (m + 1)} (ha : a i₀ = 1) (hLj : L j₁ = 1)
    (b₀ bL : ZMod 2) (P : F2Vec m → Prop) [DecidablePred P]
    (hvan : ∀ x, f2Dot L x = bL → f2Dot a x = b₀ → h x = 0)
    (hP : ∀ y : F2Vec m, f2Dot L (hpEmbed a i₀ (b₀ + 1) y) = bL ↔ P y) :
    f2Wt (fun z => h (hpEmbed L j₁ bL z)) =
      (Finset.univ.filter (fun y : F2Vec m => h (hpEmbed a i₀ (b₀ + 1) y) ≠ 0 ∧ P y)).card := by
  unfold f2Wt
  apply Finset.card_bij (fun z _ => hpProj i₀ (hpEmbed L j₁ bL z))
  · intro z hz
    have hne : h (hpEmbed L j₁ bL z) ≠ 0 := (Finset.mem_filter.mp hz).2
    have hL : f2Dot L (hpEmbed L j₁ bL z) = bL := f2Dot_hpEmbed hLj bL z
    have ha1 : f2Dot a (hpEmbed L j₁ bL z) = b₀ + 1 := by
      by_contra hne'
      have h0' : f2Dot a (hpEmbed L j₁ bL z) = b₀ := (z2_add_or_eq _ _).resolve_left hne'
      exact hne (hvan _ hL h0')
    have heq := hpEmbed_hpProj ha ha1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rwa [heq]
    · exact (hP _).mp (by rwa [heq])
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hax : ∀ z, h (hpEmbed L j₁ bL z) ≠ 0 → f2Dot a (hpEmbed L j₁ bL z) = b₀ + 1 := fun z hne => by
      by_contra hne'
      exact hne (hvan _ (f2Dot_hpEmbed hLj bL z) ((z2_add_or_eq _ _).resolve_left hne'))
    have ha1 := hax z₁ (Finset.mem_filter.mp hz₁).2
    have ha2 := hax z₂ (Finset.mem_filter.mp hz₂).2
    have hx_eq : hpEmbed L j₁ bL z₁ = hpEmbed L j₁ bL z₂ := by
      rw [← hpEmbed_hpProj ha ha1, ← hpEmbed_hpProj ha ha2, hEq]
    have := congrArg (hpProj j₁) hx_eq
    rwa [hpProj_hpEmbed, hpProj_hpEmbed] at this
  · intro y hy
    obtain ⟨_, hne, hPy⟩ := Finset.mem_filter.mp hy
    let x := hpEmbed a i₀ (b₀ + 1) y
    have hLx : f2Dot L x = bL := (hP y).mpr hPy
    refine ⟨hpProj j₁ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only; rw [hpEmbed_hpProj hLj hLx]; exact hne
    · rw [hpEmbed_hpProj hLj hLx]; exact hpProj_hpEmbed a i₀ (b₀ + 1) y

/-- Partition cardinality lemma: `|{y : h1 y ≠ 0 ∧ Q (π y)}| = ∑_{b : Q b} |{y : h1 y ≠ 0 ∧ π y = b}|`. -/
private lemma card_filter_proj_eq_sum {m r : ℕ} (h1 : F2Vec m → ZMod 2) (π : F2Vec m → F2Vec r)
    (Q : F2Vec r → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun y : F2Vec m => h1 y ≠ 0 ∧ Q (π y))).card =
      ∑ b ∈ Finset.univ.filter Q,
        (Finset.univ.filter (fun y : F2Vec m => h1 y ≠ 0 ∧ π y = b)).card := by
  have hunion : Finset.univ.filter (fun y : F2Vec m => h1 y ≠ 0 ∧ Q (π y)) =
      (Finset.univ.filter Q).biUnion
        (fun b => Finset.univ.filter (fun y : F2Vec m => h1 y ≠ 0 ∧ π y = b)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hne, hq⟩ => ⟨π y, hq, hne, rfl⟩, fun ⟨_, hq, hne, heq⟩ => ⟨hne, heq ▸ hq⟩⟩
  rw [hunion]
  apply Finset.card_biUnion
  intro b₁ _ b₂ _ hne
  exact Finset.disjoint_left.mpr (fun y hy1 hy2 =>
    hne ((Finset.mem_filter.mp hy1).2.2.symm.trans (Finset.mem_filter.mp hy2).2.2))

/-- Inductive hypothesis predicate at dimension `n`. -/
def KTPred (n : ℕ) : Prop :=
  ∀ {r : ℕ} {h : F2Vec n → ZMod 2},
    r ≤ n → rmDegLe r h → 0 < f2Wt h → 4 * f2Wt h < 7 * 2 ^ (n - r) →
    (f2Wt h = 2 ^ (n - r) ∧ EqAffSubspace (k := r) h) ∨
    (2 ≤ r ∧ r + 2 ≤ n ∧ 2 * f2Wt h = 3 * 2 ^ (n - r) ∧ HasAffSupp (k := r - 2) h)

/-- **Subcase (a) Contradiction** (factored out for fast compilation):
Under `r = r' + 3`, `r + 1 ≤ m`, `4 * f2Wt h < 7 * 2^(m + 1 - r)`, no hyperplane containing
`supp(h)`, and a hyperplane `(a, i₀, b₀)` with `f2Wt(h|_{b₀}) = d = 2^(m - r)`, derive `False`. -/
private lemma kt_subcaseA_contra {m' r' : ℕ} {h : F2Vec (m' + 2) → ZMod 2}
    (hrm : r' + 4 ≤ m' + 1)
    (hdeg : rmDegLe (r' + 3) h)
    (hlt : 4 * f2Wt h < 7 * 2 ^ ((m' + 2) - (r' + 3)))
    (ih_m : KTPred (m' + 1)) (ih_m' : KTPred m')
    (hno_hp : ∀ (a : F2Vec (m' + 2)) (i₀ : Fin (m' + 2)) (b : ZMod 2),
      a i₀ = 1 → 0 < f2Wt (fun y => h (hpEmbed a i₀ b y)))
    {a : F2Vec (m' + 2)} {i₀ : Fin (m' + 2)} (ha : a i₀ = 1) (b₀ : ZMod 2)
    (hw0 : f2Wt (fun y => h (hpEmbed a i₀ b₀ y)) = 2 ^ ((m' + 1) - (r' + 3))) :
    False := by
  let m := m' + 1
  let r := r' + 3
  let d := 2 ^ (m - r)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (by positivity)
  have hpow_2d : 2 ^ ((m' + 2) - r) = 2 * d := by
    have : (m' + 2) - r = (m - r) + 1 := by omega
    rw [this, pow_succ]; ring
  let h0 : F2Vec m → ZMod 2 := fun y => h (hpEmbed a i₀ b₀ y)
  let h1 : F2Vec m → ZMod 2 := fun y => h (hpEmbed a i₀ (b₀ + 1) y)
  have hsp : f2Wt h = f2Wt h0 + f2Wt h1 := by
    have := f2Wt_split_hyperplane ha h
    rcases z2_eq_zero_or_one b₀ with rfl | rfl
    · simpa [h0, h1] using this
    · simpa [h0, h1, z2_add_self, add_comm] using this
  have hw0_eq : f2Wt h0 = d := hw0
  have hlt_2d : 4 * f2Wt h < 7 * (2 * d) := by rw [← hpow_2d]; exact hlt
  have hw1_lt : 2 * f2Wt h1 < 5 * d := by omega
  have hw0_pos : 0 < f2Wt h0 := by rw [hw0_eq]; exact hd_pos
  have hw0_lt : 4 * f2Wt h0 < 7 * 2 ^ ((m' + 1) - r) := by
    rw [hw0_eq]; change 4 * d < 7 * d; omega
  have hrec0 := ih_m (r := r) (by omega) (rmDegLe_comp_hpEmbed a i₀ b₀ hdeg) hw0_pos hw0_lt
  have heq0 : EqAffSubspace (k := r) h0 := by
    rcases hrec0 with ⟨_, hsub0⟩ | ⟨_, _, h32, _⟩
    · exact hsub0
    · exfalso; rw [hw0_eq] at h32; change 2 * d = 3 * d at h32; omega
  obtain ⟨vs, c, hli, hsupp0⟩ := heq0
  let π : F2Vec m → F2Vec r := fun y k => f2Dot (vs k) y
  let cnt : F2Vec r → ℕ := fun b =>
    (Finset.univ.filter (fun y : F2Vec m => h1 y ≠ 0 ∧ π y = b)).card
  have hbal_both : ∀ μ : F2Vec r, μ ≠ 0 →
      (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 0), cnt b) = d ∧
      (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = 1), cnt b) = d := by
    intro μ hμ
    let vμ : F2Vec m := ∑ k : Fin r, μ k • vs k
    let Lμ : F2Vec (m' + 2) := ∑ k : Fin r, μ k • hpLiftVec i₀ (vs k)
    have hLμ_eq : Lμ = hpLiftVec i₀ vμ := by
      funext i
      by_cases hi : i = i₀
      · rw [hi]; simp [Lμ, hpLiftVec, Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [Lμ, vμ, hpLiftVec, Fin.insertNth_apply_succAbove]
    have hLμ_ne : Lμ ≠ 0 := linIndep_lift_nonzero hli hμ
    have hLμ_i0 : Lμ i₀ = 0 := by rw [hLμ_eq]; simp [hpLiftVec, Fin.insertNth_apply_same]
    have hex_j1 : ∃ j₁ : Fin (m' + 2), Lμ j₁ = 1 := by
      by_contra hall; push Not at hall; apply hLμ_ne; funext i
      rcases z2_eq_zero_or_one (Lμ i) with h0' | h1'; exact h0'; exact absurd h1' (hall i)
    obtain ⟨j₁, hj₁⟩ := hex_j1
    have hj1_ne : j₁ ≠ i₀ := fun h' => by rw [h', hLμ_i0] at hj₁; exact absurd hj₁ (by decide)
    let cμ : ZMod 2 := f2Dot μ c
    have hdot_Lμ : ∀ (b' : ZMod 2) (y : F2Vec m),
        f2Dot Lμ (hpEmbed a i₀ b' y) = f2Dot μ (π y) := by
      intro b' y
      rw [hLμ_eq, f2Dot_hpLiftVec_hpEmbed]
      simp only [vμ, π, f2Dot_sum_left, f2Dot_smul_left]; rfl
    have hK1_van : ∀ x, f2Dot Lμ x = cμ + 1 → f2Dot a x = b₀ → h x = 0 := by
      intro x hLx hax
      by_contra hne
      have hy_ne : h0 (hpProj i₀ x) ≠ 0 := by dsimp only [h0]; rwa [hpEmbed_hpProj ha hax]
      have hπc : π (hpProj i₀ x) = c := funext ((hsupp0 (hpProj i₀ x)).mp hy_ne)
      have hdot_c : f2Dot Lμ x = cμ := by rw [← hpEmbed_hpProj ha hax, hdot_Lμ, hπc]
      rw [hdot_c] at hLx
      exact z2_ne_add_one cμ hLx
    -- Degree drop on `K₁ = {f2Dot Lμ x = cμ + 1}`!
    obtain ⟨k₁, hk₁_eq⟩ := Fin.exists_succAbove_eq (Ne.symm hj1_ne)
    have hk₁ : f2Dot a (hpEmbed Lμ j₁ 0 (Pi.single k₁ 1)) = 1 := by
      have hsingle : hpEmbed Lμ j₁ 0 (Pi.single k₁ (1 : ZMod 2)) = Pi.single i₀ (1 : ZMod 2) := by
        funext i
        by_cases hi : i = j₁
        · rw [hi]; simp only [hpEmbed, Fin.insertNth_apply_same, zero_add, Pi.single_eq_of_ne hj1_ne]
          rw [Finset.sum_eq_single k₁]
          · rw [hk₁_eq]; simp [hLμ_i0]
          · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
          · intro hk'; exact absurd (Finset.mem_univ k₁) hk'
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [hpEmbed, Fin.insertNth_apply_succAbove]
          by_cases hlk : l = k₁
          · rw [hlk, hk₁_eq]; simp
          · have hne' : j₁.succAbove l ≠ i₀ := by
              rw [← hk₁_eq]; exact fun h' => hlk (Fin.succAbove_right_injective h')
            simp [Pi.single_eq_of_ne hlk, Pi.single_eq_of_ne hne']
      rw [hsingle, f2Dot_single_right, ha]
    obtain ⟨g1, hg1_deg, hg1_wt⟩ := deg_drop_on_codim2_slice hdeg hj₁ (cμ + 1) b₀ k₁ hk₁ hK1_van
    -- Degree drop on `K₂ = {f2Dot (Lμ + a) x = cμ + b₀ + 1}`!
    let Lμ' : F2Vec (m' + 2) := Lμ + a
    have hLμ'_i0 : Lμ' i₀ = 1 := by simp [Lμ', hLμ_i0, ha]
    have hK2_van : ∀ x, f2Dot Lμ' x = cμ + b₀ + 1 → f2Dot a x = b₀ → h x = 0 := by
      intro x hLx hax
      have hL : f2Dot Lμ x = cμ + 1 := by
        rw [f2Dot_add_left, hax] at hLx
        have := z2_add_right_cancel hLx
        rw [add_assoc, add_comm (1 : ZMod 2) b₀, ← add_assoc, add_assoc cμ, z2_add_self, add_zero] at this
        exact this
      exact hK1_van x hL hax
    obtain ⟨k₂, hk₂_eq⟩ := Fin.exists_succAbove_eq hj1_ne
    have hk₂ : f2Dot a (hpEmbed Lμ' i₀ 0 (Pi.single k₂ 1)) = 1 := by
      unfold f2Dot
      rw [Fin.sum_univ_succAbove _ i₀]
      simp only [hpEmbed, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add, ha, one_mul]
      rw [Finset.sum_eq_single k₂, Finset.sum_eq_single k₂]
      · rw [hk₂_eq]; simp only [Pi.single_eq_same, mul_one, Lμ', Pi.add_apply, hj₁]
        rw [add_assoc, z2_add_self, add_zero]
      · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
      · intro hk'; exact absurd (Finset.mem_univ k₂) hk'
      · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
      · intro hk'; exact absurd (Finset.mem_univ k₂) hk'
    obtain ⟨g2, hg2_deg, hg2_wt⟩ := deg_drop_on_codim2_slice hdeg hLμ'_i0 (cμ + b₀ + 1) b₀ k₂ hk₂ hK2_van
    -- Identify weights with half-sums of `cnt`!
    have hwK1_eq : f2Wt g1 = ∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = cμ + 1), cnt b := by
      rw [hg1_wt, hp_slice_wt_eq ha hj₁ b₀ (cμ + 1) (fun y => f2Dot μ (π y) = cμ + 1) hK1_van
        (fun y => by rw [hdot_Lμ])]
      exact card_filter_proj_eq_sum h1 π (fun b => f2Dot μ b = cμ + 1)
    have hwK2_eq : f2Wt g2 = ∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = cμ), cnt b := by
      rw [hg2_wt, hp_slice_wt_eq ha hLμ'_i0 b₀ (cμ + b₀ + 1) (fun y => f2Dot μ (π y) = cμ) hK2_van
        (fun y => by
          simp only [Lμ', f2Dot_add_left, hdot_Lμ, f2Dot_hpEmbed ha]
          exact z2_iff_add_cancel (f2Dot μ (π y)) cμ b₀)]
      exact card_filter_proj_eq_sum h1 π (fun b => f2Dot μ b = cμ)
    have hsum_12 : f2Wt g1 + f2Wt g2 = f2Wt h1 := by
      rw [hwK1_eq, hwK2_eq]
      have hunion :
          (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = cμ + 1), cnt b) +
          (∑ b ∈ Finset.univ.filter (fun b : F2Vec r => f2Dot μ b = cμ), cnt b) =
            ∑ b : F2Vec r, cnt b := by
        rw [← Finset.sum_union]
        · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact z2_add_or_eq (f2Dot μ b) cμ
        · rw [Finset.disjoint_left]; intro b hb1 hb2
          have h1' := (Finset.mem_filter.mp hb1).2
          have h2' := (Finset.mem_filter.mp hb2).2
          rw [h2'] at h1'; exact z2_ne_add_one cμ h1'
      rw [hunion]
      have htot := card_filter_proj_eq_sum h1 π (fun _ => True)
      simpa [f2Wt, cnt] using htot.symm
    have hg1_pos : 0 < f2Wt g1 := by rw [hg1_wt]; exact hno_hp Lμ j₁ (cμ + 1) hj₁
    have hg2_pos : 0 < f2Wt g2 := by rw [hg2_wt]; exact hno_hp Lμ' i₀ (cμ + b₀ + 1) hLμ'_i0
    have hd_sub : m' - (r' + 2) = m - r := by omega
    have hg1_ge : d ≤ f2Wt g1 := by
      simpa [d, hd_sub] using rm_min_weight (by omega) hg1_deg hg1_pos
    have hg2_ge : d ≤ f2Wt g2 := by
      simpa [d, hd_sub] using rm_min_weight (by omega) hg2_deg hg2_pos
    have hg1_lt : 2 * f2Wt g1 < 3 * d := by omega
    have hg2_lt : 2 * f2Wt g2 < 3 * d := by omega
    have hg1_eq : f2Wt g1 = d := by
      rcases ih_m' (r := r' + 2) (by omega) hg1_deg hg1_pos
          (by rw [hd_sub]; dsimp only [d] at hg1_lt ⊢; omega) with ⟨hw, _⟩ | ⟨_, _, hw, _⟩
      · simpa [d, hd_sub] using hw
      · rw [hd_sub] at hw; dsimp only [d] at hg1_lt ⊢; omega
    have hg2_eq : f2Wt g2 = d := by
      rcases ih_m' (r := r' + 2) (by omega) hg2_deg hg2_pos
          (by rw [hd_sub]; dsimp only [d] at hg2_lt ⊢; omega) with ⟨hw, _⟩ | ⟨_, _, hw, _⟩
      · simpa [d, hd_sub] using hw
      · rw [hd_sub] at hw; dsimp only [d] at hg2_lt ⊢; omega
    rw [hwK1_eq] at hg1_eq; rw [hwK2_eq] at hg2_eq
    rcases z2_eq_zero_or_one cμ with hc' | hc'
    · rw [hc', zero_add] at hg1_eq; rw [hc'] at hg2_eq; exact ⟨hg2_eq, hg1_eq⟩
    · rw [hc', z2_add_self] at hg1_eq; rw [hc'] at hg2_eq; exact ⟨hg1_eq, hg2_eq⟩
  -- Pick `μ₀ = Pi.single 0 1 ≠ 0` to get `∑ b, cnt b = 2 * d` and `f2Wt h1 = 2 * d`!
  have hμ0_ne : (Pi.single (0 : Fin r) (1 : ZMod 2) : F2Vec r) ≠ 0 := by
    intro h0'; have := congrFun h0' 0; simp at this
  have hcnt_sum : ∑ b : F2Vec r, cnt b = 2 * d := by
    obtain ⟨h0', h1'⟩ := hbal_both (Pi.single 0 1) hμ0_ne
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun b : F2Vec r => f2Dot (Pi.single 0 1) b = 0)]
    have hf : Finset.univ.filter (fun b : F2Vec r => ¬ f2Dot (Pi.single 0 1) b = 0) =
        Finset.univ.filter (fun b : F2Vec r => f2Dot (Pi.single 0 1) b = 1) := by
      ext b; simp [z2_ne_zero_iff]
    rw [hf, h0', h1']; ring
  have hw1_eq : f2Wt h1 = 2 * d := by
    rw [← hcnt_sum]
    have htot := card_filter_proj_eq_sum h1 π (fun _ => True)
    simpa [f2Wt, cnt] using htot
  have hcnt_c : 2 ^ r * cnt c = 2 * d :=
    f2_walsh_const_of_balanced cnt d hcnt_sum (fun μ hμ => (hbal_both μ hμ).1) c
  have hoverlap :
      (Finset.univ.filter (fun y : F2Vec m => h0 y ≠ 0 ∧ h1 y ≠ 0)).card = cnt c := by
    dsimp only [cnt]; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsupp0]
    exact ⟨fun ⟨hall, h1y⟩ => ⟨h1y, funext hall⟩, fun ⟨h1y, hπ⟩ => ⟨fun k => congrFun hπ k, h1y⟩⟩
  have hdiff_deg : rmDegLe (r' + 2) (fun y => h0 y + h1 y) := by
    have heq : (fun y => h0 y + h1 y) =
        fun y => f2Deriv (Pi.single i₀ (1 : ZMod 2)) h (hpEmbed a i₀ b₀ y) := by
      funext y; simp only [h0, h1, f2Deriv, hpEmbed_flip]; exact add_comm _ _
    rw [heq]; exact rmDegLe_comp_hpEmbed a i₀ b₀ (hdeg (Pi.single i₀ 1))
  have hdiff_wt : f2Wt (fun y => h0 y + h1 y) + 2 * cnt c = 3 * d := by
    have := f2Wt_add_mod2 h0 h1
    rw [hoverlap, hw0_eq, hw1_eq] at this; omega
  have h2r_ge8 : 8 ≤ 2 ^ r := by
    have : 2 ^ r = 8 * 2 ^ r' := by change 2 ^ (r' + 3) = 8 * 2 ^ r'; rw [pow_add]; ring
    have : 1 ≤ 2 ^ r' := Nat.one_le_pow _ _ (by omega)
    omega
  have hcnt_pos : 0 < cnt c := by
    by_contra h0'; have hc0 : cnt c = 0 := by omega
    rw [hc0, mul_zero] at hcnt_c; omega
  have h4cnt_le : 4 * cnt c ≤ d := by
    have : 8 * cnt c ≤ 2 ^ r * cnt c := Nat.mul_le_mul_right (cnt c) h2r_ge8
    omega
  have hpow_diff : 2 ^ (m - (r' + 2)) = 2 * d := by
    have : m - (r' + 2) = (m - r) + 1 := by omega
    rw [this, pow_succ]; ring
  rcases ih_m (r := r' + 2) (by omega) hdiff_deg (by omega)
      (by rw [hpow_diff]; omega) with ⟨hw, _⟩ | ⟨_, _, hw, _⟩
  · rw [hpow_diff] at hw; omega
  · rw [hpow_diff] at hw; omega

/-- **Subcase (b) Contradiction** (factored out for fast compilation):
When `2 * f2Wt(h_min) = 3 * d`, `f2Wt(h_max) < 2 * d`, and `supp(h_min)` lies in a hyperplane
`{f2Dot v0 y = c0}` of `F2Vec m`, the two complementary hyperplanes `L0` and `L0 + a0` split
`h_max` into two nonzero `RM(r, m)` codewords each of weight `≥ d`, giving `2 * d ≤ f2Wt h_max < 2 * d`! -/
private lemma kt_subcaseB_contra {m r : ℕ} {h : F2Vec (m + 1) → ZMod 2}
    (hrm : r ≤ m) (hdeg : rmDegLe r h)
    (hno_hp : ∀ (a : F2Vec (m + 1)) (i₀ : Fin (m + 1)) (b : ZMod 2),
      a i₀ = 1 → 0 < f2Wt (fun y => h (hpEmbed a i₀ b y)))
    (b_min : ZMod 2)
    (hmax_lt : f2Wt (fun y => h (hpEmbed (Pi.single 0 1) 0 (b_min + 1) y)) < 2 * 2 ^ (m - r))
    (v0 : F2Vec m) (hv0_ne : v0 ≠ 0) (c0 : ZMod 2)
    (hsupp_min : ∀ y : F2Vec m, h (hpEmbed (Pi.single 0 1) 0 b_min y) ≠ 0 → f2Dot v0 y = c0) :
    False := by
  let a0 : F2Vec (m + 1) := Pi.single (0 : Fin (m + 1)) (1 : ZMod 2)
  have ha0 : a0 0 = 1 := by simp [a0]
  let d := 2 ^ (m - r)
  let L0 : F2Vec (m + 1) := hpLiftVec 0 v0
  have hL0_ne : L0 ≠ 0 := by
    intro h0'; apply hv0_ne; funext j
    have := congrFun h0' (Fin.succ j)
    simpa [L0, hpLiftVec] using this
  have hex_iL : ∃ iL : Fin (m + 1), L0 iL = 1 := by
    by_contra hall; push Not at hall; apply hL0_ne; funext i
    rcases z2_eq_zero_or_one (L0 i) with h0' | h1'; exact h0'; exact absurd h1' (hall i)
  obtain ⟨iL, hiL⟩ := hex_iL
  let hK : F2Vec m → ZMod 2 := fun y => h (hpEmbed L0 iL (c0 + 1) y)
  let L0' : F2Vec (m + 1) := L0 + a0
  have hL0'_0 : L0' 0 = 1 := by simp [L0', L0, a0, hpLiftVec]
  let hK' : F2Vec m → ZMod 2 := fun y => h (hpEmbed L0' 0 (c0 + b_min + 1) y)
  have hwK_ge : d ≤ f2Wt hK :=
    rm_min_weight hrm (rmDegLe_comp_hpEmbed L0 iL (c0 + 1) hdeg) (hno_hp L0 iL (c0 + 1) hiL)
  have hwK'_ge : d ≤ f2Wt hK' :=
    rm_min_weight hrm (rmDegLe_comp_hpEmbed L0' 0 (c0 + b_min + 1) hdeg)
      (hno_hp L0' 0 (c0 + b_min + 1) hL0'_0)
  have hK_van0 : ∀ x, f2Dot L0 x = c0 + 1 → f2Dot a0 x = b_min → h x = 0 := by
    intro x hLx hax
    by_contra hne
    have hy : h (hpEmbed a0 0 b_min (hpProj 0 x)) ≠ 0 := by rwa [hpEmbed_hpProj ha0 hax]
    have hdot := hsupp_min (hpProj 0 x) hy
    have hLx' : f2Dot L0 x = c0 := by
      rw [← hpEmbed_hpProj ha0 hax]; dsimp only [L0]; rw [f2Dot_hpLiftVec_hpEmbed]; exact hdot
    rw [hLx'] at hLx
    exact z2_ne_add_one c0 hLx
  have hK'_van0 : ∀ x, f2Dot L0' x = c0 + b_min + 1 → f2Dot a0 x = b_min → h x = 0 := by
    intro x hLx hax
    have hL : f2Dot L0 x = c0 + 1 := by
      rw [f2Dot_add_left, hax] at hLx
      have := z2_add_right_cancel hLx
      rw [add_assoc, add_comm (1 : ZMod 2) b_min, ← add_assoc, add_assoc c0, z2_add_self, add_zero] at this
      exact this
    exact hK_van0 x hL hax
  have hwK_eq := hp_slice_wt_eq ha0 hiL b_min (c0 + 1) (fun y => f2Dot v0 y = c0 + 1) hK_van0
    (fun y => by dsimp only [L0]; rw [f2Dot_hpLiftVec_hpEmbed])
  have hwK'_eq := hp_slice_wt_eq ha0 hL0'_0 b_min (c0 + b_min + 1) (fun y => f2Dot v0 y = c0) hK'_van0
    (fun y => by
      simp only [L0', f2Dot_add_left, L0, f2Dot_hpLiftVec_hpEmbed, f2Dot_hpEmbed ha0]
      exact z2_iff_add_cancel (f2Dot v0 y) c0 b_min)
  have hsum_K : f2Wt hK + f2Wt hK' = f2Wt (fun y => h (hpEmbed a0 0 (b_min + 1) y)) := by
    dsimp only [hK, hK']; rw [hwK_eq, hwK'_eq]; unfold f2Wt
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hor := z2_add_or_eq (f2Dot v0 y) c0; tauto
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      have h1' := (Finset.mem_filter.mp hy1).2.2
      have h2' := (Finset.mem_filter.mp hy2).2.2
      rw [h2'] at h1'; exact z2_ne_add_one c0 h1'
  dsimp only [a0, d] at hsum_K hwK_ge hwK'_ge
  omega

/-- **Kasami–Tokura Low-Weight Dichotomy (`0 < wt(h) < 7/4 * 2^(n-r)`)**:
For every `r ≤ n` and every `h : F2Vec n → ZMod 2` with `rmDegLe r h` and
`0 < f2Wt h` and `4 * f2Wt h < 7 * 2 ^ (n - r)`:
  1. Either `f2Wt h = 2 ^ (n - r)` and `supp(h)` is a codimension-`r` affine subspace, OR
  2. `2 ≤ r`, `r + 2 ≤ n`, `2 * f2Wt h = 3 * 2 ^ (n - r)`, and `supp(h)` is contained in a
     codimension-`(r - 2)` affine subspace! -/
theorem kasami_tokura_low_weight : ∀ {n : ℕ}, KTPred n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r h hrn hdeg hpos hlt
    rcases r with _ | _ | _ | r'
    · -- `r = 0`
      rcases rm_deg0_wt hdeg with hz | hf
      · omega
      · left; refine ⟨by simpa using hf, Fin.elim0, Fin.elim0, ?_, ?_⟩
        · intro μ _; funext j; exact Fin.elim0 j
        · intro x; constructor
          · intro _ j; exact Fin.elim0 j
          · intro _
            by_contra hx0
            have : f2Wt h = 0 := (f2Wt_eq_zero_iff h).mpr (fun y => by rw [hdeg y x, hx0])
            omega
    · -- `r = 1`
      have hsub1 : n - (0 + 1) = n - 1 := rfl
      rw [hsub1] at hlt ⊢
      rcases rm_deg1_wt hdeg with hz | hf | ⟨_, hhalf⟩
      · omega
      · exfalso
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          have : n = (n - 1) + 1 := by omega
          (conv_lhs => rw [this, pow_succ]); ring
        omega
      · left; refine ⟨hhalf, ?_⟩
        obtain ⟨a, ha_eq⟩ := rm_deg1_affine hdeg
        have ha_ne0 : a ≠ 0 := by
          intro ha0
          have hconst : rmDegLe 0 h := fun x y => by rw [ha_eq x, ha_eq y, ha0, f2Dot_zero_left, f2Dot_zero_left]
          rcases rm_deg0_wt hconst with hz | hf
          · omega
          · have : 2 ^ n = 2 * 2 ^ (n - 1) := by
              have : n = (n - 1) + 1 := by omega
              (conv_lhs => rw [this, pow_succ]); ring
            omega
        refine ⟨fun _ => a, fun _ => h 0 + 1, ?_, ?_⟩
        · intro μ hsum; funext j; fin_cases j
          rcases z2_eq_zero_or_one (μ 0) with h0 | h1
          · exact h0
          · exfalso; apply ha_ne0; simpa [h1] using hsum
        · intro x
          rw [ha_eq x]
          constructor
          · intro hne j; fin_cases j
            exact (z2_add_right_cancel ((z2_ne_zero_iff _).mp hne)).trans (add_comm 1 (h 0))
          · intro hall
            have h0 := hall 0
            rw [h0, z2_add_one_add]; decide
    · -- `r = 2`
      rcases rm_deg2_low_weight hrn hdeg hpos hlt with ⟨hw, heq⟩ | ⟨hn4, hw⟩
      · exact Or.inl ⟨hw, heq⟩
      · right; refine ⟨by omega, by omega, hw, Fin.elim0, Fin.elim0, ?_, ?_⟩
        · intro μ _; funext j; exact Fin.elim0 j
        · intro _ _ j; exact Fin.elim0 j
    · -- `r = r' + 3 ≥ 3`!
      by_cases hnr : n = r' + 3
      · subst hnr
        have hsub : r' + 3 - (r' + 3) = 0 := Nat.sub_self _
        rw [hsub, pow_zero] at hlt ⊢
        have hw1 : f2Wt h = 1 := by omega
        exact Or.inl ⟨hw1, eqAffSubspace_of_wt_one hw1⟩
      · by_cases hnr1 : n = r' + 4
        · subst hnr1
          have hev : Even (f2Wt h) := rm_even_weight_of_deg_lt_n hdeg
          obtain ⟨k, hk⟩ := hev
          have hsub : r' + 4 - (r' + 3) = 1 := by omega
          rw [hsub] at hlt ⊢
          have hw2 : f2Wt h = 2 := by omega
          exact Or.inl ⟨hw2, eqAffSubspace_of_wt_two hw2⟩
        · -- `n ≥ r' + 5`, write `n = m' + 2` with `r' + 4 ≤ m' + 1`!
          obtain ⟨m', rfl⟩ : ∃ m', n = m' + 2 := ⟨n - 2, by omega⟩
          have hrm : r' + 4 ≤ m' + 1 := by omega
          let m := m' + 1
          let r := r' + 3
          -- Helper: if `supp(h)` lies in ANY affine hyperplane `{f2Dot a x = b}`, drop to `(r - 1, m)`!
          have h_of_hyperplane :
              ∀ (a : F2Vec (m' + 2)) (i₀ : Fin (m' + 2)) (b : ZMod 2),
                a i₀ = 1 → (∀ x, f2Dot a x = b + 1 → h x = 0) →
                (f2Wt h = 2 ^ ((m' + 2) - r) ∧ EqAffSubspace (k := r) h) ∨
                (2 ≤ r ∧ r + 2 ≤ m' + 2 ∧ 2 * f2Wt h = 3 * 2 ^ ((m' + 2) - r) ∧ HasAffSupp (k := r - 2) h) := by
            intro a i₀ b ha hvan
            let hb : F2Vec m → ZMod 2 := fun y => h (hpEmbed a i₀ b y)
            have hwt_hb : f2Wt hb = f2Wt h := by
              have hsp := f2Wt_split_hyperplane ha h
              have hother : f2Wt (fun y => h (hpEmbed a i₀ (b + 1) y)) = 0 := by
                rw [f2Wt_eq_zero_iff]; intro y; exact hvan _ (f2Dot_hpEmbed ha (b + 1) y)
              rcases z2_eq_zero_or_one b with rfl | rfl
              · simp only [zero_add] at hother
                change f2Wt (fun y => h (hpEmbed a i₀ 0 y)) = f2Wt h
                omega
              · simp only [z2_add_self] at hother
                change f2Wt (fun y => h (hpEmbed a i₀ 1 y)) = f2Wt h
                omega
            have hdeg_hb : rmDegLe (r' + 2) hb := rmDegLe_vanish_hyperplane ha b hdeg hvan
            have hsub_eq : m - (r' + 2) = (m' + 2) - r := by omega
            have hrec := ih m (by omega) (r := r' + 2) (by omega) hdeg_hb
              (by rw [hwt_hb]; exact hpos) (by rw [hsub_eq, hwt_hb]; exact hlt)
            rcases hrec with ⟨hw, ⟨vs, c, hli, hsupp⟩⟩ | ⟨_, _, hw, ⟨vs, c, hli, hsupp⟩⟩
            · left
              refine ⟨by rw [← hwt_hb, hw, hsub_eq], ?_⟩
              refine ⟨Fin.cons a (fun j => hpLiftVec i₀ (vs j)), Fin.cons b c,
                linIndep_cons_hyperplane ha hli, ?_⟩
              intro x; constructor
              · intro hx j
                have hxb : f2Dot a x = b := by
                  by_contra hne
                  exact hx (hvan x ((z2_add_or_eq _ _).resolve_right hne))
                refine Fin.cases hxb (fun k => ?_) j
                rw [Fin.cons_succ, Fin.cons_succ, f2Dot_hpLiftVec]
                have hne_y : hb (hpProj i₀ x) ≠ 0 := by dsimp only [hb]; rwa [hpEmbed_hpProj ha hxb]
                exact (hsupp (hpProj i₀ x)).mp hne_y k
              · intro hall
                have hxb : f2Dot a x = b := hall 0
                have hrest : ∀ k : Fin (r' + 2), f2Dot (vs k) (hpProj i₀ x) = c k := fun k => by
                  simpa [Fin.cons_succ, f2Dot_hpLiftVec] using hall k.succ
                have hne_y : hb (hpProj i₀ x) ≠ 0 := (hsupp (hpProj i₀ x)).mpr hrest
                dsimp only [hb] at hne_y; rwa [hpEmbed_hpProj ha hxb] at hne_y
            · right
              refine ⟨by omega, by omega, by rw [← hwt_hb, hw, hsub_eq], ?_⟩
              have hrc : r - 2 = r' + 1 := by omega
              rw [hrc]
              refine ⟨Fin.cons a (fun j => hpLiftVec i₀ (vs j)), Fin.cons b c,
                linIndep_cons_hyperplane ha hli, ?_⟩
              intro x hx j
              have hxb : f2Dot a x = b := by
                by_contra hne
                exact hx (hvan x ((z2_add_or_eq _ _).resolve_right hne))
              refine Fin.cases hxb (fun k => ?_) j
              rw [Fin.cons_succ, Fin.cons_succ, f2Dot_hpLiftVec]
              have hne_y : hb (hpProj i₀ x) ≠ 0 := by dsimp only [hb]; rwa [hpEmbed_hpProj ha hxb]
              exact hsupp (hpProj i₀ x) hne_y k
          by_contra hnot
          have hno_hp : ∀ (a : F2Vec (m' + 2)) (i₀ : Fin (m' + 2)) (b : ZMod 2),
              a i₀ = 1 → 0 < f2Wt (fun y => h (hpEmbed a i₀ b y)) := by
            intro a i₀ b ha
            by_contra h0
            have hw0 : f2Wt (fun y => h (hpEmbed a i₀ b y)) = 0 := by omega
            have hvan : ∀ x, f2Dot a x = (b + 1) + 1 → h x = 0 := by
              intro x hx
              have hxb : f2Dot a x = b := by simpa [add_assoc, z2_add_self] using hx
              rw [← hpEmbed_hpProj ha hxb]
              exact (f2Wt_eq_zero_iff _).mp hw0 (hpProj i₀ x)
            exact hnot (h_of_hyperplane a i₀ (b + 1) ha hvan)
          let a0 : F2Vec (m' + 2) := Pi.single (0 : Fin (m' + 2)) (1 : ZMod 2)
          have ha0 : a0 0 = 1 := by simp [a0]
          let w0 := f2Wt (fun y => h (hpEmbed a0 0 0 y))
          let w1 := f2Wt (fun y => h (hpEmbed a0 0 1 y))
          have hsp0 : f2Wt h = w0 + w1 := f2Wt_split_hyperplane ha0 h
          have hex_min : ∃ b_min : ZMod 2,
              f2Wt (fun y => h (hpEmbed a0 0 b_min y)) ≤ f2Wt (fun y => h (hpEmbed a0 0 (b_min + 1) y)) := by
            by_cases hle : w0 ≤ w1
            · exact ⟨0, by simpa [w0, w1] using hle⟩
            · exact ⟨1, by simpa [w0, w1, z2_add_self] using Nat.le_of_not_le hle⟩
          obtain ⟨b_min, hb_le⟩ := hex_min
          let h_min : F2Vec m → ZMod 2 := fun y => h (hpEmbed a0 0 b_min y)
          let h_max : F2Vec m → ZMod 2 := fun y => h (hpEmbed a0 0 (b_min + 1) y)
          have hsp_m : f2Wt h = f2Wt h_min + f2Wt h_max := by
            rcases z2_eq_zero_or_one b_min with rfl | rfl
            · simpa [h_min, h_max, w0, w1] using hsp0
            · simpa [h_min, h_max, w0, w1, z2_add_self, add_comm] using hsp0
          have hpow_2d : 2 ^ ((m' + 2) - r) = 2 * 2 ^ (m - r) := by
            have : (m' + 2) - r = (m - r) + 1 := by omega
            rw [this, pow_succ]; ring
          have hlt_2d : 4 * f2Wt h < 7 * (2 * 2 ^ (m - r)) := by rw [← hpow_2d]; exact hlt
          have hb_le' : f2Wt h_min ≤ f2Wt h_max := hb_le
          have hmin_lt : 4 * f2Wt h_min < 7 * 2 ^ (m - r) := by omega
          rcases ih m (by omega) (r := r) (by omega) (rmDegLe_comp_hpEmbed a0 0 b_min hdeg)
              (hno_hp a0 0 b_min ha0) hmin_lt with ⟨hw_d, _⟩ | ⟨_, _, hw_32, ⟨vs, c, hli, hsupp_min⟩⟩
          · exact kt_subcaseA_contra hrm hdeg hlt (ih m (by omega)) (ih m' (by omega)) hno_hp ha0 b_min hw_d
          · have hr2_pos : 0 < r - 2 := by omega
            let j0 : Fin (r - 2) := ⟨0, hr2_pos⟩
            have hv0_ne : vs j0 ≠ 0 := by
              intro h0'
              have hμ : (Pi.single j0 (1 : ZMod 2) : F2Vec (r - 2)) = 0 := by
                apply hli
                rw [Finset.sum_eq_single j0]
                · simp [h0']
                · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
                · intro hj'; exact absurd (Finset.mem_univ j0) hj'
              have := congrFun hμ j0; simp at this
            have h32' : 2 * f2Wt h_min = 3 * 2 ^ (m - r) := hw_32
            have hmax_lt : f2Wt h_max < 2 * 2 ^ (m - r) := by omega
            exact kt_subcaseB_contra (by omega) hdeg hno_hp b_min hmax_lt (vs j0) hv0_ne (c j0)
              (fun y hy => hsupp_min y hy j0)

/-! ### Part 8: Bridge from `evenPartInt f` to `F2Vec 14 → ZMod 2` and Unconditional `S_13(f) ≤ 1`! -/

private def boolToF2Vec {n : ℕ} (x : Fin n → Bool) : F2Vec n :=
  fun i => if x i then 1 else 0

private def f2VecToBool {n : ℕ} (x : F2Vec n) : Fin n → Bool :=
  fun i => decide (x i = 1)

private lemma f2VecToBool_boolToF2Vec {n : ℕ} (x : Fin n → Bool) :
    f2VecToBool (boolToF2Vec x) = x := by
  funext i; cases h : x i <;> simp [boolToF2Vec, f2VecToBool, h]

private lemma boolToF2Vec_f2VecToBool {n : ℕ} (x : F2Vec n) :
    boolToF2Vec (f2VecToBool x) = x := by
  funext i; rcases z2_eq_zero_or_one (x i) with h | h <;> simp [boolToF2Vec, f2VecToBool, h]

private lemma rmDegLe_monomial {n : ℕ} :
    ∀ {r : ℕ} (S : Finset (Fin n)), S.card ≤ r →
      rmDegLe r (fun x : F2Vec n => ∏ i ∈ S, x i)
  | 0, S, hS => by
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe; intro _ _; simp
  | r + 1, S, hS => by
      intro v
      have hexp :
          f2Deriv v (fun x : F2Vec n => ∏ i ∈ S, x i) =
            fun x => ∑ T ∈ S.powerset.erase S, (∏ i ∈ S \ T, v i) * (∏ i ∈ T, x i) := by
        funext x
        simp only [f2Deriv, Pi.add_apply]
        have hprod : ∏ i ∈ S, (x i + v i) = ∑ T ∈ S.powerset, (∏ i ∈ T, x i) * (∏ i ∈ S \ T, v i) := by
          rw [Finset.prod_add]
        rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl S))]
        simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]
        rw [add_comm (∏ i ∈ S, x i), add_assoc, z2_add_self, add_zero]
        apply Finset.sum_congr rfl; intro T _; ring
      rw [hexp]
      have hsum_rm : ∀ (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ZMod 2),
          (∀ T ∈ F, T.card ≤ r) →
          rmDegLe r (fun x : F2Vec n => ∑ T ∈ F, c T * (∏ i ∈ T, x i)) := by
        intro F c hF
        induction F using Finset.induction with
        | empty => simpa using rmDegLe_const r (0 : ZMod 2)
        | insert T F hTF ih =>
            have h1 : rmDegLe r (fun x : F2Vec n => c T * (∏ i ∈ T, x i)) := by
              rcases z2_eq_zero_or_one (c T) with h0 | h1'
              · simpa [h0] using rmDegLe_const r (0 : ZMod 2)
              · simpa [h1'] using rmDegLe_monomial T (hF T (Finset.mem_insert_self T F))
            have h2 := ih (fun U hU => hF U (Finset.mem_insert_of_mem hU))
            have heq : (fun x : F2Vec n => ∑ U ∈ insert T F, c U * (∏ i ∈ U, x i)) =
                fun x => c T * (∏ i ∈ T, x i) + ∑ U ∈ F, c U * (∏ i ∈ U, x i) := by
              funext x; exact Finset.sum_insert hTF
            rw [heq]; exact rmDegLe_add h1 h2
      apply hsum_rm
      intro T hT
      have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
      have hne := (Finset.mem_erase.mp hT).1
      have hlt : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      omega

private lemma rmDegLe_sum_monomials {n r : ℕ} (F : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → ZMod 2) (hF : ∀ S ∈ F, S.card ≤ r) :
    rmDegLe r (fun x : F2Vec n => ∑ S ∈ F, c S * (∏ i ∈ S, x i)) := by
  induction F using Finset.induction with
  | empty => simpa using rmDegLe_const r (0 : ZMod 2)
  | insert S F hSF ih =>
      have h1 : rmDegLe r (fun x : F2Vec n => c S * (∏ i ∈ S, x i)) := by
        rcases z2_eq_zero_or_one (c S) with h0 | h1'
        · simpa [h0] using rmDegLe_const r (0 : ZMod 2)
        · simpa [h1'] using rmDegLe_monomial S (hF S (Finset.mem_insert_self S F))
      have h2 := ih (fun U hU => hF U (Finset.mem_insert_of_mem hU))
      have heq : (fun x : F2Vec n => ∑ U ∈ insert S F, c U * (∏ i ∈ U, x i)) =
          fun x => c S * (∏ i ∈ S, x i) + ∑ U ∈ F, c U * (∏ i ∈ U, x i) := by
        funext x; exact Finset.sum_insert hSF
      rw [heq]; exact rmDegLe_add h1 h2

/-- Convert `evenPartInt f` to its mod-2 support indicator `gBar : F2Vec 14 → ZMod 2` in `RM(4, 14)`. -/
private lemma evenPartInt_supp_in_RM4 (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) :
    let gBar : F2Vec 14 → ZMod 2 := fun x => if evenPartInt f (f2VecToBool x) ≠ 0 then 1 else 0
    rmDegLe 4 gBar ∧
    (f2Wt gBar : ℤ) = 64 * (∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2) := by
  intro gBar
  let gInt : (Fin 14 → Bool) → ℤ := fun x => 1 - boolToInt (f x) - boolToInt (f (fun i => !x i))
  have hgInt_eq : ∀ x, evenPartInt f x = 16 * gInt x := by
    intro x; unfold evenPartInt hInt gInt; ring
  let mCoeff : Finset (Fin 14) → ℤ := fun S =>
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * gInt (indicator T)
  have hmobius : ∀ x : Fin 14 → Bool,
      gInt x = ∑ S : Finset (Fin 14), mCoeff S * (if S ⊆ supportOf x then 1 else 0) := by
    intro x
    let X := supportOf x
    have hX : indicator X = x := indicator_supportOf x
    calc gInt x = gInt (indicator X) := by rw [hX]
      _ = ∑ T ∈ X.powerset, gInt (indicator T) * (if T = X then (1 : ℤ) else 0) := by
          rw [Finset.sum_eq_single X]
          · simp
          · intro T _ hTX; simp [hTX]
          · intro hX'; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl X)) hX'
      _ = ∑ T ∈ X.powerset, gInt (indicator T) *
            ∑ U ∈ (X \ T).powerset, (-1 : ℤ) ^ U.card := by
          apply Finset.sum_congr rfl; intro T hT
          congr 1
          have hTX : T ⊆ X := Finset.mem_powerset.mp hT
          by_cases hEq : T = X
          · subst hEq; simp
          · simp only [hEq, ↓reduceIte]
            have hne : (X \ T).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hEq (Finset.Subset.antisymm hTX h))
            have hzero : ∑ U ∈ (X \ T).powerset, (-1 : ℤ) ^ U.card = 0 := by
              have h2 : ∏ _i ∈ (X \ T), ((-1 : ℤ) + (1 : ℤ)) = 0 := by
                obtain ⟨i, hi⟩ := hne
                exact Finset.prod_eq_zero hi (by norm_num)
              rw [Finset.prod_add] at h2
              simp only [Finset.prod_const, one_pow, mul_one] at h2
              exact h2
            exact hzero.symm
      _ = ∑ S ∈ X.powerset, mCoeff S := by
          simp_rw [Finset.mul_sum, mCoeff]
          rw [Finset.sum_sigma', Finset.sum_sigma']
          symm
          apply Finset.sum_nbij (fun p : Σ S : Finset (Fin 14), Finset (Fin 14) =>
              (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin 14), Finset (Fin 14)))
          · intro ⟨S, T⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
            exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 (Finset.Subset.refl T)⟩
          · intro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ hEq
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
            obtain ⟨rfl, hsd⟩ := hEq
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
            have hS : S₁ = S₂ := by
              rw [← Finset.union_sdiff_of_subset hp₁.2, ← Finset.union_sdiff_of_subset hp₂.2, hsd]
            subst hS; rfl
          · intro ⟨T, U⟩ hp
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset] at hp
            have hdisj : Disjoint T U :=
              Finset.disjoint_of_subset_right hp.2 Finset.disjoint_sdiff
            refine ⟨⟨T ∪ U, T⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
              ⟨Finset.mem_powerset.mpr (Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset)),
               Finset.mem_powerset.mpr Finset.subset_union_left⟩), ?_⟩
            exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
          · intro ⟨S, T⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
            rw [Finset.card_sdiff_of_subset hp.2, mul_comm]
      _ = ∑ S : Finset (Fin 14), mCoeff S * (if S ⊆ X then 1 else 0) := by
          simp only [mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext S; simp [Finset.mem_powerset]
  have hm_zero : ∀ S : Finset (Fin 14), 4 < S.card → mCoeff S = 0 := by
    intro S hS
    have h16 : 16 * mCoeff S = 0 := by
      unfold mCoeff
      rw [Finset.mul_sum]
      calc ∑ T ∈ S.powerset, 16 * ((-1 : ℤ) ^ (S.card - T.card) * gInt (indicator T))
          = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * evenPartInt f (indicator T) := by
            apply Finset.sum_congr rfl; intro T _; rw [hgInt_eq]; ring
        _ = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
              ∑ U ∈ evenSubsetsLe4, zCoeff f U * walshSign U (indicator T) := by
            apply Finset.sum_congr rfl; intro T _; rw [evenPartInt_eq_sum f hdeg]
        _ = ∑ U ∈ evenSubsetsLe4, zCoeff f U *
              ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * walshSign U (indicator T) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro U _
            apply Finset.sum_congr rfl; intro T _; ring
        _ = 0 := by
            apply Finset.sum_eq_zero; intro U hU
            have hU_le4 : U.card ≤ 4 := by
              have hle5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
              obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hU).2
              omega
            have hnot_sub : ¬ S ⊆ U := fun h => by
              have := Finset.card_le_card h; omega
            obtain ⟨i₀, hi₀S, hi₀U⟩ : ∃ i₀ ∈ S, i₀ ∉ U := by
              by_contra hall; push Not at hall; exact hnot_sub hall
            have hinner : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * walshSign U (indicator T) = 0 := by
              have hS_split : S.powerset =
                  (S.erase i₀).powerset ∪ ((S.erase i₀).powerset.image (insert i₀)) := by
                ext T; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
                constructor
                · intro hTS
                  by_cases hi : i₀ ∈ T
                  · right; refine ⟨T.erase i₀, ?_, Finset.insert_erase hi⟩
                    intro j hj; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hTS (Finset.mem_erase.mp hj).2⟩
                  · left; intro j hj; exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), hTS hj⟩
                · rintro (h | ⟨T', hT', rfl⟩)
                  · exact h.trans (Finset.erase_subset i₀ S)
                  · exact Finset.insert_subset hi₀S (hT'.trans (Finset.erase_subset i₀ S))
              have hdisj : Disjoint (S.erase i₀).powerset ((S.erase i₀).powerset.image (insert i₀)) := by
                rw [Finset.disjoint_left]; intro T h1 h2
                obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp h2
                have := Finset.mem_powerset.mp h1 (Finset.mem_insert_self i₀ T')
                exact (Finset.mem_erase.mp this).1 rfl
              rw [hS_split, Finset.sum_union hdisj, Finset.sum_image]
              · rw [← Finset.sum_add_distrib]
                apply Finset.sum_eq_zero; intro T hT
                have hnot : i₀ ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
                have hTS : T ⊆ S := (Finset.mem_powerset.mp hT).trans (Finset.erase_subset i₀ S)
                have hcard_lt : T.card < S.card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun h => hnot (h ▸ hi₀S)⟩)
                have hw_eq : walshSign U (indicator (insert i₀ T)) = walshSign U (indicator T) := by
                  unfold walshSign; apply Finset.prod_congr rfl; intro j hj
                  have hjne : j ≠ i₀ := fun h => hi₀U (h ▸ hj)
                  simp [indicator, hjne]
                rw [hw_eq, Finset.card_insert_of_notMem hnot]
                have hsub : S.card - T.card = (S.card - (T.card + 1)) + 1 := by omega
                rw [hsub, pow_succ]; ring
              · intro T₁ hT₁ T₂ hT₂ hEq
                have h1 : i₀ ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
                have h2 : i₀ ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
                have := congrArg (fun A => A.erase i₀) hEq
                rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
            rw [hinner, mul_zero]
    omega
  constructor
  · have hgBar_eq : gBar =
        fun x : F2Vec 14 =>
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun S => S.card ≤ 4),
            (mCoeff S : ZMod 2) * (∏ i ∈ S, x i) := by
      funext x
      have hcast : (gInt (f2VecToBool x) : ZMod 2) = gBar x := by
        have h16 := hgInt_eq (f2VecToBool x)
        rcases evenPartInt_values f (f2VecToBool x) with hm1 | h0 | h1
        · have : gInt (f2VecToBool x) = -1 := by omega
          simp [gBar, hm1, this]
        · have : gInt (f2VecToBool x) = 0 := by omega
          simp [gBar, h0, this]
        · have : gInt (f2VecToBool x) = 1 := by omega
          simp [gBar, h1, this]
      rw [← hcast, hmobius (f2VecToBool x), Int.cast_sum]
      have hcast_terms :
          ∑ S : Finset (Fin 14), ((mCoeff S * (if S ⊆ supportOf (f2VecToBool x) then (1 : ℤ) else 0) : ℤ) : ZMod 2) =
            ∑ S : Finset (Fin 14), (mCoeff S : ZMod 2) * (if S ⊆ supportOf (f2VecToBool x) then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl; intro S _
        split_ifs <;> simp
      rw [hcast_terms]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun S : Finset (Fin 14) => S.card ≤ 4)]
      have hhi : ∑ S ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun S => ¬ S.card ≤ 4),
          (mCoeff S : ZMod 2) * (if S ⊆ supportOf (f2VecToBool x) then (1 : ZMod 2) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro S hS
        have hgt : 4 < S.card := by have := (Finset.mem_filter.mp hS).2; omega
        rw [hm_zero S hgt]; simp
      rw [hhi, add_zero]
      apply Finset.sum_congr rfl; intro S _
      apply congrArg ((mCoeff S : ZMod 2) * ·)
      by_cases hsub : S ⊆ supportOf (f2VecToBool x)
      · simp only [hsub, ↓reduceIte]
        symm; apply Finset.prod_eq_one; intro i hi
        have := mem_supportOf.mp (hsub hi)
        simpa [f2VecToBool] using this
      · simp only [hsub, ↓reduceIte]
        obtain ⟨i, hiS, hiNot⟩ : ∃ i ∈ S, i ∉ supportOf (f2VecToBool x) := by
          by_contra hall; push Not at hall; exact hsub hall
        have hxi0 : x i = 0 := by
          have : f2VecToBool x i = false := by
            by_contra h; exact hiNot (mem_supportOf.mpr (by simpa using h))
          rcases z2_eq_zero_or_one (x i) with h0 | h1
          · exact h0
          · simp [f2VecToBool, h1] at this
        symm; exact Finset.prod_eq_zero hiS hxi0
    rw [hgBar_eq]
    exact rmDegLe_sum_monomials _ _ (fun S hS => (Finset.mem_filter.mp hS).2)
  · have hP := parseval_evenPartInt f hdeg
    have hsum_sq :
        ∑ x : Fin 14 → Bool, (evenPartInt f x) ^ 2 = 256 * (f2Wt gBar : ℤ) := by
      have hcard_eq :
          (Finset.univ.filter (fun x : Fin 14 → Bool => evenPartInt f x ≠ 0)).card = f2Wt gBar := by
        unfold f2Wt
        apply Finset.card_bij (fun x _ => boolToF2Vec x)
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [gBar, f2VecToBool_boolToF2Vec, (Finset.mem_filter.mp hx).2]⟩
        · intro x₁ _ x₂ _ hEq
          have := congrArg f2VecToBool hEq
          rwa [f2VecToBool_boolToF2Vec, f2VecToBool_boolToF2Vec] at this
        · intro x hx
          refine ⟨f2VecToBool x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, boolToF2Vec_f2VecToBool x⟩
          have := (Finset.mem_filter.mp hx).2
          dsimp only [gBar] at this
          split_ifs at this with hne
          · exact hne
          · exact absurd rfl this
      rw [← hcard_eq, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rcases evenPartInt_values f x with hm1 | h0 | h1
      · simp [hm1]
      · simp [h0]
      · simp [h1]
    linarith

/-- Helper: convert `f2Dot v (boolToF2Vec x) = c` to `walshSign l x = s`! -/
private lemma f2Dot_eq_walshSign (v : F2Vec 14) (c : ZMod 2) :
    let l : Finset (Fin 14) := Finset.univ.filter (fun i => v i = 1)
    let s : ℤ := if c = 1 then -1 else 1
    (v ≠ 0 → l ≠ ∅) ∧ (s = 1 ∨ s = -1) ∧
    (∀ x : Fin 14 → Bool, f2Dot v (boolToF2Vec x) = c → walshSign l x = s) := by
  intro l s
  refine ⟨?_, ?_, ?_⟩
  · intro hv hl
    apply hv; funext i
    rcases z2_eq_zero_or_one (v i) with h0 | h1
    · exact h0
    · exfalso
      have : i ∈ l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [hl] at this; exact Finset.notMem_empty i this
  · rcases z2_eq_zero_or_one c with rfl | rfl <;> simp [s]
  · intro x hdot
    have hcard_parity :
        f2Dot v (boolToF2Vec x) =
          (((l.filter (fun i => x i = true)).card : ℕ) : ZMod 2) := by
      unfold f2Dot
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [← Finset.sum_filter]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin 14 => v i = 1)]
      have h0' : ∑ i ∈ Finset.univ.filter (fun i : Fin 14 => ¬ v i = 1), v i * boolToF2Vec x i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hne : v i ≠ 1 := (Finset.mem_filter.mp hi).2
        rcases z2_eq_zero_or_one (v i) with h0 | h1
        · simp [h0]
        · exact absurd h1 hne
      rw [h0', add_zero]
      have hfilt_eq : Finset.univ.filter (fun i : Fin 14 => v i = 1) = l := rfl
      rw [hfilt_eq]
      rw [← Finset.sum_filter_add_sum_filter_not (s := l) (p := fun i : Fin 14 => x i = true)]
      have hfx : ∑ i ∈ l.filter (fun i : Fin 14 => ¬ x i = true), v i * boolToF2Vec x i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hx : x i = false := by simpa using (Finset.mem_filter.mp hi).2
        simp [boolToF2Vec, hx]
      rw [hfx, add_zero]
      apply Finset.sum_congr rfl; intro i hi
      obtain ⟨hl', hx⟩ := Finset.mem_filter.mp hi
      have hvi : v i = 1 := (Finset.mem_filter.mp hl').2
      simp [hvi, boolToF2Vec, hx]
    have hwalsh : walshSign l x = (-1 : ℤ) ^ (l.filter (fun i => x i = true)).card := by
      unfold walshSign
      rw [← Finset.prod_filter_mul_prod_filter_not l (fun i => x i = true)]
      have h1' : ∏ i ∈ l.filter (fun i => ¬ x i = true), (if x i = true then (-1 : ℤ) else 1) = 1 :=
        Finset.prod_eq_one (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      have h2' : ∏ i ∈ l.filter (fun i => x i = true), (if x i = true then (-1 : ℤ) else 1) =
          (-1 : ℤ) ^ (l.filter (fun i => x i = true)).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      rw [h1', h2', mul_one]
    rw [hwalsh]
    rw [hcard_parity] at hdot
    have hmod : ((l.filter (fun i => x i = true)).card % 2 : ℕ) = c.val := by
      have := congrArg ZMod.val hdot
      simpa [ZMod.val_natCast] using this
    rcases z2_eq_zero_or_one c with rfl | rfl
    · simp only [ZMod.val_zero] at hmod
      have hev : Even (l.filter (fun i => x i = true)).card := Nat.even_iff.mpr hmod
      simpa [s] using hev.neg_one_pow
    · simp only [ZMod.val_one] at hmod
      have hodd : Odd (l.filter (fun i => x i = true)).card := Nat.odd_iff.mpr hmod
      simpa [s] using hodd.neg_one_pow

/-- **UNCONDITIONAL THEOREM (`S_13(f) ≤ 1`)**:
Every normalized `(14, 5)` Boolean function satisfies `S_13(f) ≤ 1`!
Zero external coding-theory assumptions — combines `antipodal_defect_sum_le_two`,
`layer13_eq_2_forces_layerA0_zero_or_one`, `kasami_tokura_low_weight`,
`p21_no_zero_even_slack_deg5_dim14`, and `p19_no_codim2_affine_support_deg5_dim14`. -/
theorem layer13_le_one_deg5_dim14_proof (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    layerTrueCard f 13 ≤ 1 := by
  by_contra hgt
  have hdef := antipodal_defect_sum_le_two_deg5_dim14_proof f hdeg h0 h1
  change 89 + layerTrueCard f 13 ≤ layerTrueCard f 2 at hdef
  have hS2_le91 : layerTrueCard f 2 ≤ 91 := by
    have hsub :
        Finset.univ.filter (fun x : Fin 14 → Bool =>
            (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true) ⊆
          Finset.univ.filter (fun x : Fin 14 → Bool =>
            (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2) :=
      fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
    have h91 : (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)).card = 91 := by
      have hbij :
          (Finset.univ.filter (fun x : Fin 14 → Bool =>
              (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)).card =
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))).card := by
        apply Finset.card_bij (fun x _ => supportOf x)
        · intro x hx
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ hEq
          rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
        · intro P hP
          refine ⟨indicator P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, supportOf_indicator P⟩
          change (supportOf (indicator P)).card = 2
          rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hP).2
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    exact (Finset.card_le_card hsub).trans (le_of_eq h91)
  have hS13 : layerTrueCard f 13 = 2 := by omega
  obtain ⟨hS2, ha01⟩ := layer13_eq_2_forces_layerA0_zero_or_one f hdeg h0 h1 hS13
  obtain ⟨hdeg_g, hwt_g⟩ := evenPartInt_supp_in_RM4 f hdeg
  let gBar : F2Vec 14 → ZMod 2 := fun x => if evenPartInt f (f2VecToBool x) ≠ 0 then 1 else 0
  change (f2Wt gBar : ℤ) = 64 * (∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2) at hwt_g
  have hE_ub := even_energy_le_rigidity_rhs f hdeg h0 h1
  rw [hS2, hS13] at hE_ub
  have hg_pos : 0 < f2Wt gBar := by
    rw [f2Wt_pos_iff]
    have hpos13 : 0 < (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card := by
      change 0 < layerTrueCard f 13; omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos13
    obtain ⟨_, hcard13, hfx0⟩ := Finset.mem_filter.mp hx₀
    let comp : Fin 14 → Bool := fun j => !x₀ j
    have hcomp_card : (Finset.univ.filter (fun i : Fin 14 => comp i = true)).card = 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 14)))
        (p := fun i => x₀ i = true)
      have h14 : (Finset.univ : Finset (Fin 14)).card = 14 := by simp
      have heq : Finset.univ.filter (fun i : Fin 14 => comp i = true) =
          Finset.univ.filter (fun i : Fin 14 => ¬ x₀ i = true) := by
        ext i; simp [comp]
      rw [heq]; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcomp_card
    have hcomp_eq : comp = fun j => decide (j = u) := by
      funext j
      have hmem : j ∈ Finset.univ.filter (fun i : Fin 14 => comp i = true) ↔ j = u := by
        rw [hu, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hju : j = u
      · subst hju; simp; exact hmem.mpr rfl
      · have : comp j ≠ true := fun h => hju (hmem.mp h)
        cases hc : comp j <;> simp_all
    have hcomp_comp : (fun j : Fin 14 => !comp j) = x₀ := by
      funext j; simp [comp]
    refine ⟨boolToF2Vec comp, ?_⟩
    have hEcomp : evenPartInt f comp = -16 := by
      unfold evenPartInt hInt
      rw [hcomp_comp, hfx0, hcomp_eq, h1 u]
      norm_num [boolToInt]
    simp [gBar, f2VecToBool_boolToF2Vec, hEcomp]
  have hE_le26 : ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 ≤ 26 := by
    rcases ha01 with ha0 | ha1
    · rw [ha0] at hE_ub; norm_num at hE_ub; omega
    · rw [ha1] at hE_ub; norm_num at hE_ub; omega
  have hlt : 4 * f2Wt gBar < 7 * 2 ^ (14 - 4) := by
    have : (f2Wt gBar : ℤ) ≤ 64 * 26 := by linarith
    omega
  have hKT := kasami_tokura_low_weight (n := 14) (r := 4) (h := gBar)
    (by omega) hdeg_g hg_pos hlt
  rcases ha01 with ha0 | ha1
  · rw [ha0] at hE_ub; norm_num at hE_ub
    have hE16 : ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 = 16 := by
      rcases hKT with ⟨hw1024, _⟩ | ⟨_, _, hw1536, _⟩
      · change f2Wt gBar = 1024 at hw1024
        have : (f2Wt gBar : ℤ) = 1024 := by exact_mod_cast hw1024
        omega
      · change 2 * f2Wt gBar = 3 * 1024 at hw1536
        have : (f2Wt gBar : ℤ) = 1536 := by omega
        omega
    exact p21_no_zero_even_slack_deg5_dim14 f hdeg h0 h1 hS13 ha0 hE16
  · have hE_ge20 : 20 ≤ ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 := by
      obtain ⟨_, hA2, _, hA4, _⟩ := moment_identities_deg5_dim14 f hdeg h0 h1
      rw [hS13, ha1] at hA2 hA4; norm_num at hA2 hA4
      rw [sum_evenSubsetsLe4_eq_layers]
      have hE0 : ∑ T ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2 = 1 := by
        have h0s : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext T; simp
        rw [h0s, Finset.sum_singleton, ← layerA_zero, ha1]; norm_num
      have h2_ge : -layerA f 2 ≤ ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2 := by
        have hnn : 0 ≤ ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T + 1) :=
          Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ -1 <;> nlinarith)
        have hex : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T + 1) =
            (∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) + layerA f 2 := by
          unfold layerA; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro T _; ring
        linarith
      have h4_ge : layerA f 4 ≤ ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2 := by
        have hnn : 0 ≤ ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T - 1) :=
          Finset.sum_nonneg (fun T _ => by by_cases h : zCoeff f T ≤ 0 <;> nlinarith)
        have hex : ∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
            zCoeff f T * (zCoeff f T - 1) =
            (∑ T ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)), (zCoeff f T) ^ 2) - layerA f 4 := by
          unfold layerA; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro T _; ring
        linarith
      linarith
    rcases hKT with ⟨hw1024, _⟩ | ⟨_, _, hw1536, ⟨vs, c, hli, hsupp⟩⟩
    · change f2Wt gBar = 1024 at hw1024
      have : (f2Wt gBar : ℤ) = 1024 := by exact_mod_cast hw1024
      omega
    · have hE24 : ∑ T ∈ evenSubsetsLe4, (zCoeff f T) ^ 2 = 24 := by
        change 2 * f2Wt gBar = 3 * 1024 at hw1536
        have : (f2Wt gBar : ℤ) = 1536 := by omega
        omega
      let l₁ : Finset (Fin 14) := Finset.univ.filter (fun i => vs 0 i = 1)
      let l₂ : Finset (Fin 14) := Finset.univ.filter (fun i => vs 1 i = 1)
      let s₁ : ℤ := if c 0 = 1 then -1 else 1
      let s₂ : ℤ := if c 1 = 1 then -1 else 1
      have hv0_ne : vs 0 ≠ 0 := by
        intro h0'; have := congrFun (hli ![1, 0] (by simp [Fin.sum_univ_two, h0'])) 0; simp at this
      have hv1_ne : vs 1 ≠ 0 := by
        intro h0'; have := congrFun (hli ![0, 1] (by simp [Fin.sum_univ_two, h0'])) 1; simp at this
      have hv01_ne : vs 0 ≠ vs 1 := by
        intro heq
        have hsum : ∑ k : Fin 2, (![1, 1] : F2Vec 2) k • vs k = 0 := by
          simp [Fin.sum_univ_two, heq, f2Vec_add_self]
        have := congrFun (hli ![1, 1] hsum) 0; simp at this
      have hl₁₂ : l₁ ≠ l₂ := by
        intro heq; apply hv01_ne; funext i
        have hi : i ∈ l₁ ↔ i ∈ l₂ := by rw [heq]
        simp only [l₁, l₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases z2_eq_zero_or_one (vs 0 i) with h0' | h1' <;>
          rcases z2_eq_zero_or_one (vs 1 i) with h0'' | h1'' <;> simp_all
      obtain ⟨hl₁_ne, hs₁, hw1⟩ := f2Dot_eq_walshSign (vs 0) (c 0)
      obtain ⟨hl₂_ne, hs₂, hw2⟩ := f2Dot_eq_walshSign (vs 1) (c 1)
      exact p19_no_codim2_affine_support_deg5_dim14 f hdeg h0 h1 hS13 ha1 hE24
        l₁ l₂ (hl₁_ne hv0_ne) (hl₂_ne hv1_ne) hl₁₂ s₁ s₂ hs₁ hs₂
        (fun x hx => by
          have hgne : gBar (boolToF2Vec x) ≠ 0 := by simp [gBar, f2VecToBool_boolToF2Vec, hx]
          exact ⟨hw1 x (hsupp (boolToF2Vec x) hgne 0), hw2 x (hsupp (boolToF2Vec x) hgne 1)⟩)

/-- **UNCONDITIONAL FULL SELF-DUALIZATION REDUCTION THEOREM**:
If there exists ANY normalized `(14, 5)` Boolean function `f`, then there exists a
pointwise self-dual normalized `(14, 5)` Boolean function `F` (`F(!x) = !F(x)` for all `x`,
with `S_2(F) ∈ {89, 90, 91}` and `S_13(F) = 0`)! -/
theorem full_self_dual_reduction_deg5_dim14_proof (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    ∃ F : BooleanFun 14,
      polyDegree F ≤ 5 ∧
      F (fun _ => false) = false ∧
      (∀ i : Fin 14, F (fun j => decide (j = i)) = true) ∧
      (∀ x : Fin 14 → Bool, F (fun j => !x j) = !(F x)) :=
  self_dual_reduction_of_layer13_le_one_deg5_dim14_proof f hdeg h0 h1
    (layer13_le_one_deg5_dim14_proof f hdeg h0 h1)

end DegreeSensitivity
