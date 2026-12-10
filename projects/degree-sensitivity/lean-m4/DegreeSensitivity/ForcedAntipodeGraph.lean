module

public import Init

@[expose] public section

/-
Kernel-Verified Combinatorial Obstruction for the Forced Antipode Theorem on (14, 5):
`no_trifree_2k2free_13_deg45`

Theorem:
  There is NO triangle-free, induced-`2K₂`-free simple graph on `Fin 13` whose vertex
  degrees all lie in `{4, 5}`.

Combined with our exact rational + 5-integer-PSD certificate
(`outputs/forced-antipode-14-5-m2-certificate.json`) proving that any normalized `(14, 5)`
Boolean function with `f(1^14) = 0` forces `d_P ∈ {7, 8}` for all pairs `P` and
`q_Q = 2 + 2 f(Q)` for all 4-subsets `Q`, this completes the proof of the
**Forced Antipode Theorem for (14, 5)**:
  Every normalized Boolean function `f : {0,1}^14 → {0,1}` of real degree `≤ 5`
  satisfies `f(1^14) = true`.

Zero `sorry`, zero `admit`, zero `native_decide`, pure Lean 4 core (standard axioms only).
-/
namespace DegreeSensitivity.ForcedAntipodeGraph

/-- Count elements of `Fin n` satisfying a Boolean predicate `p`. -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
      (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
      countFin n (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Sum a `Nat`-valued function over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      f ⟨n, Nat.lt_succ_self n⟩ +
      sumFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Standalone kernel-checked singleton count on `Fin 13`. -/
theorem countFin_beq_13 (v : Fin 13) : countFin 13 (fun u => u == v) = 1 := by
  revert v; decide

theorem countFin_mono (n : Nat) (p q : Fin n → Bool) (h : ∀ i, p i = true → q i = true) :
    countFin n p ≤ countFin n q := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    simp only [countFin]
    have h1 := ih (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                  (fun i => q ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                  (fun i hp => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hp)
    have htop := h ⟨n, Nat.lt_succ_self n⟩
    by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true
    · have hq : q ⟨n, Nat.lt_succ_self n⟩ = true := htop hp
      simp [hp, hq]; omega
    · simp [hp]
      by_cases hq : q ⟨n, Nat.lt_succ_self n⟩ = true <;> simp [hq] <;> omega

theorem countFin_add_disjoint (n : Nat) (p q : Fin n → Bool)
    (hdisj : ∀ i, p i = true → q i = false) :
    countFin n (fun i => p i || q i) = countFin n p + countFin n q := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    simp only [countFin]
    have h1 := ih (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                  (fun i => q ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                  (fun i hp => hdisj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hp)
    have htop := hdisj ⟨n, Nat.lt_succ_self n⟩
    by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true
    · have hq : q ⟨n, Nat.lt_succ_self n⟩ = false := htop hp
      simp [hp, hq]; omega
    · have hpf : p ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hp
      by_cases hq : q ⟨n, Nat.lt_succ_self n⟩ = true
      · simp [hpf, hq]; omega
      · have hqf : q ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hq
        simp [hpf, hqf]; omega

theorem countFin_congr (n : Nat) (p q : Fin n → Bool) (h : ∀ i, p i = q i) :
    countFin n p = countFin n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin, h ⟨n, Nat.lt_succ_self n⟩]
    rw [ih (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => q ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
           (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem countFin_eq_zero_iff (n : Nat) (p : Fin n → Bool) :
    countFin n p = 0 ↔ ∀ i, p i = false := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [countFin]
    constructor
    · intro h i
      have htop : (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) = 0 := by omega
      have hrest : countFin n (fun j => p ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 := by omega
      have hall := (ih _).mp hrest
      have hi_lt : i.1 < n + 1 := i.2
      by_cases hi : i.1 < n
      · exact hall ⟨i.1, hi⟩
      · have hval : i.1 = n := by omega
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
        subst heq
        by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true
        · simp [hp] at htop
        · exact Bool.eq_false_iff.mpr hp
    · intro hall
      have htop := hall ⟨n, Nat.lt_succ_self n⟩
      have hrest : countFin n (fun j => p ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 :=
        (ih _).mpr (fun j => hall ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      simp [htop, hrest]

theorem exists_of_countFin_pos {n : Nat} {p : Fin n → Bool} (h : 0 < countFin n p) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => simp [countFin] at h
  | succ n ih =>
    simp only [countFin] at h
    by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hp⟩
    · simp [hp] at h
      obtain ⟨j, hj⟩ := ih h
      exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hj⟩

theorem countFin_pos_of_exists {n : Nat} {p : Fin n → Bool} (i : Fin n) (hi : p i = true) :
    0 < countFin n p := by
  by_cases h0 : countFin n p = 0
  · have hf := (countFin_eq_zero_iff n p).mp h0 i
    rw [hi] at hf; cases hf
  · omega

theorem countFin_true (n : Nat) : countFin n (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countFin, ↓reduceIte, ih]; omega

theorem countFin_compl (n : Nat) (p : Fin n → Bool) :
    countFin n p + countFin n (fun i => !p i) = n := by
  have hdisj : ∀ i, p i = true → (!p i) = false := by
    intro i hp; simp [hp]
  have hor : ∀ i, (p i || !p i) = true := by
    intro i; cases p i <;> rfl
  have h1 := countFin_add_disjoint n p (fun i => !p i) hdisj
  rw [countFin_congr n (fun i => p i || !p i) (fun _ => true) hor, countFin_true] at h1
  omega

theorem sumFin_le_sumFin (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := h ⟨n, Nat.lt_succ_self n⟩
    have h2 := ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                  (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                  (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    omega

theorem sumFin_const_mul (n : Nat) (p : Fin n → Bool) (c : Nat) :
    sumFin n (fun i => if p i then c else 0) = c * countFin n p := by
  induction n with
  | zero => simp [sumFin, countFin]
  | succ n ih =>
    simp only [sumFin, countFin]
    have h1 := ih (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true
    · simp only [hp, ↓reduceIte, h1, Nat.mul_add, Nat.mul_one]
    · simp [hp, h1]

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    omega

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, Nat.zero_add]; exact ih

theorem sumFin_comm (n m : Nat) (f : Fin n → Fin m → Nat) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero m).symm
  | succ n ihn =>
    simp only [sumFin]
    rw [ihn (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)]
    rw [← sumFin_add]

theorem countFin_eq_sumFin (n : Nat) (p : Fin n → Bool) :
    countFin n p = sumFin n (fun i => if p i then 1 else 0) := by
  have h := sumFin_const_mul n p 1
  omega

/-- Every nonempty predicate `p` on `Fin n` has a maximizer for any `Nat`-valued `score`. -/
theorem exists_max_on_fin {n : Nat} (p : Fin n → Bool) (score : Fin n → Nat)
    (hne : ∃ i, p i = true) :
    ∃ m : Fin n, p m = true ∧ ∀ i, p i = true → score i ≤ score m := by
  induction n with
  | zero => obtain ⟨i, _⟩ := hne; exact Fin.elim0 i
  | succ n ih =>
    let p' : Fin n → Bool := fun j => p ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let s' : Fin n → Nat := fun j => score ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hsub : ∃ j : Fin n, p' j = true
    · obtain ⟨m', hm'p, hm'max⟩ := ih p' s' hsub
      let mLift : Fin (n + 1) := ⟨m'.1, Nat.lt_succ_of_lt m'.2⟩
      by_cases htop : p top = true
      · by_cases hcmp : score mLift ≤ score top
        · refine ⟨top, htop, ?_⟩
          intro i hi
          have hi_lt : i.1 < n + 1 := i.2
          by_cases hlt : i.1 < n
          · exact Nat.le_trans (hm'max ⟨i.1, hlt⟩ hi) hcmp
          · have hval : i.1 = n := by omega
            have heq : i = top := Fin.ext hval
            subst heq; exact Nat.le_refl _
        · refine ⟨mLift, hm'p, ?_⟩
          intro i hi
          have hi_lt : i.1 < n + 1 := i.2
          by_cases hlt : i.1 < n
          · exact hm'max ⟨i.1, hlt⟩ hi
          · have hval : i.1 = n := by omega
            have heq : i = top := Fin.ext hval
            subst heq; omega
      · refine ⟨mLift, hm'p, ?_⟩
        intro i hi
        have hi_lt : i.1 < n + 1 := i.2
        by_cases hlt : i.1 < n
        · exact hm'max ⟨i.1, hlt⟩ hi
        · have hval : i.1 = n := by omega
          have heq : i = top := Fin.ext hval
          subst heq; exact absurd hi htop
    · obtain ⟨i0, hi0⟩ := hne
      have hi0_lt : i0.1 < n + 1 := i0.2
      have hi0top : i0 = top := by
        by_cases hlt : i0.1 < n
        · exact absurd ⟨⟨i0.1, hlt⟩, hi0⟩ hsub
        · have hval0 : i0.1 = n := by omega
          exact Fin.ext hval0
      subst hi0top
      refine ⟨top, hi0, ?_⟩
      intro i hi
      have hi_lt : i.1 < n + 1 := i.2
      by_cases hlt : i.1 < n
      · exact absurd ⟨⟨i.1, hlt⟩, hi⟩ hsub
      · have hval : i.1 = n := by omega
        have heq : i = top := Fin.ext hval
        subst heq; exact Nat.le_refl _

/-- Standalone chain-graph maximum-degree lemma on `Fin 13`:
    if `U` and `V` are disjoint independent sets in a `2K₂`-free graph with `U` nonempty
    and every `v ∈ V` adjacent to some `u ∈ U`, then there exists `um ∈ U` adjacent to ALL of `V`. -/
private theorem chain_graph_dominating
    (adj : Fin 13 → Fin 13 → Bool)
    (hsymm : ∀ u v, adj u v = adj v u)
    (h2k2free : ∀ a b c d : Fin 13,
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      adj a b = true → adj c d = true →
      adj a c = true ∨ adj a d = true ∨ adj b c = true ∨ adj b d = true)
    (inU inV : Fin 13 → Bool)
    (hUV_disj : ∀ w, inU w = true → inV w = false)
    (hU_indep : ∀ u1 u2, inU u1 = true → inU u2 = true → adj u1 u2 = false)
    (hV_indep : ∀ v1 v2, inV v1 = true → inV v2 = true → adj v1 v2 = false)
    (hU_ne : ∃ u0, inU u0 = true)
    (hV_cov : ∀ v, inV v = true → ∃ u, inU u = true ∧ adj u v = true) :
    ∃ um : Fin 13, inU um = true ∧ ∀ v, inV v = true → adj um v = true := by
  obtain ⟨um, humU, hum_max⟩ :=
    exists_max_on_fin inU (fun u => countFin 13 (fun v => inV v && adj u v)) hU_ne
  refine ⟨um, humU, ?_⟩
  intro v hvV
  cases humv : adj um v
  · exfalso
    obtain ⟨u, huU, huv⟩ := hV_cov v hvV
    have hex_v2 : ∃ v2, inV v2 = true ∧ adj um v2 = true ∧ adj u v2 = false := by
      apply Classical.byContradiction
      intro hnone
      have hsub : ∀ t, (inV t && adj um t) = true → (inV t && adj u t) = true := by
        intro t ht
        have htV := (Bool.and_eq_true _ _).mp ht |>.1
        have htm := (Bool.and_eq_true _ _).mp ht |>.2
        cases hut : adj u t
        · exact absurd ⟨t, htV, htm, hut⟩ hnone
        · simp [htV]
      have hdisj_v : ∀ t, (inV t && adj um t) = true → (t == v) = false := by
        intro t ht
        cases htv : (t == v)
        · rfl
        · have heq : t = v := eq_of_beq htv; subst heq
          have htm := (Bool.and_eq_true _ _).mp ht |>.2
          rw [humv] at htm; cases htm
      have hsub2 : ∀ t, ((inV t && adj um t) || (t == v)) = true → (inV t && adj u t) = true := by
        intro t ht
        rcases (Bool.or_eq_true _ _).mp ht with h1 | h2
        · exact hsub t h1
        · have heq : t = v := eq_of_beq h2; subst heq; simp [hvV, huv]
      have hmono := countFin_mono 13 _ _ hsub2
      rw [countFin_add_disjoint 13 _ _ hdisj_v, countFin_beq_13 v] at hmono
      have hle := hum_max u huU
      omega
    obtain ⟨v2, hv2V, humv2, huv2⟩ := hex_v2
    have hum_ne_u : um ≠ u := fun h => by subst h; rw [huv] at humv; cases humv
    have hum_ne_v : um ≠ v := fun h => by subst h; rw [hUV_disj um humU] at hvV; cases hvV
    have hv2_ne_u : v2 ≠ u := fun h => by subst h; rw [hUV_disj v2 huU] at hv2V; cases hv2V
    have hv2_ne_v : v2 ≠ v := fun h => by subst h; rw [humv] at humv2; cases humv2
    rcases h2k2free um v2 u v hum_ne_u hum_ne_v hv2_ne_u hv2_ne_v humv2 huv with h | h | h | h
    · rw [hU_indep um u humU huU] at h; cases h
    · rw [humv] at h; cases h
    · rw [hsymm v2 u, huv2] at h; cases h
    · rw [hV_indep v2 v hv2V hvV] at h; cases h
  · rfl

/-- Pure arithmetic finale for `no_trifree_2k2free_13_deg45` (both `D = 4` and `D = 5`). -/
private theorem arith_contra_13_deg45 {D a b xc yc rc : Nat}
    (hD4 : 4 ≤ D) (hD5 : D ≤ 5)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = D)
    (hxc1 : 1 ≤ xc) (hyc1 : 1 ≤ yc) (hxca : xc ≤ a) (hycb : yc ≤ b)
    (hpart : xc + yc + rc = 12 - D)
    (hcount : a * xc + b * yc + 4 * rc ≤ D * (D - 1)) : False := by
  have hDcases : D = 4 ∨ D = 5 := by omega
  rcases hDcases with rfl | rfl
  · have hac : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hac with rfl | rfl | rfl
    · have hb3 : b = 3 := by omega
      subst hb3; omega
    · have hb2 : b = 2 := by omega
      subst hb2; omega
    · have hb1 : b = 1 := by omega
      subst hb1; omega
  · have hac : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases hac with rfl | rfl | rfl | rfl
    · have hb4 : b = 4 := by omega
      subst hb4; omega
    · have hb3 : b = 3 := by omega
      subst hb3; omega
    · have hb2 : b = 2 := by omega
      subst hb2; omega
    · have hb1 : b = 1 := by omega
      subst hb1; omega

/-- **Main Combinatorial Obstruction Theorem (Kernel-Verified, Standard Axioms Only)**:
    There is NO triangle-free, induced-`2K₂`-free simple graph on `Fin 13` in which every
    vertex has degree in `{4, 5}`. -/
theorem no_trifree_2k2free_13_deg45
    (adj : Fin 13 → Fin 13 → Bool)
    (hirrefl : ∀ u, adj u u = false)
    (hsymm : ∀ u v, adj u v = adj v u)
    (hdeg_lo : ∀ u, 4 ≤ countFin 13 (fun w => adj u w))
    (hdeg_hi : ∀ u, countFin 13 (fun w => adj u w) ≤ 5)
    (htrifree : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (h2k2free : ∀ a b c d : Fin 13,
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      adj a b = true → adj c d = true →
      adj a c = true ∨ adj a d = true ∨ adj b c = true ∨ adj b d = true) :
    False := by
  let deg : Fin 13 → Nat := fun u => countFin 13 (fun w => adj u w)
  obtain ⟨v, _, hv_max⟩ := exists_max_on_fin (fun _ : Fin 13 => true) deg ⟨⟨0, by decide⟩, rfl⟩
  let D : Nat := deg v
  have hD_lo : 4 ≤ D := hdeg_lo v
  have hD_hi : D ≤ 5 := hdeg_hi v
  have hdeg_le_D : ∀ u, deg u ≤ D := fun u => hv_max u rfl
  let inN : Fin 13 → Bool := fun u => adj v u
  let inM : Fin 13 → Bool := fun u => !(u == v) && !(adj v u)
  have hN_card : countFin 13 inN = D := rfl
  have hv_not_N : inN v = false := hirrefl v
  have hNM_disj : ∀ u, inN u = true → inM u = false := by
    intro u hu; simp [inM, inN] at hu ⊢; intro _; exact hu
  have h_part_card : 1 + countFin 13 inN + countFin 13 inM = 13 := by
    have hv_cnt : countFin 13 (fun u => u == v) = 1 := countFin_beq_13 v
    have hdisj_vN : ∀ u, (u == v) = true → inN u = false := by
      intro u hu
      have heq : u = v := eq_of_beq hu
      subst heq; exact hv_not_N
    have h1 := countFin_add_disjoint 13 (fun u => u == v) inN hdisj_vN
    have hcompl := countFin_compl 13 (fun u => (u == v) || inN u)
    have hM_eq : ∀ u, (!((u == v) || inN u)) = inM u := by
      intro u; simp only [inM, inN]; cases (u == v) <;> cases adj v u <;> rfl
    rw [countFin_congr 13 _ inM hM_eq] at hcompl
    omega
  have hM_card : countFin 13 inM = 12 - D := by omega
  have hN_degM_le : ∀ u, inN u = true → countFin 13 (fun w => inM w && adj u w) ≤ D - 1 := by
    intro u hu
    have huv : adj u v = true := by rw [hsymm]; exact hu
    have hdisj : ∀ w, (w == v) = true → (inM w && adj u w) = false := by
      intro w hw
      have heq : w = v := eq_of_beq hw
      subst heq; simp [inM]
    have hle : countFin 13 (fun w => (w == v) || (inM w && adj u w)) ≤ deg u := by
      apply countFin_mono
      intro w hw
      cases hwv : (w == v)
      · simp [hwv] at hw; exact hw.2
      · have heq : w = v := eq_of_beq hwv
        subst heq; exact huv
    have hadd := countFin_add_disjoint 13 (fun w => w == v) (fun w => inM w && adj u w) hdisj
    have hv_cnt : countFin 13 (fun w => w == v) = 1 := countFin_beq_13 v
    have hdu : deg u ≤ D := hdeg_le_D u
    omega
  let eNM_from_M : Nat := sumFin 13 (fun w => if inM w then countFin 13 (fun u => inN u && adj w u) else 0)
  let eNM_from_N : Nat := sumFin 13 (fun u => if inN u then countFin 13 (fun w => inM w && adj u w) else 0)
  have hEqS : ∀ (f g : Fin 13 → Nat), (∀ i, f i = g i) → sumFin 13 f = sumFin 13 g := by
    intro f g hfg
    have h1 := sumFin_le_sumFin 13 f g (fun i => Nat.le_of_eq (hfg i))
    have h2 := sumFin_le_sumFin 13 g f (fun i => Nat.le_of_eq (hfg i).symm)
    omega
  have heNM_eq : eNM_from_M = eNM_from_N := by
    dsimp only [eNM_from_M, eNM_from_N]
    have hL : ∀ w, (if inM w then countFin 13 (fun u => inN u && adj w u) else 0) =
        sumFin 13 (fun u => if inM w && inN u && adj w u then 1 else 0) := by
      intro w
      cases hmw : inM w
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact (sumFin_zero 13).symm
      · simp only [↓reduceIte, Bool.true_and]
        exact countFin_eq_sumFin 13 (fun u => inN u && adj w u)
    have hR : ∀ u, (if inN u then countFin 13 (fun w => inM w && adj u w) else 0) =
        sumFin 13 (fun w => if inM w && inN u && adj w u then 1 else 0) := by
      intro u
      cases hnu : inN u
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact (sumFin_zero 13).symm
      · simp only [↓reduceIte]
        rw [countFin_eq_sumFin]
        apply hEqS
        intro w; rw [hsymm u w]; cases inM w <;> cases adj w u <;> rfl
    rw [hEqS _ _ hL, hEqS _ _ hR, sumFin_comm]
  have heNM_ub : eNM_from_M ≤ D * (D - 1) := by
    rw [heNM_eq]
    have hle := sumFin_le_sumFin 13
      (fun u => if inN u then countFin 13 (fun w => inM w && adj u w) else 0)
      (fun u => if inN u then (D - 1) else 0)
      (fun u => by
        cases hu : inN u
        · simp
        · simp only [↓reduceIte]; exact hN_degM_le u hu)
    rw [sumFin_const_mul] at hle
    have hmul : (D - 1) * countFin 13 inN = D * (D - 1) := by
      rw [hN_card, Nat.mul_comm]
    omega
  have hM_deg_split : ∀ w, inM w = true →
      countFin 13 (fun u => inN u && adj w u) + countFin 13 (fun z => inM z && adj w z) = deg w := by
    intro w hw
    have hwv : adj w v = false := by
      rw [hsymm]; simp [inM] at hw; exact hw.2
    have hdisj : ∀ u, (inN u && adj w u) = true → (inM u && adj w u) = false := by
      intro u hu
      have h1 : inN u = true := (Bool.and_eq_true _ _).mp hu |>.1
      simp [hNM_disj u h1]
    have heq : ∀ u, ((inN u && adj w u) || (inM u && adj w u)) = adj w u := by
      intro u
      by_cases huv : u = v
      · subst huv; simp [inN, inM, hwv, hirrefl]
      · have hne : (u == v) = false := beq_false_of_ne huv
        cases hvu : adj v u <;> cases hwu : adj w u <;> simp [inN, inM, hne, hvu]
    rw [← countFin_add_disjoint 13 _ _ hdisj, countFin_congr 13 _ _ heq]
  by_cases hM_edge : ∃ x y : Fin 13, inM x = true ∧ inM y = true ∧ adj x y = true
  · obtain ⟨x, y, hxM, hyM, hxy⟩ := hM_edge
    have hedge_part : ∀ w z : Fin 13, inM w = true → inM z = true → adj w z = true →
        (∀ u, inN u = true → adj w u = !(adj z u)) ∧
        1 ≤ countFin 13 (fun u => inN u && adj w u) := by
      intro w z hwM hzM hwz
      have hpart_u : ∀ u, inN u = true → adj w u = !(adj z u) := by
        intro u huN
        cases hwu : adj w u
        · have hvu : adj v u = true := huN
          have hwv : adj v w = false := by simp [inM] at hwM; exact hwM.2
          have hzv : adj v z = false := by simp [inM] at hzM; exact hzM.2
          have hvw_ne : v ≠ w := fun h => by subst h; simp [inM] at hwM
          have hvz_ne : v ≠ z := fun h => by subst h; simp [inM] at hzM
          have huw_ne : u ≠ w := fun h => by subst h; rw [hwv] at hvu; cases hvu
          have huz_ne : u ≠ z := fun h => by subst h; rw [hzv] at hvu; cases hvu
          rcases h2k2free v u w z hvw_ne hvz_ne huw_ne huz_ne hvu hwz with h | h | h | h
          · rw [hwv] at h; cases h
          · rw [hzv] at h; cases h
          · rw [hsymm u w] at h; rw [hwu] at h; cases h
          · rw [hsymm u z] at h; simp [h]
        · have hzu := htrifree z w u (by rw [hsymm]; exact hwz) hwu
          simp [hzu]
      refine ⟨hpart_u, ?_⟩
      by_cases h0 : countFin 13 (fun u => inN u && adj w u) = 0
      · exfalso
        have hw_no_N := (countFin_eq_zero_iff 13 _).mp h0
        have hz_all_N : ∀ u, inN u = true → adj z u = true := by
          intro u huN
          have h1 := hw_no_N u
          simp [huN] at h1
          have h2 := hpart_u u huN
          rw [h1] at h2
          cases hzu : adj z u <;> simp [hzu] at h2; rfl
        have hzN_eq : countFin 13 (fun u => inN u && adj z u) = D := by
          rw [countFin_congr 13 (fun u => inN u && adj z u) inN (fun u => by
            cases hu : inN u
            · rfl
            · simp [hz_all_N u hu])]
        have hzM_pos : 0 < countFin 13 (fun t => inM t && adj z t) :=
          countFin_pos_of_exists w (by rw [hwM, hsymm z w, hwz]; rfl)
        have hsplit := hM_deg_split z hzM
        have hdz := hdeg_le_D z
        omega
      · omega
    let inA : Fin 13 → Bool := fun u => inN u && adj x u
    let inB : Fin 13 → Bool := fun u => inN u && adj y u
    let a : Nat := countFin 13 inA
    let b : Nat := countFin 13 inB
    obtain ⟨hxy_part, ha_pos⟩ := hedge_part x y hxM hyM hxy
    obtain ⟨_, hb_pos⟩ := hedge_part y x hyM hxM (by rw [hsymm]; exact hxy)
    have hAB_disj : ∀ u, inA u = true → inB u = false := by
      intro u hu
      have h1 := (Bool.and_eq_true _ _).mp hu
      have hp := hxy_part u h1.1
      rw [h1.2] at hp
      cases hyu : adj y u <;> simp [inB, hyu] at hp ⊢
    have hAB_union : ∀ u, (inA u || inB u) = inN u := by
      intro u
      cases huN : inN u
      · simp [inA, inB, huN]
      · have hp := hxy_part u huN
        cases hyu : adj y u <;> simp [inA, inB, huN, hp, hyu]
    have hab : a + b = D := by
      have h := countFin_add_disjoint 13 inA inB hAB_disj
      rw [countFin_congr 13 _ inN hAB_union, hN_card] at h
      exact h.symm
    let hasM : Fin 13 → Bool := fun w => decide (0 < countFin 13 (fun z => inM z && adj w z))
    let inX : Fin 13 → Bool := fun w => inM w && hasM w && decide (∀ u : Fin 13, inN u = true → adj w u = adj x u)
    let inY : Fin 13 → Bool := fun w => inM w && hasM w && decide (∀ u : Fin 13, inN u = true → adj w u = adj y u)
    let inR : Fin 13 → Bool := fun w => inM w && !(hasM w)
    have hnoniso : ∀ w : Fin 13, inM w = true → hasM w = true →
        (∀ u, inN u = true → adj w u = adj x u) ∨ (∀ u, inN u = true → adj w u = adj y u) := by
      intro w hwM hhas
      have hpos : 0 < countFin 13 (fun z => inM z && adj w z) := of_decide_eq_true hhas
      obtain ⟨z, hz⟩ := exists_of_countFin_pos hpos
      have hzM : inM z = true := (Bool.and_eq_true _ _).mp hz |>.1
      have hwz : adj w z = true := (Bool.and_eq_true _ _).mp hz |>.2
      obtain ⟨hwz_part, _⟩ := hedge_part w z hwM hzM hwz
      have hsame_of_adj_y : ∀ t, inM t = true → adj t y = true → (∀ u, inN u = true → adj t u = adj x u) := by
        intro t htM hty u huN
        obtain ⟨hty_part, _⟩ := hedge_part t y htM hyM hty
        rw [hty_part u huN, hxy_part u huN]
      have hsame_of_adj_x : ∀ t, inM t = true → adj t x = true → (∀ u, inN u = true → adj t u = adj y u) := by
        intro t htM htx u huN
        obtain ⟨htx_part, _⟩ := hedge_part t x htM hxM htx
        rw [htx_part u huN, hxy_part u huN]; cases adj y u <;> rfl
      have hflip_z : (∀ u, inN u = true → adj z u = adj x u) → (∀ u, inN u = true → adj w u = adj y u) := by
        intro hzx u huN
        rw [hwz_part u huN, hzx u huN, hxy_part u huN]; cases adj y u <;> rfl
      have hflip_z2 : (∀ u, inN u = true → adj z u = adj y u) → (∀ u, inN u = true → adj w u = adj x u) := by
        intro hzy u huN
        rw [hwz_part u huN, hzy u huN, hxy_part u huN]
      by_cases hwx : w = x
      · left; subst hwx; intro u _; rfl
      · by_cases hwy : w = y
        · right; subst hwy; intro u _; rfl
        · by_cases hzx : z = x
          · right; subst hzx; exact hsame_of_adj_x w hwM hwz
          · by_cases hzy : z = y
            · left; subst hzy; exact hsame_of_adj_y w hwM hwz
            · rcases h2k2free w z x y hwx hwy hzx hzy hwz hxy with h | h | h | h
              · right; exact hsame_of_adj_x w hwM h
              · left; exact hsame_of_adj_y w hwM h
              · left; exact hflip_z2 (hsame_of_adj_x z hzM h)
              · right; exact hflip_z (hsame_of_adj_y z hzM h)
    obtain ⟨uA, huA⟩ := exists_of_countFin_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) ha_pos)
    have huA_N : inN uA = true := (Bool.and_eq_true _ _).mp huA |>.1
    have huA_x : adj x uA = true := (Bool.and_eq_true _ _).mp huA |>.2
    have huA_y : adj y uA = false := by
      have hp := hxy_part uA huA_N; rw [huA_x] at hp
      cases hyu : adj y uA <;> simp [hyu] at hp; rfl
    obtain ⟨uB, huB⟩ := exists_of_countFin_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) hb_pos)
    have huB_N : inN uB = true := (Bool.and_eq_true _ _).mp huB |>.1
    have huB_y : adj y uB = true := (Bool.and_eq_true _ _).mp huB |>.2
    have hXY_disj : ∀ w, inX w = true → inY w = false := by
      intro w hwX
      have hwx : ∀ u, inN u = true → adj w u = adj x u :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hwX).2
      cases hwY : inY w
      · rfl
      · exfalso
        have hwy : ∀ u, inN u = true → adj w u = adj y u :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp hwY).2
        have h1 := hwx uA huA_N
        have h2 := hwy uA huA_N
        rw [huA_x] at h1; rw [huA_y] at h2; rw [h1] at h2; cases h2
    have hYX_disj : ∀ w, inY w = true → inX w = false := by
      intro w hwY
      cases hwX : inX w
      · rfl
      · exfalso; rw [hXY_disj w hwX] at hwY; cases hwY
    have hXR_disj : ∀ w, inX w = true → inR w = false := by
      intro w hwX
      have hhas : hasM w = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwX).1).2
      simp [inR, hhas]
    have hYR_disj : ∀ w, inY w = true → inR w = false := by
      intro w hwY
      have hhas : hasM w = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwY).1).2
      simp [inR, hhas]
    have hXYR_union : ∀ w, ((inX w || inY w) || inR w) = inM w := by
      intro w
      cases hwM : inM w
      · simp [inX, inY, inR, hwM]
      · cases hhas : hasM w
        · simp [inX, inY, inR, hwM, hhas]
        · rcases hnoniso w hwM hhas with h1 | h2
          · have hxT : inX w = true := by simp [inX, hwM, hhas, decide_eq_true h1]
            simp [hxT]
          · have hyT : inY w = true := by simp [inY, hwM, hhas, decide_eq_true h2]
            simp [hyT]
    let xc : Nat := countFin 13 inX
    let yc : Nat := countFin 13 inY
    let rc : Nat := countFin 13 inR
    have hpart_XYR : xc + yc + rc = 12 - D := by
      have h1 := countFin_add_disjoint 13 inX inY hXY_disj
      have hdisj2 : ∀ w, (inX w || inY w) = true → inR w = false := by
        intro w hw
        rcases (Bool.or_eq_true _ _).mp hw with hx | hy
        · exact hXR_disj w hx
        · exact hYR_disj w hy
      have h2 := countFin_add_disjoint 13 (fun w => inX w || inY w) inR hdisj2
      rw [countFin_congr 13 _ inM hXYR_union, hM_card] at h2
      omega
    have hx_inX : inX x = true := by
      have hhas : hasM x = true := decide_eq_true (countFin_pos_of_exists y (by rw [hyM, hxy]; rfl))
      simp [inX, hxM, hhas]
    have hy_inY : inY y = true := by
      have hhas : hasM y = true := decide_eq_true (countFin_pos_of_exists x (by rw [hxM, hsymm y x, hxy]; rfl))
      simp [inY, hyM, hhas]
    have hxc_pos : 1 ≤ xc := countFin_pos_of_exists x hx_inX
    have hyc_pos : 1 ≤ yc := countFin_pos_of_exists y hy_inY
    have hX_indep : ∀ w1 w2, inX w1 = true → inX w2 = true → adj w1 w2 = false := by
      intro w1 w2 hw1 hw2
      have h1 : adj w1 uA = true := by
        rw [of_decide_eq_true ((Bool.and_eq_true _ _).mp hw1).2 uA huA_N, huA_x]
      have h2 : adj uA w2 = true := by
        rw [hsymm, of_decide_eq_true ((Bool.and_eq_true _ _).mp hw2).2 uA huA_N, huA_x]
      exact htrifree w1 uA w2 h1 h2
    have hY_indep : ∀ z1 z2, inY z1 = true → inY z2 = true → adj z1 z2 = false := by
      intro z1 z2 hz1 hz2
      have h1 : adj z1 uB = true := by
        rw [of_decide_eq_true ((Bool.and_eq_true _ _).mp hz1).2 uB huB_N, huB_y]
      have h2 : adj uB z2 = true := by
        rw [hsymm, of_decide_eq_true ((Bool.and_eq_true _ _).mp hz2).2 uB huB_N, huB_y]
      exact htrifree z1 uB z2 h1 h2
    have hY_has_X : ∀ z, inY z = true → ∃ w, inX w = true ∧ adj w z = true := by
      intro z hzY
      have hhas : hasM z = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hzY).1).2
      obtain ⟨w, hw⟩ := exists_of_countFin_pos (of_decide_eq_true hhas)
      have hwM : inM w = true := (Bool.and_eq_true _ _).mp hw |>.1
      have hzw : adj z w = true := (Bool.and_eq_true _ _).mp hw |>.2
      have hwz : adj w z = true := by rw [hsymm]; exact hzw
      have hzM : inM z = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hzY).1).1
      have hw_has : hasM w = true := decide_eq_true (countFin_pos_of_exists z (by rw [hzM, hwz]; rfl))
      rcases hnoniso w hwM hw_has with hwx | hwy
      · exact ⟨w, by simp [inX, hwM, hw_has, decide_eq_true hwx], hwz⟩
      · exfalso
        have hwY : inY w = true := by simp [inY, hwM, hw_has, decide_eq_true hwy]
        rw [hY_indep z w hzY hwY] at hzw; cases hzw
    have hX_has_Y : ∀ w, inX w = true → ∃ z, inY z = true ∧ adj z w = true := by
      intro w hwX
      have hhas : hasM w = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwX).1).2
      obtain ⟨z, hz⟩ := exists_of_countFin_pos (of_decide_eq_true hhas)
      have hzM : inM z = true := (Bool.and_eq_true _ _).mp hz |>.1
      have hwz : adj w z = true := (Bool.and_eq_true _ _).mp hz |>.2
      have hzw : adj z w = true := by rw [hsymm]; exact hwz
      have hwM : inM w = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwX).1).1
      have hz_has : hasM z = true := decide_eq_true (countFin_pos_of_exists w (by rw [hwM, hzw]; rfl))
      rcases hnoniso z hzM hz_has with hzx | hzy
      · exfalso
        have hzX : inX z = true := by simp [inX, hzM, hz_has, decide_eq_true hzx]
        rw [hX_indep w z hwX hzX] at hwz; cases hwz
      · exact ⟨z, by simp [inY, hzM, hz_has, decide_eq_true hzy], hzw⟩
    -- Apply `chain_graph_dominating` in both directions: `yc ≤ b` and `xc ≤ a`!
    have hyc_le_b : yc ≤ b := by
      obtain ⟨wm, hwmX, hwm_all_Y⟩ :=
        chain_graph_dominating adj hsymm h2k2free inX inY hXY_disj hX_indep hY_indep ⟨x, hx_inX⟩ hY_has_X
      have hwmM : inM wm = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwmX).1).1
      have hwmN : countFin 13 (fun u => inN u && adj wm u) = a := by
        have hwx := of_decide_eq_true ((Bool.and_eq_true _ _).mp hwmX).2
        exact countFin_congr 13 _ inA (fun u => by
          cases hu : inN u
          · simp [inA, hu]
          · simp [inA, hu, hwx u hu])
      have hwm_M_ge : yc ≤ countFin 13 (fun z => inM z && adj wm z) := by
        apply countFin_mono
        intro z hzY
        have hzM : inM z = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hzY).1).1
        simp [hzM, hwm_all_Y z hzY]
      have hsplit := hM_deg_split wm hwmM
      have hdwm := hdeg_le_D wm
      omega
    have hxc_le_a : xc ≤ a := by
      obtain ⟨zm, hzmY, hzm_all_X⟩ :=
        chain_graph_dominating adj hsymm h2k2free inY inX hYX_disj hY_indep hX_indep ⟨y, hy_inY⟩ hX_has_Y
      have hzmM : inM zm = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hzmY).1).1
      have hzmN : countFin 13 (fun u => inN u && adj zm u) = b := by
        have hzy := of_decide_eq_true ((Bool.and_eq_true _ _).mp hzmY).2
        exact countFin_congr 13 _ inB (fun u => by
          cases hu : inN u
          · simp [inB, hu]
          · simp [inB, hu, hzy u hu])
      have hzm_M_ge : xc ≤ countFin 13 (fun w => inM w && adj zm w) := by
        apply countFin_mono
        intro w hwX
        have hwM : inM w = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwX).1).1
        simp [hwM, hzm_all_X w hwX]
      have hsplit := hM_deg_split zm hzmM
      have hdzm := hdeg_le_D zm
      omega
    have heNM_lb : a * xc + b * yc + 4 * rc ≤ eNM_from_M := by
      have hpt : ∀ w,
          (if inX w then a else 0) + (if inY w then b else 0) + (if inR w then 4 else 0) ≤
          (if inM w then countFin 13 (fun u => inN u && adj w u) else 0) := by
        intro w
        cases hwM : inM w
        · simp [inX, inY, inR, hwM]
        · simp only [↓reduceIte]
          cases hwX : inX w
          · cases hwY : inY w
            · cases hwR : inR w
              · simp
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                have hnot : hasM w = false := by
                  have h1 := ((Bool.and_eq_true _ _).mp hwR).2
                  cases hh : hasM w <;> simp [hh] at h1; rfl
                have hzM : countFin 13 (fun z => inM z && adj w z) = 0 := by
                  by_cases hp : 0 < countFin 13 (fun z => inM z && adj w z)
                  · have : hasM w = true := decide_eq_true hp
                    rw [hnot] at this; cases this
                  · omega
                have hsp := hM_deg_split w hwM
                dsimp only [deg] at hsp
                have hlo := hdeg_lo w
                omega
            · have hR0 : inR w = false := hYR_disj w hwY
              simp only [Bool.false_eq_true, ↓reduceIte, hR0, Nat.zero_add, Nat.add_zero]
              have hwy := of_decide_eq_true ((Bool.and_eq_true _ _).mp hwY).2
              have heq : countFin 13 (fun u => inN u && adj w u) = b :=
                countFin_congr 13 _ inB (fun u => by cases hu : inN u <;> simp [inB, hu, hwy])
              omega
          · have hY0 : inY w = false := hXY_disj w hwX
            have hR0 : inR w = false := hXR_disj w hwX
            simp only [↓reduceIte, hY0, hR0, Bool.false_eq_true, Nat.add_zero]
            have hwx := of_decide_eq_true ((Bool.and_eq_true _ _).mp hwX).2
            have heq : countFin 13 (fun u => inN u && adj w u) = a :=
              countFin_congr 13 _ inA (fun u => by cases hu : inN u <;> simp [inA, hu, hwx])
            omega
      have hsum := sumFin_le_sumFin 13 _ _ hpt
      rw [sumFin_add, sumFin_add, sumFin_const_mul, sumFin_const_mul, sumFin_const_mul] at hsum
      exact hsum
    exact arith_contra_13_deg45 hD_lo hD_hi ha_pos hb_pos hab hxc_pos hyc_pos hxc_le_a hyc_le_b
      hpart_XYR (Nat.le_trans heNM_lb heNM_ub)
  · have hM_indep : ∀ w, inM w = true → countFin 13 (fun z => inM z && adj w z) = 0 := by
      intro w hwM
      rw [countFin_eq_zero_iff]
      intro z
      cases hzM : inM z
      · rfl
      · cases hwz : adj w z
        · rfl
        · exact absurd ⟨w, z, hwM, hzM, hwz⟩ hM_edge
    have hlb : 4 * countFin 13 inM ≤ eNM_from_M := by
      have hpt : ∀ w, (if inM w then 4 else 0) ≤
          (if inM w then countFin 13 (fun u => inN u && adj w u) else 0) := by
        intro w
        cases hwM : inM w
        · simp
        · simp only [↓reduceIte]
          have hsp := hM_deg_split w hwM
          dsimp only [deg] at hsp
          have h0 := hM_indep w hwM
          have hlo := hdeg_lo w
          omega
      have hsum := sumFin_le_sumFin 13 _ _ hpt
      rw [sumFin_const_mul] at hsum
      exact hsum
    have hDcases : D = 4 ∨ D = 5 := by omega
    rcases hDcases with hD | hD
    · rw [hD] at hM_card heNM_ub; omega
    · rw [hD] at hM_card heNM_ub; omega


end DegreeSensitivity.ForcedAntipodeGraph
