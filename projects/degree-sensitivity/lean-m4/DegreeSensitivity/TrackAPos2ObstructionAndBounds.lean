module

public import DegreeSensitivity.MultiPairCleanRigidity
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Pure-Combinatorial `R_{ij} = 2` No-`(+2)` Obstruction & Sharpened Track A Anomaly Bounds (Tier-11 `M4`)

Self-contained, exhaustion-free, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
zero topology/homology imports, standard axioms `[propext, Classical.choice, Quot.sound]` only) of:

1. **Spanning-Tree Euler Bound (`closed_simplicial_2manifold_euler_le_two`)**:
   For ANY finite connected closed simplicial 2-manifold `(V, E, F)` (every edge in 2 faces,
   connected 1-skeleton, dual-connected faces), `|V| - |E| + |F| ≤ 2`.
   Proved via an elementary bridge-parity argument on a spanning tree `T ⊆ E` (size `|V| - 1`):
   the mod-2 boundary of any dual component of `E \ T` lies in `T` and has all even degrees;
   if nonempty, any edge `e ∈ B ⊆ T` is a bridge of `T`, so the `T \ {e}`-component of one
   endpoint has an odd degree sum in `B`, contradiction!

2. **Exhaustion-Free `R_{ij} = 2` No-`(+2)` Obstruction (`isolated_r2_pair_no_deg5_pos2_anomaly_raw`)**:
   For any normalized, origin-sensitive, pointwise self-dual degree-`≤ 5` Boolean function
   `f : {0,1}^14 → {0,1}` and any isolated pair `i ≠ j` (`defectDeg f i = 0`, `defectDeg f j = 0`)
   with `pairSlack f i j = 2`, there does NOT exist a 5-subset `T^* ⊇ {i, j}` with `zCoeff f T^* = 2`.
   Deleting `t^* = T^* \ {i, j}` yields a closed simplicial 2-manifold `K_0` with `|V_0| ≤ 12`,
   `χ(K_0) = 3`, and exactly 3 degree-3 vertices (all others degree 4 or 5), forcing a `χ = 1`
   component of size 6 (all degree 5) and a `χ = 2` component of size `≤ 6` containing all 3
   degree-3 vertices, immediately refuted for `|C_2| ∈ {4, 5, 6}` without any graph enumeration.

3. **Sharpened Branch B (`S_2 = 90`) Bounds (`s2_eq_90_branchB_anomaly_count_bounds_raw`)**:
   - *Unconditional (`M4`)*: `5 * p + 7 * n_3 + 10 * n_1 ≤ 20`, and when `n_1 = 0 ∧ n_3 = 1`,
     exact double-coverage of `(+2)` blocks forces `p ≤ 1 ∧ 6 ≤ q`.
   - *Under explicit Full Anomaly Coverage hypothesis (`∀ v, ∃ T ∈ anom, v ∈ T`)*:
     exact double-coverage + 2-defect-vertex coverage eliminates `(n_3=0, p=3, q=5)` too,
     sharpening to **`p + n_3 ≤ 2 ∧ 6 ≤ q ∧ 114 ≤ |C_5^odd|`**.

4. **Unconditional `S_2 = 91` (`N_0 = 0`) Bound (`s2_eq_91_no_clean_pair_pos2_le_nine_raw`)**:
   If `S_2(f) = 91` and no pair is clean (`∀ i ≠ j, pairSlack f i j ≠ 0`), then unconditionally
   `p ≤ 9` (via `182 ≤ 280 - 10 * p`, independent of the `r_T` slack distribution).
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Elementary Finite-Graph Spanning-Tree & Bridge-Parity Machinery -/

section GraphEuler

variable {α : Type*} [DecidableEq α]

/-- Two vertices are adjacent in an edge set `A` of 2-element finsets. -/
def gAdj (A : Finset (Finset α)) (u v : α) : Prop :=
  u ≠ v ∧ ({u, v} : Finset α) ∈ A

/-- Reachability in `(V, A)` (vertices restricted to `V`). -/
def gReach (V : Finset α) (A : Finset (Finset α)) (u v : α) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ gAdj A x y) u v

private lemma gReach_symm {V : Finset α} {A : Finset (Finset α)} {u v : α}
    (h : gReach V A u v) : gReach V A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨hx, hy, hne, hmem⟩
    have hswap : ({c, b} : Finset α) ∈ A := by rwa [Finset.pair_comm] at hmem
    exact Relation.ReflTransGen.head ⟨hy, hx, hne.symm, hswap⟩ ih

private lemma gReach_trans {V : Finset α} {A : Finset (Finset α)} {u v w : α}
    (h1 : gReach V A u v) (h2 : gReach V A v w) : gReach V A u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma gReach_mono {V : Finset α} {A B : Finset (Finset α)} (hAB : A ⊆ B) {u v : α}
    (h : gReach V A u v) : gReach V B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1, hstep.2.1, hstep.2.2.1, hAB hstep.2.2.2⟩

/-- Connected component of `u ∈ V` in `(V, A)`. -/
private noncomputable def gComp (V : Finset α) (A : Finset (Finset α)) (u : α) : Finset α := by
  classical exact V.filter (fun v => gReach V A u v)

/-- Set of distinct connected components of `(V, A)`. -/
private noncomputable def gComps (V : Finset α) (A : Finset (Finset α)) : Finset (Finset α) :=
  V.image (gComp V A)

private lemma mem_gComp_self {V : Finset α} {A : Finset (Finset α)} {u : α} (hu : u ∈ V) :
    u ∈ gComp V A u := by
  classical exact Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩

private lemma gComp_eq_of_reach {V : Finset α} {A : Finset (Finset α)} {u v : α}
    (h : gReach V A u v) : gComp V A u = gComp V A v := by
  classical
  ext w; simp only [gComp, Finset.mem_filter]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, gReach_trans (gReach_symm h) huw⟩,
         fun ⟨hw, hvw⟩ => ⟨hw, gReach_trans h hvw⟩⟩

private lemma gComp_disjoint_of_not_reach {V : Finset α} {A : Finset (Finset α)} {u v : α}
    (h : ¬ gReach V A u v) : Disjoint (gComp V A u) (gComp V A v) := by
  classical
  rw [Finset.disjoint_left]; intro w hwu hwv
  exact h (gReach_trans (Finset.mem_filter.mp hwu).2 (gReach_symm (Finset.mem_filter.mp hwv).2))

private lemma gComps_empty (V : Finset α) : (gComps V ∅).card = V.card := by
  classical
  unfold gComps
  rw [Finset.card_image_of_injOn]
  intro u hu v hv hEq
  have hmem : v ∈ gComp V ∅ u := hEq ▸ mem_gComp_self hv
  have hreach : gReach V ∅ u v := (Finset.mem_filter.mp hmem).2
  cases hreach with
  | refl => rfl
  | tail _ hstep => exact absurd hstep.2.2.2 (Finset.notMem_empty _)

/-- Adding a single edge `{x, y}` reduces the number of connected components by at most `1`,
and by EXACTLY `1` if `x` and `y` were in distinct components. -/
private lemma gComps_insert_edge (V : Finset α) (A : Finset (Finset α)) {x y : α}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    (gReach V A x y → (gComps V (insert {x, y} A)).card = (gComps V A).card) ∧
    (¬ gReach V A x y → (gComps V (insert {x, y} A)).card + 1 = (gComps V A).card) := by
  classical
  let A' := insert ({x, y} : Finset α) A
  -- Characterize reachability in `A'` in terms of `A`:
  have hreach_char : ∀ u v : α, gReach V A' u v ↔
      gReach V A u v ∨ (gReach V A u x ∧ gReach V A y v) ∨ (gReach V A u y ∧ gReach V A x v) := by
    intro u v; constructor
    · intro h
      induction h with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        rcases hstep with ⟨hb, hc, hbc, hmem⟩
        have hor : ({b, c} : Finset α) = {x, y} ∨ ({b, c} : Finset α) ∈ A := Finset.mem_insert.mp hmem
        rcases hor with heq | hmA
        · -- `{b, c} = {x, y}`
          have hpair : (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
            have hb_mem : b ∈ ({x, y} : Finset α) := heq ▸ Finset.mem_insert_self b {c}
            have hc_mem : c ∈ ({x, y} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem hc_mem
            rcases hb_mem with rfl | rfl <;> rcases hc_mem with rfl | rfl
            · exact absurd rfl hbc
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hbc
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with hux | ⟨hux, _⟩ | ⟨huy, _⟩
            · exact Or.inr (Or.inl ⟨hux, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inl ⟨hux, Relation.ReflTransGen.refl⟩)
            · exact Or.inl huy
          · rcases ih with huy | ⟨hux, _⟩ | ⟨huy, _⟩
            · exact Or.inr (Or.inr ⟨huy, Relation.ReflTransGen.refl⟩)
            · exact Or.inl hux
            · exact Or.inr (Or.inr ⟨huy, Relation.ReflTransGen.refl⟩)
        · have hbcA : gReach V A b c := Relation.ReflTransGen.single ⟨hb, hc, hbc, hmA⟩
          rcases ih with hub | ⟨hux, hyb⟩ | ⟨huy, hxb⟩
          · exact Or.inl (gReach_trans hub hbcA)
          · exact Or.inr (Or.inl ⟨hux, gReach_trans hyb hbcA⟩)
          · exact Or.inr (Or.inr ⟨huy, gReach_trans hxb hbcA⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact gReach_mono (Finset.subset_insert _ _) h
      · exact gReach_trans (gReach_mono (Finset.subset_insert _ _) h1)
          (gReach_trans (Relation.ReflTransGen.single ⟨hx, hy, hxy, Finset.mem_insert_self _ _⟩)
            (gReach_mono (Finset.subset_insert _ _) h2))
      · exact gReach_trans (gReach_mono (Finset.subset_insert _ _) h1)
          (gReach_trans (Relation.ReflTransGen.single ⟨hy, hx, hxy.symm,
            by rw [Finset.pair_comm]; exact Finset.mem_insert_self _ _⟩)
            (gReach_mono (Finset.subset_insert _ _) h2))
  constructor
  · intro hxy_r
    have hsame : ∀ u : α, gComp V A' u = gComp V A u := by
      intro u; ext w; simp only [gComp, Finset.mem_filter, hreach_char]
      constructor
      · rintro ⟨hw, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨hw, h⟩
        · exact ⟨hw, gReach_trans h1 (gReach_trans hxy_r h2)⟩
        · exact ⟨hw, gReach_trans h1 (gReach_trans (gReach_symm hxy_r) h2)⟩
      · exact fun ⟨hw, h⟩ => ⟨hw, Or.inl h⟩
    have : gComps V A' = gComps V A := by
      unfold gComps; ext C; simp [hsame]
    rw [this]
  · intro hxy_nr
    -- `gComp V A' u = gComp V A u` for `u` outside `Cx ∪ Cy`, and `= Cx ∪ Cy` for `u ∈ Cx ∪ Cy`!
    let Cx := gComp V A x
    let Cy := gComp V A y
    have hCx_ne_Cy : Cx ≠ Cy := by
      intro hEq; have hyx : y ∈ Cx := hEq ▸ mem_gComp_self hy
      exact hxy_nr (Finset.mem_filter.mp hyx).2
    have hCx_mem : Cx ∈ gComps V A := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hCy_mem : Cy ∈ gComps V A := Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hrest : ∀ u ∈ V, ¬ gReach V A u x → ¬ gReach V A u y → gComp V A' u = gComp V A u := by
      intro u _ hux huy; ext w; simp only [gComp, Finset.mem_filter, hreach_char]
      tauto
    have hmerged : ∀ u ∈ V, (gReach V A u x ∨ gReach V A u y) → gComp V A' u = Cx ∪ Cy := by
      intro u _ hor; ext w; simp only [gComp, Cx, Cy, Finset.mem_union, Finset.mem_filter, hreach_char]
      rcases hor with hux | huy
      · constructor
        · rintro ⟨hw, h | ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · exact Or.inl ⟨hw, gReach_trans (gReach_symm hux) h⟩
          · exact Or.inr ⟨hw, h2⟩
          · exact absurd (gReach_trans (gReach_symm hux) h1) hxy_nr
        · rintro (⟨hw, hxw⟩ | ⟨hw, hyw⟩)
          · exact ⟨hw, Or.inl (gReach_trans hux hxw)⟩
          · exact ⟨hw, Or.inr (Or.inl ⟨hux, hyw⟩)⟩
      · constructor
        · rintro ⟨hw, h | ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact Or.inr ⟨hw, gReach_trans (gReach_symm huy) h⟩
          · exact absurd (gReach_trans (gReach_symm h1) huy) hxy_nr
          · exact Or.inl ⟨hw, h2⟩
        · rintro (⟨hw, hxw⟩ | ⟨hw, hyw⟩)
          · exact ⟨hw, Or.inr (Or.inr ⟨huy, hxw⟩)⟩
          · exact ⟨hw, Or.inl (gReach_trans huy hyw)⟩
    have hU_not_mem : Cx ∪ Cy ∉ (gComps V A).erase Cx := by
      intro hm
      have hm' := Finset.mem_of_mem_erase hm
      rcases Finset.mem_image.mp hm' with ⟨u, hu, huEq⟩
      have hx_in : x ∈ gComp V A u := huEq ▸ Finset.mem_union_left Cy (mem_gComp_self hx)
      have hy_in : y ∈ gComp V A u := huEq ▸ Finset.mem_union_right Cx (mem_gComp_self hy)
      exact hxy_nr (gReach_trans (gReach_symm (Finset.mem_filter.mp hx_in).2) (Finset.mem_filter.mp hy_in).2)
    have hset : gComps V A' = insert (Cx ∪ Cy) (((gComps V A).erase Cx).erase Cy) := by
      ext C; simp only [Finset.mem_insert, Finset.mem_erase, gComps, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hor : gReach V A u x ∨ gReach V A u y
        · exact Or.inl (hmerged u hu hor)
        · push Not at hor
          right; rw [hrest u hu hor.1 hor.2]
          refine ⟨?_, ?_, u, hu, rfl⟩
          · intro hEq
            have hmy : y ∈ Cy := mem_gComp_self hy
            rw [← hEq] at hmy
            exact hor.2 (Finset.mem_filter.mp hmy).2
          · intro hEq
            have hmx : x ∈ Cx := mem_gComp_self hx
            rw [← hEq] at hmx
            exact hor.1 (Finset.mem_filter.mp hmx).2
      · rintro (rfl | ⟨hCneY, hCneX, u, hu, rfl⟩)
        · exact ⟨x, hx, hmerged x hx (Or.inl Relation.ReflTransGen.refl)⟩
        · have hux : ¬ gReach V A u x := fun h => hCneX (gComp_eq_of_reach h)
          have huy : ¬ gReach V A u y := fun h => hCneY (gComp_eq_of_reach h)
          exact ⟨u, hu, hrest u hu hux huy⟩
    rw [hset, Finset.card_insert_of_notMem (fun h => hU_not_mem (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hCx_ne_Cy.symm, hCy_mem⟩),
      Finset.card_erase_of_mem hCx_mem]
    have hge2 : 2 ≤ (gComps V A).card := by
      have hsub : ({Cx, Cy} : Finset (Finset α)) ⊆ gComps V A := by
        intro Z hZ; simp at hZ; rcases hZ with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hCx_ne_Cy] at this
    omega

/-- In any finite graph `(V, A)` (edges of cardinality 2 inside `V`),
`(gComps V A).card + A.card ≥ V.card`. -/
private lemma card_gComps_add_edges_ge (V : Finset α) :
    ∀ A : Finset (Finset α), (∀ e ∈ A, e.card = 2 ∧ e ⊆ V) →
      V.card ≤ (gComps V A).card + A.card := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty => intro _; rw [gComps_empty, Finset.card_empty, add_zero]
  | @insert e A he ih =>
    intro hvalid
    have hev := hvalid e (Finset.mem_insert_self e A)
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hev.1
    have hx : x ∈ V := hev.2 (Finset.mem_insert_self x {y})
    have hy : y ∈ V := hev.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have ihA := ih (fun e' he' => hvalid e' (Finset.mem_insert_of_mem he'))
    have hstep := gComps_insert_edge V A hx hy hxy
    rw [Finset.card_insert_of_notMem he]
    by_cases hr : gReach V A x y
    · rw [hstep.1 hr]; omega
    · have := hstep.2 hr; omega

/-- Every nonempty connected graph `(V, E)` admits a spanning tree `T ⊆ E` of cardinality
`|V| - 1` such that every edge `e = {x, y} ∈ T` is a bridge (`¬ gReach V (T.erase e) x y`). -/
private lemma exists_spanning_tree_with_bridges (V : Finset α) (E : Finset (Finset α))
    (hVne : V.Nonempty)
    (hEvalid : ∀ e ∈ E, e.card = 2 ∧ e ⊆ V)
    (hconn : ∀ u ∈ V, ∀ v ∈ V, gReach V E u v) :
    ∃ T : Finset (Finset α), T ⊆ E ∧ T.card + 1 = V.card ∧
      (∀ u ∈ V, ∀ v ∈ V, gReach V T u v) ∧
      (∀ e ∈ T, ∀ x y : α, e = {x, y} → ¬ gReach V (T.erase e) x y) := by
  classical
  -- Build `T` inductively from `∅` adding bridge edges until `(gComps V T).card = 1`!
  have hbuild : ∀ k : ℕ, ∀ A : Finset (Finset α),
      A ⊆ E → (gComps V A).card + A.card = V.card → (gComps V A).card = k + 1 →
      ∃ T : Finset (Finset α), T ⊆ E ∧ (gComps V T).card = 1 ∧ T.card + 1 = V.card := by
    intro k
    induction k with
    | zero =>
      intro A hAE hsum hcard1
      exact ⟨A, hAE, hcard1, by omega⟩
    | succ k ih =>
      intro A hAE hsum hcard
      -- Since `(gComps V A).card ≥ 2`, pick `u, v ∈ V` not `A`-reachable; walk along `E` to find a crossing edge!
      have hne_pair : ∃ u ∈ V, ∃ v ∈ V, ¬ gReach V A u v := by
        obtain ⟨u, hu⟩ := hVne
        by_contra hall
        push Not at hall
        have hsub : gComps V A ⊆ {gComp V A u} := by
          intro C hC; rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
          rw [Finset.mem_singleton]; exact (gComp_eq_of_reach (hall u hu v hv)).symm
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
      obtain ⟨u, hu, v, hv, huv_nr⟩ := hne_pair
      have hcross : ∃ x ∈ V, ∃ y ∈ V, gAdj E x y ∧ ¬ gReach V A x y := by
        have hpath := hconn u hu v hv
        clear hv
        induction hpath with
        | refl => exact absurd Relation.ReflTransGen.refl huv_nr
        | @tail b c hub hbc ihp =>
          by_cases hreach_b : gReach V A u b
          · rcases hbc with ⟨hb, hc, hne, hmem⟩
            refine ⟨b, hb, c, hc, ⟨hne, hmem⟩, fun hbc_r => huv_nr (gReach_trans hreach_b hbc_r)⟩
          · exact ihp hreach_b
      obtain ⟨x, hx, y, hy, ⟨hxy, heE⟩, hxy_nr⟩ := hcross
      have he_notA : ({x, y} : Finset α) ∉ A := fun hm =>
        hxy_nr (Relation.ReflTransGen.single ⟨hx, hy, hxy, hm⟩)
      have hstep := (gComps_insert_edge V A hx hy hxy).2 hxy_nr
      refine ih (insert {x, y} A) (Finset.insert_subset heE hAE) ?_ ?_
      · rw [Finset.card_insert_of_notMem he_notA]; omega
      · omega
  have h1_le : 1 ≤ (gComps V ∅).card := by
    rw [gComps_empty]; exact Finset.card_pos.mpr hVne
  obtain ⟨T, hTE, hcomp1, hTcard⟩ :=
    hbuild ((gComps V ∅).card - 1) ∅ (Finset.empty_subset E)
      (by rw [gComps_empty, Finset.card_empty, add_zero]) (by omega)
  refine ⟨T, hTE, hTcard, ?_, ?_⟩
  · intro u hu v hv
    have hCu : gComp V T u ∈ gComps V T := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hCv : gComp V T v ∈ gComps V T := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hcomp1
    rw [hC, Finset.mem_singleton] at hCu hCv
    have hEq : gComp V T u = gComp V T v := hCu.trans hCv.symm
    have hvm : v ∈ gComp V T u := hEq ▸ mem_gComp_self hv
    exact (Finset.mem_filter.mp hvm).2
  · intro e heT x y heEq hreach_er
    have hev := hEvalid e (hTE heT)
    have hxy : x ≠ y := by
      intro h; subst h; rw [heEq] at hev; simp at hev
    have hx : x ∈ V := hev.2 (heEq ▸ Finset.mem_insert_self x {y})
    have hy : y ∈ V := hev.2 (heEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hins : insert ({x, y} : Finset α) (T.erase e) = T := by
      rw [← heEq]; exact Finset.insert_erase heT
    have hsame := (gComps_insert_edge V (T.erase e) hx hy hxy).1 hreach_er
    rw [hins, hcomp1] at hsame
    have hge := card_gComps_add_edges_ge V (T.erase e)
      (fun e' he' => hEvalid e' (hTE (Finset.mem_of_mem_erase he')))
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨e, heT⟩
    rw [Finset.card_erase_of_mem heT] at hge
    omega

/-- **Bridge-Parity Lemma**: A subgraph `B` of a spanning tree `T` in which every vertex has
EVEN degree MUST be empty (`B = ∅`)! -/
private lemma bridge_forest_even_degree_empty (V : Finset α) (T B : Finset (Finset α))
    (hBT : B ⊆ T)
    (hTvalid : ∀ e ∈ T, e.card = 2 ∧ e ⊆ V)
    (hbridge : ∀ e ∈ T, ∀ x y : α, e = {x, y} → ¬ gReach V (T.erase e) x y)
    (heven : ∀ v ∈ V, Even (B.filter (fun e => v ∈ e)).card) :
    B = ∅ := by
  classical
  by_contra hne
  obtain ⟨e₀, he₀B⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have he₀T : e₀ ∈ T := hBT he₀B
  have he₀v := hTvalid e₀ he₀T
  obtain ⟨x, y, hxy, he₀Eq⟩ := Finset.card_eq_two.mp he₀v.1
  have hxV : x ∈ V := he₀v.2 (he₀Eq ▸ Finset.mem_insert_self x {y})
  have hyV : y ∈ V := he₀v.2 (he₀Eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  -- Component `U` of `x` in `T.erase e₀` contains `x` but NOT `y`!
  let U : Finset α := gComp V (T.erase e₀) x
  have hxU : x ∈ U := mem_gComp_self hxV
  have hy_notU : y ∉ U := fun hm => hbridge e₀ he₀T x y he₀Eq (Finset.mem_filter.mp hm).2
  -- Sum of `deg_B(v)` over `v ∈ U` is EVEN (each term is even)!
  have hsum_even : Even (∑ v ∈ U, (B.filter (fun e => v ∈ e)).card) := by
    apply Finset.even_sum; intro v hv
    exact heven v (Finset.mem_filter.mp hv).1
  -- Swap sum: `∑_{v ∈ U} deg_B(v) = ∑_{e ∈ B} (e ∩ U).card`!
  have hswap : ∑ v ∈ U, (B.filter (fun e => v ∈ e)).card = ∑ e ∈ B, (e ∩ U).card := by
    have h1 : ∀ v ∈ U, (B.filter (fun e => v ∈ e)).card = ∑ e ∈ B, if v ∈ e then 1 else 0 := by
      intro v _; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
  -- Every `e ∈ B \ {e₀}` is in `T.erase e₀`, so its two endpoints are EITHER both in `U` or both outside `U`!
  have he_other_even : ∀ e ∈ B, e ≠ e₀ → Even (e ∩ U).card := by
    intro e heB hne0
    have heT' : e ∈ T.erase e₀ := Finset.mem_erase.mpr ⟨hne0, hBT heB⟩
    have hev := hTvalid e (hBT heB)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hev.1
    have haV : a ∈ V := hev.2 (Finset.mem_insert_self a {b})
    have hbV : b ∈ V := hev.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hab_r : gReach V (T.erase e₀) a b := Relation.ReflTransGen.single ⟨haV, hbV, hab, heT'⟩
    have hiff : a ∈ U ↔ b ∈ U := by
      simp only [U, gComp, Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => ⟨hbV, gReach_trans h hab_r⟩,
             fun ⟨_, h⟩ => ⟨haV, gReach_trans h (gReach_symm hab_r)⟩⟩
    by_cases haU : a ∈ U
    · have hbU : b ∈ U := hiff.mp haU
      have hinter : ({a, b} : Finset α) ∩ U = {a, b} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      rw [hinter, Finset.card_pair hab]; exact ⟨1, rfl⟩
    · have hbU : b ∉ U := fun h => haU (hiff.mpr h)
      have hinter : ({a, b} : Finset α) ∩ U = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hzU⟩ <;> [exact haU hzU; exact hbU hzU]
      rw [hinter, Finset.card_empty]; exact ⟨0, rfl⟩
  -- For `e₀ = {x, y}`: `e₀ ∩ U = {x}` has cardinality `1`!
  have he0_one : (e₀ ∩ U).card = 1 := by
    have hinter : e₀ ∩ U = {x} := by
      rw [he₀Eq]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzU⟩
        · rfl
        · exact absurd hzU hy_notU
      · rintro rfl; exact ⟨Or.inl rfl, hxU⟩
    rw [hinter, Finset.card_singleton]
  -- Thus `∑_{e ∈ B} (e ∩ U).card` is `1 + even = ODD`, contradicting `hsum_even`!
  rw [hswap, ← Finset.add_sum_erase _ _ he₀B, he0_one] at hsum_even
  have hrest_even : Even (∑ e ∈ B.erase e₀, (e ∩ U).card) := by
    apply Finset.even_sum; intro e he
    exact he_other_even e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)
  rcases hsum_even with ⟨a, ha⟩; rcases hrest_even with ⟨b, hb⟩; omega

/-- **Pure-Combinatorial Closed Simplicial 2-Manifold Euler Bound (`|V| - |E| + |F| ≤ 2`)**:
For any finite nonempty connected simplicial 2-manifold `(V, E, F)` where:
- every edge `e ∈ E` has size 2, lies in `V`, and is contained in EXACTLY 2 triangles of `F`,
- every triangle `t ∈ F` has size 3, lies in `V`, and all three of its 2-element subsets lie in `E`,
- `(V, E)` is vertex-connected and `(F, E)` is face-edge dual-connected,
we have `|V| + |F| ≤ |E| + 2` (equivalently `(V.card : ℤ) - E.card + F.card ≤ 2`). -/
theorem closed_simplicial_2manifold_euler_le_two
    (V : Finset α) (E F : Finset (Finset α))
    (hVne : V.Nonempty) (hFne : F.Nonempty)
    (hEvalid : ∀ e ∈ E, e.card = 2 ∧ e ⊆ V)
    (hFvalid : ∀ t ∈ F, t.card = 3 ∧ t ⊆ V ∧ ∀ e : Finset α, e.card = 2 → e ⊆ t → e ∈ E)
    (hEdeg2 : ∀ e ∈ E, (F.filter (fun t => e ⊆ t)).card = 2)
    (hVconn : ∀ u ∈ V, ∀ v ∈ V, gReach V E u v)
    (hFconn : ∀ t₁ ∈ F, ∀ t₂ ∈ F,
      gReach F (E.image (fun e => F.filter (fun t => e ⊆ t))) t₁ t₂) :
    (V.card : ℤ) - (E.card : ℤ) + (F.card : ℤ) ≤ 2 := by
  classical
  obtain ⟨T, hTE, hTcard, _, hbridge⟩ := exists_spanning_tree_with_bridges V E hVne hEvalid hVconn
  -- Dual edge map `dualEdge e := F.filter (fun t => e ⊆ t)` has cardinality 2 for every `e ∈ E`!
  let dualEdge : Finset α → Finset (Finset α) := fun e => F.filter (fun t => e ⊆ t)
  let D_rem : Finset (Finset (Finset α)) := (E \ T).image dualEdge
  have hDvalid : ∀ de ∈ D_rem, de.card = 2 ∧ de ⊆ F := by
    intro de hde; rcases Finset.mem_image.mp hde with ⟨e, he, rfl⟩
    exact ⟨hEdeg2 e (Finset.mem_sdiff.mp he).1, Finset.filter_subset _ _⟩
  -- Prove `(F, D_rem)` is connected: take any component `S = gComp F D_rem t₀`, show `S = F`!
  obtain ⟨t₀, ht₀F⟩ := hFne
  let S : Finset (Finset α) := gComp F D_rem t₀
  have hSF : S ⊆ F := Finset.filter_subset _ _
  -- Define mod-2 boundary `B := {e ∈ E | (S.filter (e ⊆ ·)).card = 1}`
  let B : Finset (Finset α) := E.filter (fun e => (S.filter (fun t => e ⊆ t)).card = 1)
  -- Step 1: `B ⊆ T` (no edge of `E \ T` can cross between `S` and `F \ S`!)
  have hBT : B ⊆ T := by
    intro e heB
    rcases Finset.mem_filter.mp heB with ⟨heE, hS1⟩
    by_contra he_notT
    have he_sdiff : e ∈ E \ T := Finset.mem_sdiff.mpr ⟨heE, he_notT⟩
    have hde_mem : dualEdge e ∈ D_rem := Finset.mem_image.mpr ⟨e, he_sdiff, rfl⟩
    obtain ⟨t₁, t₂, ht12, hdeEq⟩ := Finset.card_eq_two.mp (hEdeg2 e heE)
    have ht1F : t₁ ∈ F := (Finset.mem_filter.mp (hdeEq ▸ Finset.mem_insert_self t₁ {t₂})).1
    have ht2F : t₂ ∈ F := (Finset.mem_filter.mp (hdeEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂))).1
    have ht12_r : gReach F D_rem t₁ t₂ := Relation.ReflTransGen.single ⟨ht1F, ht2F, ht12, hdeEq ▸ hde_mem⟩
    have hiff : t₁ ∈ S ↔ t₂ ∈ S := by
      simp only [S, gComp, Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => ⟨ht2F, gReach_trans h ht12_r⟩,
             fun ⟨_, h⟩ => ⟨ht1F, gReach_trans h (gReach_symm ht12_r)⟩⟩
    have hSflt : S.filter (fun t => e ⊆ t) = (dualEdge e).filter (fun t => t ∈ S) := by
      ext t; simp only [dualEdge, Finset.mem_filter]
      exact ⟨fun ⟨htS, het⟩ => ⟨⟨hSF htS, het⟩, htS⟩, fun ⟨⟨_, het⟩, htS⟩ => ⟨htS, het⟩⟩
    rw [hSflt] at hS1; dsimp only [dualEdge] at hS1; rw [hdeEq] at hS1
    by_cases h1 : t₁ ∈ S
    · have h2 : t₂ ∈ S := hiff.mp h1
      have : ({t₁, t₂} : Finset (Finset α)).filter (fun t => t ∈ S) = {t₁, t₂} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      rw [this, Finset.card_pair ht12] at hS1; omega
    · have h2 : t₂ ∉ S := fun h => h1 (hiff.mpr h)
      have : ({t₁, t₂} : Finset (Finset α)).filter (fun t => t ∈ S) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, htS⟩ <;> [exact h1 htS; exact h2 htS]
      rw [this, Finset.card_empty] at hS1; omega
  -- Step 2: Every vertex `v ∈ V` has EVEN degree in `B`!
  have hBeven : ∀ v ∈ V, Even (B.filter (fun e => v ∈ e)).card := by
    intro v _
    have htri_2 : ∀ t ∈ S, (E.filter (fun e => v ∈ e ∧ e ⊆ t)).card = if v ∈ t then 2 else 0 := by
      intro t htS
      have ht := hFvalid t (hSF htS)
      by_cases hvt : v ∈ t
      · rw [if_pos hvt]
        have hbij : (t.erase v).card = (E.filter (fun e => v ∈ e ∧ e ⊆ t)).card := by
          refine Finset.card_bij (fun w _ => ({v, w} : Finset α)) ?_ ?_ ?_
          · intro w hw
            have hne : w ≠ v := Finset.ne_of_mem_erase hw
            have hwt : w ∈ t := Finset.mem_of_mem_erase hw
            have hsub : ({v, w} : Finset α) ⊆ t := by
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
            exact Finset.mem_filter.mpr
              ⟨ht.2.2 {v, w} (Finset.card_pair hne.symm) hsub, Finset.mem_insert_self v {w}, hsub⟩
          · intro w₁ hw₁ w₂ hw₂ hEq
            have hne1 : w₁ ≠ v := Finset.ne_of_mem_erase hw₁
            have hm : w₁ ∈ ({v, w₂} : Finset α) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.resolve_left hne1
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heE, hve, het⟩
            have he2 : e.card = 2 := (hEvalid e heE).1
            have her1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, he2]
            obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp her1
            have hw_er : w ∈ e.erase v := hwEq ▸ Finset.mem_singleton_self w
            have hwe : w ∈ e := Finset.mem_of_mem_erase hw_er
            have hwne : w ≠ v := Finset.ne_of_mem_erase hw_er
            refine ⟨w, Finset.mem_erase.mpr ⟨hwne, het hwe⟩, ?_⟩
            rw [← Finset.insert_erase hve, hwEq]
        rw [← hbij, Finset.card_erase_of_mem hvt, ht.1]
      · rw [if_neg hvt]
        have hemp : E.filter (fun e => v ∈ e ∧ e ⊆ t) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro e _ ⟨hve, het⟩; exact hvt (het hve)
        rw [hemp, Finset.card_empty]
    have hsum_even : Even (∑ t ∈ S, (E.filter (fun e => v ∈ e ∧ e ⊆ t)).card) := by
      apply Finset.even_sum; intro t htS; rw [htri_2 t htS]; split_ifs
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    have hswap :
        ∑ t ∈ S, (E.filter (fun e => v ∈ e ∧ e ⊆ t)).card =
        ∑ e ∈ E.filter (fun e => v ∈ e), (S.filter (fun t => e ⊆ t)).card := by
      have h1 : ∀ t ∈ S, (E.filter (fun e => v ∈ e ∧ e ⊆ t)).card =
          ∑ e ∈ E.filter (fun e => v ∈ e), if e ⊆ t then 1 else 0 := by
        intro t _
        rw [← Finset.card_filter, Finset.filter_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
    rw [hswap] at hsum_even
    -- Every `e ∈ E` has `(S.filter (e ⊆ ·)).card ∈ {0, 1, 2}` (`= 1` iff `e ∈ B`)!
    have hmod2 : ∀ e ∈ E.filter (fun e => v ∈ e),
        (S.filter (fun t => e ⊆ t)).card =
          (if e ∈ B then 1 else 0) + 2 * (if (S.filter (fun t => e ⊆ t)).card = 2 then 1 else 0) := by
      intro e he
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      have hle2 : (S.filter (fun t => e ⊆ t)).card ≤ 2 := by
        calc (S.filter (fun t => e ⊆ t)).card
            ≤ (F.filter (fun t => e ⊆ t)).card := Finset.card_le_card (Finset.filter_subset_filter _ hSF)
          _ = 2 := hEdeg2 e heE
      have hmemB : e ∈ B ↔ (S.filter (fun t => e ⊆ t)).card = 1 := by
        simp [B, heE]
      by_cases h1 : (S.filter (fun t => e ⊆ t)).card = 1
      · rw [if_pos (hmemB.mpr h1), if_neg (by omega), h1]
      · rw [if_neg (fun hm => h1 (hmemB.mp hm))]
        by_cases h2 : (S.filter (fun t => e ⊆ t)).card = 2
        · rw [if_pos h2, h2]
        · rw [if_neg h2]; omega
    rw [Finset.sum_congr rfl hmod2, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_even
    have hBcard : (∑ e ∈ E.filter (fun e => v ∈ e), if e ∈ B then 1 else 0) = (B.filter (fun e => v ∈ e)).card := by
      rw [← Finset.card_filter]; congr 1; ext e
      simp only [Finset.mem_filter, B]
      exact ⟨fun ⟨⟨heE, hve⟩, _, h1⟩ => ⟨⟨heE, h1⟩, hve⟩, fun ⟨⟨heE, h1⟩, hve⟩ => ⟨⟨heE, hve⟩, heE, h1⟩⟩
    rw [hBcard] at hsum_even
    rcases hsum_even with ⟨m, hm⟩
    refine ⟨m - ∑ e ∈ E.filter (fun e => v ∈ e), if (S.filter (fun t => e ⊆ t)).card = 2 then 1 else 0, ?_⟩
    omega
  -- Step 3: By Bridge-Parity Lemma, `B = ∅`!
  have hBempty : B = ∅ :=
    bridge_forest_even_degree_empty V T B hBT (fun e he => hEvalid e (hTE he)) hbridge hBeven
  -- Step 4: Since `B = ∅`, NO edge of `E` crosses between `S` and `F \ S`; dual-connectivity forces `S = F`!
  have hSeqF : S = F := by
    apply Finset.Subset.antisymm hSF
    intro t htF
    have hpath := hFconn t₀ ht₀F t htF
    induction hpath with
    | refl => exact mem_gComp_self ht₀F
    | @tail t₁ t₂ _ hstep ih =>
      rcases hstep with ⟨ht1F, ht2F, hne12, hde_mem⟩
      rcases Finset.mem_image.mp hde_mem with ⟨e, heE, hdeEq⟩
      -- If `t₁ ∈ S` and `t₂ ∉ S`, then `(S.filter (e ⊆ ·)).card = 1`, so `e ∈ B = ∅`, contradiction!
      by_contra ht2_notS
      have hSflt : S.filter (fun t' => e ⊆ t') = {t₁} := by
        ext t'; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ht'S, het'⟩
          have ht'de : t' ∈ ({t₁, t₂} : Finset (Finset α)) := by
            rw [← hdeEq]; exact Finset.mem_filter.mpr ⟨hSF ht'S, het'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht'de
          exact ht'de.resolve_right (fun h => ht2_notS (h ▸ ht'S))
        · intro hEq
          rw [hEq]
          have ht1de : t₁ ∈ F.filter (fun t' => e ⊆ t') := by
            rw [hdeEq]; exact Finset.mem_insert_self t₁ {t₂}
          exact ⟨ih ht1F, (Finset.mem_filter.mp ht1de).2⟩
      have heB : e ∈ B := Finset.mem_filter.mpr ⟨heE, by rw [hSflt, Finset.card_singleton]⟩
      rw [hBempty] at heB; exact Finset.notMem_empty e heB
  -- Step 5: `(gComps F D_rem).card = 1`, hence `|F| ≤ 1 + |D_rem| ≤ 1 + |E \ T|`!
  have hDcomp1 : (gComps F D_rem).card = 1 := by
    have hEq : gComps F D_rem = {F} := by
      ext C; simp only [gComps, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨t, htF, rfl⟩
        have htr : gReach F D_rem t₀ t := (Finset.mem_filter.mp (hSeqF.symm ▸ htF)).2
        rw [← gComp_eq_of_reach htr]; exact hSeqF
      · rintro rfl; exact ⟨t₀, ht₀F, hSeqF⟩
    rw [hEq, Finset.card_singleton]
  have hFge := card_gComps_add_edges_ge F D_rem hDvalid
  rw [hDcomp1] at hFge
  have hDle : D_rem.card ≤ (E \ T).card := Finset.card_image_le
  have hEsdiff : (E \ T).card + T.card = E.card := Finset.card_sdiff_add_card_eq_card hTE
  omega

end GraphEuler

/-! ### Part 2: Simple Even-Degree Link Graphs (`|L| ≤ 5`) & Exhaustion-Free `R_{ij}=2` No-`(+2)` Theorem -/

section LinkAndPos2

/-- Elementary structural lemma for any finite simple graph `L` (2-element finsets of `Fin 14`)
in which every vertex has EVEN degree:
1. `L.card ≠ 1` and `L.card ≠ 2`.
2. If `3 ≤ L.card ∧ L.card ≤ 5`, then every active vertex has degree `= 2`, the active vertex
   set has cardinality `= L.card`, `L` is connected on its active vertices, and if `L.card = 3`
   then EVERY pair of distinct active vertices belongs to `L` (`K_3`). -/
private lemma even_simple_graph_le5 (L : Finset (Finset (Fin 14)))
    (hL2 : ∀ e ∈ L, e.card = 2)
    (heven : ∀ v : Fin 14, Even (L.filter (fun e => v ∈ e)).card) :
    L.card ≠ 1 ∧ L.card ≠ 2 ∧
    (3 ≤ L.card → L.card ≤ 5 →
      let W := Finset.univ.filter (fun v : Fin 14 => 0 < (L.filter (fun e => v ∈ e)).card)
      (∀ v ∈ W, (L.filter (fun e => v ∈ e)).card = 2) ∧
      W.card = L.card ∧
      (∀ u ∈ W, ∀ v ∈ W, gReach W L u v) ∧
      (L.card = 3 → ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ({u, v} : Finset (Fin 14)) ∈ L)) := by
  classical
  let deg : Fin 14 → ℕ := fun v => (L.filter (fun e => v ∈ e)).card
  let W : Finset (Fin 14) := Finset.univ.filter (fun v : Fin 14 => 0 < deg v)
  have hLsubW : ∀ e ∈ L, e ⊆ W := by
    intro e he v hve
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hve⟩⟩⟩
  have hdeg_ge2 : ∀ v ∈ W, 2 ≤ deg v := by
    intro v hv
    have hpos : 0 < deg v := (Finset.mem_filter.mp hv).2
    rcases heven v with ⟨m, hm⟩
    change deg v = m + m at hm; omega
  have hdeg_ltW : ∀ v ∈ W, deg v + 1 ≤ W.card := by
    intro v hv
    have hbij : deg v ≤ (W.erase v).card := by
      have hsub : (L.filter (fun e => v ∈ e)).image (fun e => (e.erase v)) ⊆
          (W.erase v).image (fun w => ({w} : Finset (Fin 14))) := by
        intro S hS; rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heL, hve⟩
        have her1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hL2 e heL]
        obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp her1
        have hw_er : w ∈ e.erase v := hwEq ▸ Finset.mem_singleton_self w
        exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase hw_er, hLsubW e heL (Finset.mem_of_mem_erase hw_er)⟩, hwEq.symm⟩
      have hinj : Set.InjOn (fun e : Finset (Fin 14) => e.erase v) (L.filter (fun e => v ∈ e)) := by
        intro e₁ he₁ e₂ he₂ hEq
        dsimp only at hEq
        rw [← Finset.insert_erase (Finset.mem_filter.mp he₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp he₂).2, hEq]
      calc deg v = ((L.filter (fun e => v ∈ e)).image (fun e => e.erase v)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((W.erase v).image (fun w => ({w} : Finset (Fin 14)))).card := Finset.card_le_card hsub
        _ ≤ (W.erase v).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem hv] at hbij
    have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hhand : ∑ v ∈ W, deg v = 2 * L.card := by
    have h1 : ∑ v ∈ W, deg v = ∑ e ∈ L, (e ∩ W).card := by
      have hrw : ∀ v ∈ W, deg v = ∑ e ∈ L, if v ∈ e then 1 else 0 := fun v _ => by
        dsimp only [deg]; rw [Finset.card_filter]
      rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    rw [h1]
    have h2 : ∀ e ∈ L, (e ∩ W).card = 2 := by
      intro e he; rw [Finset.inter_eq_left.mpr (hLsubW e he), hL2 e he]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; ring
  have hWleL : W.card ≤ L.card := by
    have hge : 2 * W.card ≤ ∑ v ∈ W, deg v := by
      calc 2 * W.card = ∑ _v ∈ W, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ v ∈ W, deg v := Finset.sum_le_sum hdeg_ge2
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hLne
    obtain ⟨u, _, _, rfl⟩ := Finset.card_eq_two.mp (hL2 e he)
    have huW : u ∈ W := hLsubW {u, _} he (Finset.mem_insert_self _ _)
    have := hdeg_ge2 u huW; have := hdeg_ltW u huW; omega
  · intro h2
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hLne
    obtain ⟨u, _, _, rfl⟩ := Finset.card_eq_two.mp (hL2 e he)
    have huW : u ∈ W := hLsubW {u, _} he (Finset.mem_insert_self _ _)
    have := hdeg_ge2 u huW; have := hdeg_ltW u huW; omega
  · intro h3 h5
    dsimp only
    have hdeg2 : ∀ v ∈ W, deg v = 2 := by
      intro v hv
      by_contra hne2
      have hge4 : 4 ≤ deg v := by
        have h2 := hdeg_ge2 v hv; rcases heven v with ⟨m, hm⟩
        change deg v = m + m at hm; omega
      have hW5 : 5 ≤ W.card := by have := hdeg_ltW v hv; omega
      have hrest : 2 * (W.card - 1) ≤ ∑ w ∈ W.erase v, deg w := by
        calc 2 * (W.card - 1) = ∑ _w ∈ W.erase v, 2 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv]; ring
          _ ≤ ∑ w ∈ W.erase v, deg w := Finset.sum_le_sum (fun w hw => hdeg_ge2 w (Finset.mem_of_mem_erase hw))
      have htot := Finset.add_sum_erase W deg hv
      omega
    have hWcard : W.card = L.card := by
      have h2W : ∑ v ∈ W, deg v = 2 * W.card := by
        rw [Finset.sum_congr rfl hdeg2, Finset.sum_const, smul_eq_mul]; ring
      omega
    have hconn : ∀ u ∈ W, ∀ v ∈ W, gReach W L u v := by
      intro u hu v hv
      by_contra hnr
      -- Both `gComp W L u` and `gComp W L v` are disjoint nonempty subsets of `W`, each of size ≥ 3!
      have hcomp_ge3 : ∀ x ∈ W, 3 ≤ (gComp W L x).card := by
        intro x hx
        have hxdeg : deg x = 2 := hdeg2 x hx
        -- Two neighbors of `x` in `L` are both in `gComp W L x` and distinct from `x`!
        obtain ⟨e₁, e₂, he12, hflt⟩ := Finset.card_eq_two.mp hxdeg
        have he1m : e₁ ∈ L.filter (fun e => x ∈ e) := hflt ▸ Finset.mem_insert_self e₁ {e₂}
        have he2m : e₂ ∈ L.filter (fun e => x ∈ e) := hflt ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
        rcases Finset.mem_filter.mp he1m with ⟨he1L, hxe1⟩
        rcases Finset.mem_filter.mp he2m with ⟨he2L, hxe2⟩
        obtain ⟨y₁, hy1Eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxe1, hL2 e₁ he1L])
        obtain ⟨y₂, hy2Eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxe2, hL2 e₂ he2L])
        have hy1_er : y₁ ∈ e₁.erase x := hy1Eq ▸ Finset.mem_singleton_self y₁
        have hy2_er : y₂ ∈ e₂.erase x := hy2Eq ▸ Finset.mem_singleton_self y₂
        have hy1ne : y₁ ≠ x := Finset.ne_of_mem_erase hy1_er
        have hy2ne : y₂ ≠ x := Finset.ne_of_mem_erase hy2_er
        have he1_eq : e₁ = {x, y₁} := by rw [← Finset.insert_erase hxe1, hy1Eq]
        have he2_eq : e₂ = {x, y₂} := by rw [← Finset.insert_erase hxe2, hy2Eq]
        have hy12 : y₁ ≠ y₂ := fun h => he12 (by rw [he1_eq, he2_eq, h])
        have hy1W : y₁ ∈ W := hLsubW e₁ he1L (Finset.mem_of_mem_erase hy1_er)
        have hy2W : y₂ ∈ W := hLsubW e₂ he2L (Finset.mem_of_mem_erase hy2_er)
        have hsub : ({x, y₁, y₂} : Finset (Fin 14)) ⊆ gComp W L x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_gComp_self hx
          · exact Finset.mem_filter.mpr ⟨hy1W, Relation.ReflTransGen.single ⟨hx, hy1W, hy1ne.symm, he1_eq ▸ he1L⟩⟩
          · exact Finset.mem_filter.mpr ⟨hy2W, Relation.ReflTransGen.single ⟨hx, hy2W, hy2ne.symm, he2_eq ▸ he2L⟩⟩
        have h3c : ({x, y₁, y₂} : Finset (Fin 14)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hy1ne.symm, hy2ne.symm]),
              Finset.card_pair hy12]
        calc 3 = ({x, y₁, y₂} : Finset (Fin 14)).card := h3c.symm
          _ ≤ (gComp W L x).card := Finset.card_le_card hsub
      have hdisj := gComp_disjoint_of_not_reach hnr
      have hsub : gComp W L u ∪ gComp W L v ⊆ W :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have h1 := hcomp_ge3 u hu; have h2 := hcomp_ge3 v hv; omega
    refine ⟨hdeg2, hWcard, hconn, ?_⟩
    intro hL3 u hu v hv huv
    -- `W.card = 3`, `deg u = 2`: `u` is adjacent to BOTH vertices of `W.erase u`, including `v`!
    have hnb : ((L.filter (fun e => u ∈ e)).image (fun e => e.erase u)) =
        (W.erase u).image (fun w => ({w} : Finset (Fin 14))) := by
      apply Finset.eq_of_subset_of_card_le
      · intro S hS; rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heL, hue⟩
        obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hue, hL2 e heL])
        have hw_er : w ∈ e.erase u := hwEq ▸ Finset.mem_singleton_self w
        exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase hw_er, hLsubW e heL (Finset.mem_of_mem_erase hw_er)⟩, hwEq.symm⟩
      · have hinj1 : Set.InjOn (fun e : Finset (Fin 14) => e.erase u) (L.filter (fun e => u ∈ e)) := by
          intro e₁ he₁ e₂ he₂ hEq
          dsimp only at hEq
          rw [← Finset.insert_erase (Finset.mem_filter.mp he₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp he₂).2, hEq]
        have hinj2 : Set.InjOn (fun w : Fin 14 => ({w} : Finset (Fin 14))) (W.erase u) := by
          intro a _ b _ hEq; exact Finset.singleton_injective hEq
        rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
            Finset.card_erase_of_mem hu]
        have hdu2 : (L.filter (fun e => u ∈ e)).card = 2 := hdeg2 u hu
        have hWc : (Finset.univ.filter (fun v : Fin 14 => 0 < (L.filter (fun e => v ∈ e)).card)).card = L.card := hWcard
        omega
    have hvmem : ({v} : Finset (Fin 14)) ∈ (L.filter (fun e => u ∈ e)).image (fun e => e.erase u) := by
      rw [hnb]; exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv⟩, rfl⟩
    rcases Finset.mem_image.mp hvmem with ⟨e, he, heEq⟩
    rcases Finset.mem_filter.mp he with ⟨heL, hue⟩
    have : e = {u, v} := by rw [← Finset.insert_erase hue, heEq]
    exact this ▸ heL

private lemma walshSign_indVec14_eq (T S : Finset (Fin 14)) :
    walshSign T (indVec14 S) = (-1 : ℤ) ^ (T ∩ S).card := by
  unfold walshSign indVec14
  have h1 : ∏ k ∈ T, (if decide (k ∈ S) then (-1 : ℤ) else 1) =
      ∏ k ∈ T ∩ S, (-1 : ℤ) := by
    rw [← Finset.prod_filter]
    have hfilt : T.filter (fun k => decide (k ∈ S) = true) = T ∩ S := by ext k; simp
    rw [hfilt]
  rw [h1, Finset.prod_const]

private lemma four_second_deriv_hInt_eq_walsh (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (_hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    {i j : Fin 14} (hij : i ≠ j) {S : Finset (Fin 14)} (hiS : i ∉ S) (hjS : j ∉ S) :
    4 * (hInt f (indVec14 S) - hInt f (indVec14 (insert i S)) -
         hInt f (indVec14 (insert j S)) + hInt f (indVec14 (insert i (insert j S)))) =
      ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T),
        zCoeff f T * (-1 : ℤ) ^ ((T \ {i, j}) ∩ S).card := by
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

set_option maxHeartbeats 1600000 in
/-- **Exhaustion-Free `R_{ij} = 2` No-`(+2)` Obstruction (`M4`)**:
For any normalized, origin-sensitive, pointwise self-dual Boolean function `f : {0,1}^14 → {0,1}`
of degree `≤ 5`, and any isolated pair `i ≠ j` (`defectDeg f i = 0`, `defectDeg f j = 0`) with
`pairSlack f i j = 2`, there does NOT exist a 5-subset `T^* ⊇ {i, j}` with `zCoeff f T^* = 2`. -/
theorem isolated_r2_pair_no_deg5_pos2_anomaly_proof (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ k : Fin 14, f (fun m => decide (m = k)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    {i j : Fin 14} (hij : i ≠ j)
    (hi0 : defectDeg f i = 0) (hj0 : defectDeg f j = 0)
    (hr2 : pairSlack f i j = 2)
    (Tstar : Finset (Fin 14)) (hT5 : Tstar.card = 5) (hiT : i ∈ Tstar) (hjT : j ∈ Tstar)
    (hz2 : zCoeff f Tstar = 2) : False := by
  classical
  -- Step 1: Every `T ≠ Tstar` containing `{i, j}` has `coeffSlack f T = 0`!
  have hTstar_mem : Tstar ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hiT, hjT⟩
  have hTstar_slack : coeffSlack f Tstar = 2 := by
    unfold coeffSlack; simp only [hT5, hz2]; norm_num
  have hcs0 : ∀ T ∈ subsetsLe5, i ∈ T → j ∈ T → T ≠ Tstar → coeffSlack f T = 0 := by
    intro T hT hiTm hjTm hne
    have hmem : T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).erase Tstar :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hT, hiTm, hjTm⟩⟩
    have hsum_er : ∑ U ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).erase Tstar, coeffSlack f U = 0 := by
      have hadd := Finset.add_sum_erase (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)) (coeffSlack f) hTstar_mem
      unfold pairSlack at hr2; linarith
    have hle := Finset.single_le_sum (fun U _ => coeffSlack_nonneg f U) hmem
    have hnn := coeffSlack_nonneg f T
    omega
  have hz_even : ∀ T ∈ subsetsLe5, Even T.card → zCoeff f T = 0 := fun T hT hev =>
    zCoeff_eq_zero_of_self_dual_even f hdeg hsd (Finset.mem_filter.mp hT).2 hev
  let tstar : Finset (Fin 14) := Tstar \ {i, j}
  have hij_sub_Tstar : ({i, j} : Finset (Fin 14)) ⊆ Tstar := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have htstar_card : tstar.card = 3 := by
    rw [Finset.card_sdiff_of_subset hij_sub_Tstar, hT5, Finset.card_pair hij]
  have hi_not_ts : i ∉ tstar := by simp [tstar]
  have hj_not_ts : j ∉ tstar := by simp [tstar]
  have hTstar_eq : insert i (insert j tstar) = Tstar := by
    have hu := Finset.union_sdiff_of_subset hij_sub_Tstar
    rw [← hu]; ext x; simp [tstar]; tauto
  have hz3_std : ∀ k : Fin 14, k ≠ i → k ≠ j → zCoeff f {i, j, k} = -1 ∨ zCoeff f {i, j, k} = 0 := by
    intro k hki hkj
    let T : Finset (Fin 14) := {i, j, k}
    have hT3 : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]),
          Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
    have hne : T ≠ Tstar := fun h => by rw [h] at hT3; omega
    have hc0 := hcs0 T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩) (by simp [T]) (by simp [T]) hne
    unfold coeffSlack at hc0; simp only [hT3] at hc0
    change zCoeff f {i, j, k} * (zCoeff f {i, j, k} + 1) = 0 at hc0
    rcases mul_eq_zero.mp hc0 with h | h
    · exact Or.inr h
    · exact Or.inl (by omega)
  have hz5_std : ∀ t : Finset (Fin 14), t.card = 3 → i ∉ t → j ∉ t → t ≠ tstar →
      zCoeff f (insert i (insert j t)) = 0 ∨ zCoeff f (insert i (insert j t)) = 1 := by
    intro t ht hi hj hne
    let T := insert i (insert j t)
    have hT5' : T.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hi]), Finset.card_insert_of_notMem hj, ht]
    have hneT : T ≠ Tstar := by
      intro hEq; apply hne
      have : T \ {i, j} = Tstar \ {i, j} := congrArg (fun S => S \ {i, j}) hEq
      have hs : T \ {i, j} = t := by
        ext x; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hx, hn⟩
          · exact absurd (Or.inl rfl) hn
          · exact absurd (Or.inr rfl) hn
          · exact hx
        · intro hx; exact ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact hi hx; exact hj hx⟩
      rwa [hs] at this
    have hc0 := hcs0 T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩) (by simp [T]) (by simp [T]) hneT
    unfold coeffSlack at hc0; simp only [hT5'] at hc0
    change zCoeff f (insert i (insert j t)) * (zCoeff f (insert i (insert j t)) - 1) = 0 at hc0
    rcases mul_eq_zero.mp hc0 with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  -- Defect-free helpers for `i` and `j`
  have hno_def_i : ∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true := by
    intro k hki; by_contra hf
    have hfalse : f (fun m => decide (m = i ∨ m = k)) = false := by cases hv : f _ <;> simp_all
    have hge1 : (1 : ℤ) ≤ defectDeg f i := by
      unfold defectDeg
      have hle := Finset.single_le_sum
        (f := fun m => if f (fun r => decide (r = i ∨ r = m)) = false then (1 : ℤ) else 0)
        (fun _ _ => by split_ifs <;> omega) (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
      rw [hfalse] at hle; simpa using hle
    omega
  have hno_def_j : ∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true := by
    intro k hkj; by_contra hf
    have hfalse : f (fun m => decide (m = j ∨ m = k)) = false := by cases hv : f _ <;> simp_all
    have hge1 : (1 : ℤ) ≤ defectDeg f j := by
      unfold defectDeg
      have hle := Finset.single_le_sum
        (f := fun m => if f (fun r => decide (r = j ∨ r = m)) = false then (1 : ℤ) else 0)
        (fun _ _ => by split_ifs <;> omega) (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      rw [hfalse] at hle; simpa using hle
    omega
  -- Define `F0 := cleanPairTris f i j` (all triangles with `z = 1`; automatically excludes `tstar` since `z(Tstar) = 2 ≠ 1`!)
  let F0 : Finset (Finset (Fin 14)) := cleanPairTris f i j
  let Q : Finset (Fin 14) := cleanPairQ f i j
  have hts_notF0 : tstar ∉ F0 := by
    intro hm; have hz1 := (Finset.mem_filter.mp hm).2.2.2
    rw [hTstar_eq, hz2] at hz1; omega
  -- Step 2: General pair sum decomposition: `∑_{T ⊇ {i,j}} z_T g(T\{i,j}) = 2*g(tstar) + ∑_{t ∈ F0} g(t) - ∑_{k ∈ Q} g({k})`!
  have hpair_sum_decomp : ∀ g : Finset (Fin 14) → ℤ,
      ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T * g (T \ {i, j}) =
        2 * g tstar + (∑ t ∈ F0, g t) - (∑ k ∈ Q, g {k}) := by
    intro g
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
        intro r hr; apply Finset.sum_eq_zero; intro T hT
        have hc := (Finset.mem_powersetCard.mp hT).2
        split_ifs with hijT
        · rcases hr with rfl | rfl | rfl | rfl
          · have h2 : 2 ≤ T.card := by
              have := Finset.card_le_card (show ({i, j} : Finset (Fin 14)) ⊆ T by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto)
              rwa [Finset.card_pair hij] at this
            omega
          · have h2 : 2 ≤ T.card := by
              have := Finset.card_le_card (show ({i, j} : Finset (Fin 14)) ⊆ T by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto)
              rwa [Finset.card_pair hij] at this
            omega
          · rw [hz_even T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩) ⟨1, by omega⟩, zero_mul]
          · rw [hz_even T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩) ⟨2, by omega⟩, zero_mul]
        · rfl
      rw [hzero_layer 0 (by simp), hzero_layer 1 (by simp), hzero_layer 2 (by simp), hzero_layer 4 (by simp)]
      simp only [Finset.sum_filter]; ring
    rw [hsub_le5]
    have h3 :
        ∑ T ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j}) = - ∑ k ∈ Q, g {k} := by
      rw [← Finset.sum_neg_distrib]; symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => ({i, j, k} : Finset (Fin 14))) ?_ ?_ ?_ ?_
      · intro k hk _
        simp only [Q, cleanPairQ, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, by simp, by simp⟩
        rw [Finset.card_insert_of_notMem (by simp [hij, hk.1.symm]),
            Finset.card_insert_of_notMem (by simp [hk.2.1.symm]), Finset.card_singleton]
      · intro k₁ hk₁ _ k₂ hk₂ _ hEq
        simp only [Q, cleanPairQ, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hm : k₁ ∈ ({i, j, k₂} : Finset (Fin 14)) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd rfl hk₁.1
        · exact absurd rfl hk₁.2.1
        · rfl
      · intro T hT hne
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
        have h1c : (T \ {i, j}).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hT.1, Finset.card_pair hij]
        obtain ⟨k, hkEq⟩ := Finset.card_eq_one.mp h1c
        have hk_sd : k ∈ T \ {i, j} := hkEq ▸ Finset.mem_singleton_self k
        have hki : k ≠ i := fun h => (Finset.mem_sdiff.mp hk_sd).2 (by simp [h])
        have hkj : k ≠ j := fun h => (Finset.mem_sdiff.mp hk_sd).2 (by simp [h])
        have hTeq : ({i, j, k} : Finset (Fin 14)) = T := by
          have hu := Finset.union_sdiff_of_subset hsub; rw [hkEq] at hu; rw [← hu]; ext x; simp
        have hzm1 : zCoeff f {i, j, k} = -1 := by
          rcases hz3_std k hki hkj with h | h
          · exact h
          · rw [← hTeq, h, zero_mul] at hne; exact absurd rfl hne
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkj, hzm1⟩, ?_, hTeq⟩
        intro hg0; apply hne; rw [hkEq, neg_eq_zero.mp hg0, mul_zero]
      · intro k hk _
        simp only [Q, cleanPairQ, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hs : ({i, j, k} : Finset (Fin 14)) \ {i, j} = {k} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hn⟩
            · exact absurd (Or.inl rfl) hn
            · exact absurd (Or.inr rfl) hn
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by rintro (rfl | rfl); exact hk.1 rfl; exact hk.2.1 rfl⟩
        rw [hk.2.2, hs]; ring
    have h5 :
        ∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T),
          zCoeff f T * g (T \ {i, j}) = 2 * g tstar + ∑ t ∈ F0, g t := by
      have hTs5 : Tstar ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => i ∈ T ∧ j ∈ T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT5⟩, hiT, hjT⟩
      rw [← Finset.add_sum_erase _ _ hTs5, hz2]
      congr 1
      symm
      refine Finset.sum_bij_ne_zero (fun t _ _ => insert i (insert j t)) ?_ ?_ ?_ ?_
      · intro t ht _
        have hne : t ≠ tstar := fun h => hts_notF0 (h ▸ ht)
        simp only [F0, cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp, by simp⟩⟩
        · intro hEq; apply hne
          have hsd : insert i (insert j t) \ {i, j} = t := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hn⟩ => by rcases h with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
              fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact ht.2.1 hx; exact ht.2.2.1 hx⟩⟩
          rw [← hsd, hEq]
        · rw [Finset.card_insert_of_notMem (by simp [hij, ht.2.1]), Finset.card_insert_of_notMem ht.2.2.1, ht.1]
      · intro t₁ ht₁ _ t₂ ht₂ _ hEq
        simp only [F0, cleanPairTris, Finset.mem_filter] at ht₁ ht₂
        have hs : ∀ t : Finset (Fin 14), i ∉ t → j ∉ t → insert i (insert j t) \ {i, j} = t := by
          intro t hi hj; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hn⟩ => by rcases h with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
            fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact hi hx; exact hj hx⟩⟩
        rw [← hs t₁ ht₁.2.1 ht₁.2.2.1, ← hs t₂ ht₂.2.1 ht₂.2.2.1, hEq]
      · intro T hT hne
        rcases Finset.mem_erase.mp hT with ⟨hTne, hT5m⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT5m
        have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
        let t := T \ {i, j}
        have ht3 : t.card = 3 := by rw [Finset.card_sdiff_of_subset hsub, hT5m.1, Finset.card_pair hij]
        have hit : i ∉ t := by simp [t]
        have hjt : j ∉ t := by simp [t]
        have hTeq : insert i (insert j t) = T := by
          have hu := Finset.union_sdiff_of_subset hsub; rw [← hu]; ext x; simp [t]; tauto
        have hts_ne : t ≠ tstar := fun h => hTne (by rw [← hTeq, h, hTstar_eq])
        have hz1 : zCoeff f (insert i (insert j t)) = 1 := by
          rcases hz5_std t ht3 hit hjt hts_ne with h | h
          · rw [← hTeq, h, zero_mul] at hne; exact absurd rfl hne
          · exact h
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩, hit, hjt, hz1⟩,
          fun hg0 => hne (by simp [t] at hg0; rw [hg0, mul_zero]), hTeq⟩
      · intro t ht _
        simp only [F0, cleanPairTris, Finset.mem_filter] at ht
        have hs : insert i (insert j t) \ {i, j} = t := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hn⟩ => by rcases h with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
            fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact ht.2.1 hx; exact ht.2.2.1 hx⟩⟩
        rw [ht.2.2.2, hs, one_mul]
    rw [h3, h5]; ring
  -- Step 3: `|F0| = 6 + |Q|`
  have hF0_eq : (F0.card : ℤ) = 6 + (Q.card : ℤ) := by
    have hp := self_dual_pair_incidence_deg5_dim14 f hdeg h0 h1 hsd hij
    rw [hno_def_i j hij.symm] at hp
    simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero] at hp
    have hd := hpair_sum_decomp (fun _ => (1 : ℤ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hd
    linarith
  -- Step 4: Every 2-subset `e ⊆ [14] \ {i, j}` has EVEN triangle degree in `F0`!
  have hedge_even : ∀ e : Finset (Fin 14), e.card = 2 → i ∉ e → j ∉ e →
      Even (F0.filter (fun t => e ⊆ t)).card := by
    intro e he2 hie hje
    let U := insert i (insert j e)
    have hU4 : U.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hie]), Finset.card_insert_of_notMem hje, he2]
    have hbd := self_dual_quintic_boundary_even f hdeg hsd hU4
    have hsum_eq :
        (∑ T ∈ (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T), zCoeff f T) =
        (if e ⊆ tstar then (2 : ℤ) else 0) + ((F0.filter (fun t => e ⊆ t)).card : ℤ) := by
      have hcard_sum : ((F0.filter (fun t => e ⊆ t)).card : ℤ) =
          ∑ _ ∈ F0.filter (fun t => e ⊆ t), (1 : ℤ) := by simp
      rw [hcard_sum]
      have hU_in_Tstar : U ⊆ Tstar ↔ e ⊆ tstar := by
        constructor
        · intro hU x hxe
          refine Finset.mem_sdiff.mpr ⟨hU (by simp [U, hxe]), ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl) <;> [exact hie hxe; exact hje hxe]
        · intro hets x hx
          simp only [U, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxe
          · exact hiT
          · exact hjT
          · exact (Finset.mem_sdiff.mp (hets hxe)).1
      let S5 := (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => U ⊆ T)
      have hother :
          ∑ T ∈ S5.erase Tstar, zCoeff f T = ∑ _ ∈ F0.filter (fun t => e ⊆ t), (1 : ℤ) := by
        symm
        refine Finset.sum_bij_ne_zero (fun t _ _ => insert i (insert j t)) ?_ ?_ ?_ ?_
        · intro t ht _
          have htF := (Finset.mem_filter.mp ht).1
          have het := (Finset.mem_filter.mp ht).2
          have hne : t ≠ tstar := fun h => hts_notF0 (h ▸ htF)
          simp only [F0, cleanPairTris, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at htF
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩⟩
          · intro hEq; apply hne
            have hs : insert i (insert j t) \ {i, j} = t := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h, hn⟩ => by rcases h with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
                fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact htF.2.1 hx; exact htF.2.2.1 hx⟩⟩
            rw [← hs, hEq]
          · rw [Finset.card_insert_of_notMem (by simp [hij, htF.2.1]), Finset.card_insert_of_notMem htF.2.2.1, htF.1]
          · intro x hx; simp only [U, Finset.mem_insert] at hx ⊢
            rcases hx with rfl | rfl | hxe
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (het hxe))
        · intro t₁ ht₁ _ t₂ ht₂ _ hEq
          have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
          have hs : ∀ t : Finset (Fin 14), i ∉ t → j ∉ t → insert i (insert j t) \ {i, j} = t := by
            intro t hi hj; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hn⟩ => by rcases h with rfl | rfl | hx; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hx,
              fun hx => ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl); exact hi hx; exact hj hx⟩⟩
          rw [← hs t₁ h1'.1 h1'.2.1, ← hs t₂ h2'.1 h2'.2.1, hEq]
        · intro T hT hne
          rcases Finset.mem_erase.mp hT with ⟨hTne, hTS⟩
          simp only [S5, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hTS
          have hiTm : i ∈ T := hTS.2 (by simp [U])
          have hjTm : j ∈ T := hTS.2 (by simp [U])
          have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          let t := T \ {i, j}
          have ht3 : t.card = 3 := by rw [Finset.card_sdiff_of_subset hsub, hTS.1, Finset.card_pair hij]
          have hit : i ∉ t := by simp [t]
          have hjt : j ∉ t := by simp [t]
          have het : e ⊆ t := by
            intro x hxe; refine Finset.mem_sdiff.mpr ⟨hTS.2 (by simp [U, hxe]), ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> [exact hie hxe; exact hje hxe]
          have hTeq : insert i (insert j t) = T := by
            have hu := Finset.union_sdiff_of_subset hsub; rw [← hu]; ext x; simp [t]; tauto
          have hts_ne : t ≠ tstar := fun h => hTne (by rw [← hTeq, h, hTstar_eq])
          have hz1 : zCoeff f (insert i (insert j t)) = 1 := by
            rcases hz5_std t ht3 hit hjt hts_ne with h | h
            · rw [hTeq] at h; exact absurd h hne
            · exact h
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
            hit, hjt, hz1⟩, het⟩, one_ne_zero, hTeq⟩
        · intro t ht _; exact ((Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2).symm
      by_cases hets : e ⊆ tstar
      · rw [if_pos hets]
        have hTsS : Tstar ∈ S5 := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT5⟩, hU_in_Tstar.mpr hets⟩
        rw [← Finset.add_sum_erase _ _ hTsS, hz2, hother]
      · rw [if_neg hets, zero_add]
        have hnotS : Tstar ∉ S5 := fun hm => hets (hU_in_Tstar.mp (Finset.mem_filter.mp hm).2)
        have hS5er : S5.erase Tstar = S5 := Finset.erase_eq_of_notMem hnotS
        change ∑ T ∈ S5, zCoeff f T = _
        rw [← hS5er, hother]
    rw [hsum_eq] at hbd
    obtain ⟨m, hm⟩ := hbd
    split_ifs at hm
    · refine ⟨(m - 1).toNat, ?_⟩; omega
    · refine ⟨m.toNat, ?_⟩; omega
  -- Step 5: Exact vertex triangle degree in `F0`:
  -- `2 * 1_{k ∈ tstar} + d_{F0}(k) = 4 * f(e_i+e_j+e_k) + 1_{k ∈ Q}`!
  have hvert_deg : ∀ k : Fin 14, k ≠ i → k ≠ j →
      2 * (if k ∈ tstar then (1 : ℤ) else 0) + ((F0.filter (fun t => k ∈ t)).card : ℤ) =
        4 * (if f (indVec14 {i, j, k}) then (1 : ℤ) else 0) + (if k ∈ Q then 1 else 0) := by
    intro k hki hkj
    have hk_not_ij : i ∉ ({k} : Finset (Fin 14)) ∧ j ∉ ({k} : Finset (Fin 14)) :=
      ⟨by simp [hki.symm], by simp [hkj.symm]⟩
    have hk_eq := four_second_deriv_hInt_eq_walsh f hdeg hsd hij hk_not_ij.1 hk_not_ij.2
    have hlhsk :
        4 * (hInt f (indVec14 {k}) - hInt f (indVec14 (insert i {k})) -
             hInt f (indVec14 (insert j {k})) + hInt f (indVec14 (insert i (insert j {k})))) =
        8 - 8 * (if f (indVec14 {i, j, k}) then (1 : ℤ) else 0) := by
      have ha : indVec14 ({k} : Finset (Fin 14)) = fun m => decide (m = k) := by funext m; simp [indVec14]
      have hb : indVec14 (insert i ({k} : Finset (Fin 14))) = fun m => decide (m = i ∨ m = k) := by funext m; simp [indVec14]
      have hc : indVec14 (insert j ({k} : Finset (Fin 14))) = fun m => decide (m = j ∨ m = k) := by funext m; simp [indVec14]
      rw [ha, hb, hc]; unfold hInt boolToInt
      rw [h1 k, hno_def_i k hki, hno_def_j k hkj]
      cases f (indVec14 {i, j, k}) <;> norm_num
    have hrhs_k := hpair_sum_decomp (fun A => (-1 : ℤ) ^ (A ∩ {k}).card)
    rw [hlhsk, hrhs_k] at hk_eq
    have hts_k : (-1 : ℤ) ^ (tstar ∩ {k}).card = 1 - 2 * (if k ∈ tstar then (1 : ℤ) else 0) := by
      by_cases hkt : k ∈ tstar
      · have : tstar ∩ {k} = {k} := by ext m; simp [hkt]
        rw [this, if_pos hkt]; norm_num
      · have : tstar ∩ {k} = ∅ := by ext m; simp [hkt]
        rw [this, if_neg hkt]; norm_num
    have htri_k :
        ∑ t ∈ F0, (-1 : ℤ) ^ (t ∩ {k}).card =
        (F0.card : ℤ) - 2 * ((F0.filter (fun t => k ∈ t)).card : ℤ) := by
      have hterm : ∀ t ∈ F0, (-1 : ℤ) ^ (t ∩ {k}).card = 1 - 2 * (if k ∈ t then (1 : ℤ) else 0) := by
        intro t _; by_cases hkt : k ∈ t
        · have : t ∩ {k} = {k} := by ext m; simp [hkt]
          rw [this, if_pos hkt]; norm_num
        · have : t ∩ {k} = ∅ := by ext m; simp [hkt]
          rw [this, if_neg hkt]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hq_k :
        ∑ m ∈ Q, (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card =
        (Q.card : ℤ) - 2 * (if k ∈ Q then (1 : ℤ) else 0) := by
      have hterm : ∀ m ∈ Q, (-1 : ℤ) ^ (({m} : Finset (Fin 14)) ∩ {k}).card = 1 - 2 * (if m = k then (1 : ℤ) else 0) := by
        intro m _; by_cases hmk : m = k
        · subst hmk; simp
        · have : ({m} : Finset (Fin 14)) ∩ {k} = ∅ := by ext r; simp [hmk]
          rw [this, if_neg hmk]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter]
      by_cases hkQ : k ∈ Q
      · have hsing : Q.filter (fun m => m = k) = {k} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hkQ, h⟩⟩
        rw [if_pos hkQ, hsing]; simp
      · have hemp : Q.filter (fun m => m = k) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hm hEq; subst hEq; exact hkQ hm
        rw [if_neg hkQ, hemp]; simp
    rw [hts_k, htri_k, hq_k] at hk_eq
    linarith
  -- Step 6: Link graph at every `k ∉ {i, j}` is an even-degree simple graph!
  let linkOf : Fin 14 → Finset (Finset (Fin 14)) := fun k =>
    (F0.filter (fun t => k ∈ t)).image (fun t => t.erase k)
  have hlink_card : ∀ k : Fin 14, (linkOf k).card = (F0.filter (fun t => k ∈ t)).card := by
    intro k; unfold linkOf
    apply Finset.card_image_of_injOn
    intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only at hEq
    rw [← Finset.insert_erase (Finset.mem_filter.mp ht₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp ht₂).2, hEq]
  have hlink_2 : ∀ k : Fin 14, ∀ e ∈ linkOf k, e.card = 2 := by
    intro k e he; rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    rcases Finset.mem_filter.mp ht with ⟨htF, hkt⟩
    have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2
    rw [Finset.card_erase_of_mem hkt, ht3]
  have hlink_even : ∀ k : Fin 14, k ≠ i → k ≠ j →
      ∀ v : Fin 14, Even ((linkOf k).filter (fun e => v ∈ e)).card := by
    intro k hki hkj v
    by_cases hvk : v = k
    · subst hvk
      have hemp : (linkOf v).filter (fun e => v ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e he hve
        rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
        exact Finset.notMem_erase v t hve
      rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
    · by_cases hvij : v = i ∨ v = j
      · have hemp : (linkOf k).filter (fun e => v ∈ e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro e he hve
          rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
          have htF := (Finset.mem_filter.mp ht).1
          have hvt : v ∈ t := Finset.mem_of_mem_erase hve
          rcases hvij with rfl | rfl
          · exact (Finset.mem_filter.mp htF).2.1 hvt
          · exact (Finset.mem_filter.mp htF).2.2.1 hvt
        rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
      · push Not at hvij
        have hbij : ((linkOf k).filter (fun e => v ∈ e)).card =
            (F0.filter (fun t => ({k, v} : Finset (Fin 14)) ⊆ t)).card := by
          refine Finset.card_bij (fun e _ => insert k e) ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heL, hve⟩
            rcases Finset.mem_image.mp heL with ⟨t, ht, rfl⟩
            rcases Finset.mem_filter.mp ht with ⟨htF, hkt⟩
            rw [Finset.insert_erase hkt]
            exact Finset.mem_filter.mpr ⟨htF, by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact hkt
              · exact Finset.mem_of_mem_erase hve⟩
          · intro e₁ he₁ e₂ he₂ hEq
            have hk1 : k ∉ e₁ := by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp he₁).1 with ⟨t, _, rfl⟩
              exact Finset.notMem_erase k t
            have hk2 : k ∉ e₂ := by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp he₂).1 with ⟨t, _, rfl⟩
              exact Finset.notMem_erase k t
            have := congrArg (fun S => S.erase k) hEq
            rwa [Finset.erase_insert hk1, Finset.erase_insert hk2] at this
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htF, hsub⟩
            have hkt : k ∈ t := hsub (Finset.mem_insert_self k {v})
            have hvt : v ∈ t := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
            refine ⟨t.erase k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨t, Finset.mem_filter.mpr ⟨htF, hkt⟩, rfl⟩, Finset.mem_erase.mpr ⟨hvk, hvt⟩⟩,
              Finset.insert_erase hkt⟩
        rw [hbij]
        exact hedge_even {k, v} (Finset.card_pair (Ne.symm hvk))
          (by simp [hki.symm, hvij.1.symm]) (by simp [hkj.symm, hvij.2.symm])
  -- Step 7: Deduce exact degrees of every vertex `k ∉ {i, j}`:
  -- - `k ∈ tstar` ⇒ `d(k) = 3` and `k ∈ Q`!
  -- - `k ∉ tstar, k ∈ Q` ⇒ `d(k) = 5`!
  -- - `k ∉ tstar, k ∉ Q` ⇒ `d(k) ∈ {0, 4}`!
  have hd_ts : ∀ k ∈ tstar, (F0.filter (fun t => k ∈ t)).card = 3 ∧ k ∈ Q := by
    intro k hkt
    have hki : k ≠ i := fun h => hi_not_ts (h ▸ hkt)
    have hkj : k ≠ j := fun h => hj_not_ts (h ▸ hkt)
    have hd := hvert_deg k hki hkj
    rw [if_pos hkt] at hd
    have hne1 := (even_simple_graph_le5 (linkOf k) (hlink_2 k) (hlink_even k hki hkj)).1
    have hne2 := (even_simple_graph_le5 (linkOf k) (hlink_2 k) (hlink_even k hki hkj)).2.1
    rw [hlink_card k] at hne1 hne2
    by_cases hkQ : k ∈ Q
    · rw [if_pos hkQ] at hd
      cases hfv : f (indVec14 {i, j, k})
      · simp [hfv] at hd; omega
      · simp [hfv] at hd; exact ⟨by omega, hkQ⟩
    · rw [if_neg hkQ] at hd
      cases hfv : f (indVec14 {i, j, k}) <;> simp [hfv] at hd <;> omega
  have hd_nots : ∀ k : Fin 14, k ≠ i → k ≠ j → k ∉ tstar →
      ((k ∈ Q → (F0.filter (fun t => k ∈ t)).card = 5) ∧
       (k ∉ Q → (F0.filter (fun t => k ∈ t)).card = 0 ∨ (F0.filter (fun t => k ∈ t)).card = 4)) := by
    intro k hki hkj hnts
    have hd := hvert_deg k hki hkj
    rw [if_neg hnts] at hd
    have hne1 := (even_simple_graph_le5 (linkOf k) (hlink_2 k) (hlink_even k hki hkj)).1
    rw [hlink_card k] at hne1
    constructor
    · intro hkQ; rw [if_pos hkQ] at hd
      cases hfv : f (indVec14 {i, j, k}) <;> simp [hfv] at hd <;> omega
    · intro hnkQ; rw [if_neg hnkQ] at hd
      cases hfv : f (indVec14 {i, j, k})
      · simp only [hfv, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero] at hd
        exact Or.inl (by omega)
      · simp only [hfv, ↓reduceIte, mul_zero, zero_add, mul_one, add_zero] at hd
        exact Or.inr (by omega)
  -- Define active vertices `V0` and active edges `E0` of `K0 = (V0, E0, F0)`!
  let V0 : Finset (Fin 14) := cleanPairVerts f i j
  let E0 : Finset (Finset (Fin 14)) := cleanPairEdges f i j
  have hV0_not_ij : ∀ v ∈ V0, v ≠ i ∧ v ≠ j := by
    intro v hv; rcases Finset.mem_filter.mp hv with ⟨_, t, htF, hvt⟩
    have htf := (Finset.mem_filter.mp htF).2
    exact ⟨fun h => htf.1 (h ▸ hvt), fun h => htf.2.1 (h ▸ hvt)⟩
  have hV0_le12 : V0.card ≤ 12 := by
    have hsub : V0 ⊆ (Finset.univ.erase i).erase j := by
      intro v hv; have hne := hV0_not_ij v hv
      exact Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ v⟩⟩
    have h12 : ((Finset.univ.erase i).erase j : Finset (Fin 14)).card = 12 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq h12)
  have hts_sub_V0 : tstar ⊆ V0 := by
    intro k hk
    have hc3 := (hd_ts k hk).1
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (F0.filter (fun t => k ∈ t)).card)
    rcases Finset.mem_filter.mp ht with ⟨htF, hkt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, t, htF, hkt⟩
  have hQ_sub_V0 : Q ⊆ V0 := by
    intro k hkQ
    have hki : k ≠ i := (Finset.mem_filter.mp hkQ).2.1
    have hkj : k ≠ j := (Finset.mem_filter.mp hkQ).2.2.1
    have hpos : 0 < (F0.filter (fun t => k ∈ t)).card := by
      by_cases hkt : k ∈ tstar
      · rw [(hd_ts k hkt).1]; omega
      · rw [(hd_nots k hki hkj hkt).1 hkQ]; omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp ht with ⟨htF, hkt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, t, htF, hkt⟩
  have hts_sub_Q : tstar ⊆ Q := fun k hk => (hd_ts k hk).2
  have hV0_deg_range : ∀ v ∈ V0, 3 ≤ (F0.filter (fun t => v ∈ t)).card ∧ (F0.filter (fun t => v ∈ t)).card ≤ 5 := by
    intro v hv
    have hne := hV0_not_ij v hv
    have hpos : 0 < (F0.filter (fun t => v ∈ t)).card := by
      rcases (Finset.mem_filter.mp hv).2 with ⟨t, htF, hvt⟩
      exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hvt⟩⟩
    by_cases hvt : v ∈ tstar
    · rw [(hd_ts v hvt).1]; omega
    · by_cases hvQ : v ∈ Q
      · rw [(hd_nots v hne.1 hne.2 hvt).1 hvQ]; omega
      · rcases (hd_nots v hne.1 hne.2 hvt).2 hvQ with h0' | h4'
        · omega
        · omega
  -- Step 8: Every active edge `e ∈ E0` lies in EXACTLY 2 triangles of `F0`, and graph deg = triangle deg!
  have hE0_valid : ∀ e ∈ E0, e.card = 2 ∧ e ⊆ V0 := by
    intro e he; rcases Finset.mem_filter.mp he with ⟨he2, t, htF, het⟩
    refine ⟨(Finset.mem_powersetCard.mp he2).2, fun v hve =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, htF, het hve⟩⟩
  have hE0_deg2 : ∀ e ∈ E0, (F0.filter (fun t => e ⊆ t)).card = 2 := by
    intro e he
    have hev := hE0_valid e he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hev.1
    have huV : u ∈ V0 := hev.2 (Finset.mem_insert_self u {v})
    have hne_u := hV0_not_ij u huV
    have hlu := even_simple_graph_le5 (linkOf u) (hlink_2 u) (hlink_even u hne_u.1 hne_u.2)
    have hlu_range := hV0_deg_range u huV
    rw [← hlink_card u] at hlu_range
    have hlu_prop := hlu.2.2 hlu_range.1 hlu_range.2
    -- Number of triangles containing `{u, v}` = degree of `v` in `linkOf u`!
    have hbij : (F0.filter (fun t => ({u, v} : Finset (Fin 14)) ⊆ t)).card =
        ((linkOf u).filter (fun e' => v ∈ e')).card := by
      refine Finset.card_bij (fun t _ => t.erase u) ?_ ?_ ?_
      · intro t ht; rcases Finset.mem_filter.mp ht with ⟨htF, hsub⟩
        have hut : u ∈ t := hsub (Finset.mem_insert_self u {v})
        have hvt : v ∈ t := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hut⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨huv.symm, hvt⟩⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        have hu1 : u ∈ t₁ := (Finset.mem_filter.mp ht₁).2 (Finset.mem_insert_self u {v})
        have hu2 : u ∈ t₂ := (Finset.mem_filter.mp ht₂).2 (Finset.mem_insert_self u {v})
        rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, hEq]
      · intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨he'L, hve'⟩
        rcases Finset.mem_image.mp he'L with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨htF, hut⟩
        refine ⟨t, Finset.mem_filter.mpr ⟨htF, ?_⟩, rfl⟩
        intro z hz; simp at hz; rcases hz with rfl | rfl
        · exact hut
        · exact Finset.mem_of_mem_erase hve'
    rw [hbij]
    -- `v` is active in `linkOf u` since `{u, v} ∈ E0`!
    have hv_act : 0 < ((linkOf u).filter (fun e' => v ∈ e')).card := by
      rw [← hbij]
      rcases (Finset.mem_filter.mp he).2 with ⟨t, htF, het⟩
      exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, het⟩⟩
    exact hlu_prop.1 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_act⟩)
  have hE0_deg_eq : ∀ v ∈ V0, (E0.filter (fun e => v ∈ e)).card = (F0.filter (fun t => v ∈ t)).card := by
    intro v hv
    -- `2 * (E0.filter (v ∈ ·)).card = 2 * (F0.filter (v ∈ ·)).card` by double-counting `(e, t)` with `v ∈ e ⊆ t`!
    have h1 : ∑ e ∈ E0.filter (fun e => v ∈ e), (F0.filter (fun t => e ⊆ t)).card =
        2 * (E0.filter (fun e => v ∈ e)).card := by
      rw [Finset.sum_congr rfl (fun e he => hE0_deg2 e (Finset.mem_filter.mp he).1),
          Finset.sum_const, smul_eq_mul]; ring
    have h2 : ∑ e ∈ E0.filter (fun e => v ∈ e), (F0.filter (fun t => e ⊆ t)).card =
        2 * (F0.filter (fun t => v ∈ t)).card := by
      have hswap :
          ∑ e ∈ E0.filter (fun e => v ∈ e), (F0.filter (fun t => e ⊆ t)).card =
          ∑ t ∈ F0.filter (fun t => v ∈ t), (E0.filter (fun e => v ∈ e ∧ e ⊆ t)).card := by
        have ha : ∀ e ∈ E0.filter (fun e => v ∈ e),
            (F0.filter (fun t => e ⊆ t)).card =
            ∑ t ∈ F0.filter (fun t => v ∈ t), if e ⊆ t then 1 else 0 := by
          intro e he; rw [← Finset.card_filter, Finset.filter_filter]
          congr 1; ext t; simp only [Finset.mem_filter]
          exact ⟨fun ⟨htF, het⟩ => ⟨htF, het (Finset.mem_filter.mp he).2, het⟩, fun ⟨htF, _, het⟩ => ⟨htF, het⟩⟩
        rw [Finset.sum_congr rfl ha, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _; rw [← Finset.card_filter, Finset.filter_filter]
      rw [hswap]
      have h2t : ∀ t ∈ F0.filter (fun t => v ∈ t), (E0.filter (fun e => v ∈ e ∧ e ⊆ t)).card = 2 := by
        intro t ht; rcases Finset.mem_filter.mp ht with ⟨htF, hvt⟩
        have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2
        have hbij : (t.erase v).card = (E0.filter (fun e => v ∈ e ∧ e ⊆ t)).card := by
          refine Finset.card_bij (fun w _ => ({v, w} : Finset (Fin 14))) ?_ ?_ ?_
          · intro w hw
            have hsub : ({v, w} : Finset (Fin 14)) ⊆ t := by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact hvt
              · exact Finset.mem_of_mem_erase hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.ne_of_mem_erase hw).symm⟩,
               t, htF, hsub⟩, Finset.mem_insert_self v {w}, hsub⟩
          · intro w₁ hw₁ w₂ _ hEq
            have hm : w₁ ∈ ({v, w₂} : Finset (Fin 14)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.resolve_left (Finset.ne_of_mem_erase hw₁)
          · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, hve, het⟩
            have he2 : e.card = 2 := (hE0_valid e heE).1
            obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hve, he2])
            have hw_er : w ∈ e.erase v := hwEq ▸ Finset.mem_singleton_self w
            exact ⟨w, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw_er, het (Finset.mem_of_mem_erase hw_er)⟩,
              by rw [← Finset.insert_erase hve, hwEq]⟩
        rw [← hbij, Finset.card_erase_of_mem hvt, ht3]
      rw [Finset.sum_congr rfl h2t, Finset.sum_const, smul_eq_mul]; ring
    omega
  -- Step 9: Global Euler characteristic `χ(K0) = |V0| - |E0| + |F0| = 3`!
  have h3F0_eq : ∑ v ∈ V0, (F0.filter (fun t => v ∈ t)).card = 3 * F0.card := by
    have h1 : ∀ v ∈ V0, (F0.filter (fun t => v ∈ t)).card = ∑ t ∈ F0, if v ∈ t then 1 else 0 := fun v _ => by
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ t ∈ F0, (∑ v ∈ V0, if v ∈ t then 1 else 0) = 3 := by
      intro t htF
      rw [← Finset.card_filter]
      have hflt : V0.filter (fun v => v ∈ t) = t := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hvt => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, htF, hvt⟩, hvt⟩⟩
      rw [hflt]; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; ring
  have h2E0_eq : 2 * E0.card = 3 * F0.card := by
    have hsumE : ∑ v ∈ V0, (E0.filter (fun e => v ∈ e)).card = 2 * E0.card := by
      have h1 : ∀ v ∈ V0, (E0.filter (fun e => v ∈ e)).card = ∑ e ∈ E0, if v ∈ e then 1 else 0 := fun v _ => by
        rw [Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ e ∈ E0, (∑ v ∈ V0, if v ∈ e then 1 else 0) = 2 := by
        intro e he; rw [← Finset.card_filter]
        rw [show V0.filter (fun v => v ∈ e) = e by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hve => ⟨(hE0_valid e he).2 hve, hve⟩⟩]
        exact (hE0_valid e he).1
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; ring
    rw [← hsumE, Finset.sum_congr rfl hE0_deg_eq, h3F0_eq]
  have hchi_K0 : (V0.card : ℤ) - (E0.card : ℤ) + (F0.card : ℤ) = 3 := by
    -- Split `V0` into `tstar` (deg 3), `Q \ tstar` (deg 5), `V0 \ Q` (deg 4)!
    have hsum_deg : (∑ v ∈ V0, ((F0.filter (fun t => v ∈ t)).card : ℤ)) =
        4 * (V0.card : ℤ) + (Q.card : ℤ) - 6 := by
      have hterm : ∀ v ∈ V0, ((F0.filter (fun t => v ∈ t)).card : ℤ) =
          4 + (if v ∈ Q then (1 : ℤ) else 0) - 2 * (if v ∈ tstar then (1 : ℤ) else 0) := by
        intro v hv
        have hne := hV0_not_ij v hv
        by_cases hvt : v ∈ tstar
        · have := hd_ts v hvt; rw [this.1, if_pos this.2, if_pos hvt]; norm_num
        · rw [if_neg hvt]
          by_cases hvQ : v ∈ Q
          · rw [(hd_nots v hne.1 hne.2 hvt).1 hvQ, if_pos hvQ]; norm_num
          · rcases (hd_nots v hne.1 hne.2 hvt).2 hvQ with h0' | h4'
            · have := (hV0_deg_range v hv).1; omega
            · rw [h4', if_neg hvQ]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hQcnt : (∑ v ∈ V0, if v ∈ Q then (1 : ℤ) else 0) = (Q.card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hvQ => ⟨hQ_sub_V0 hvQ, hvQ⟩⟩
      have hTscnt : (∑ v ∈ V0, if v ∈ tstar then (1 : ℤ) else 0) = 3 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have : V0.filter (fun v => v ∈ tstar) = tstar := by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hvt => ⟨hts_sub_V0 hvt, hvt⟩⟩
        rw [this, htstar_card]; norm_num
      rw [hQcnt, hTscnt]; ring
    have h3F0_z : (∑ v ∈ V0, ((F0.filter (fun t => v ∈ t)).card : ℤ)) = 3 * (F0.card : ℤ) := by
      exact_mod_cast h3F0_eq
    have h2E0_z : 2 * (E0.card : ℤ) = 3 * (F0.card : ℤ) := by exact_mod_cast h2E0_eq
    linarith
  -- Step 10: Partition `K0` into connected components `comps = gComps V0 E0`!
  let comps : Finset (Finset (Fin 14)) := gComps V0 E0
  let compE : Finset (Fin 14) → Finset (Finset (Fin 14)) := fun C => E0.filter (fun e => e ⊆ C)
  let compF : Finset (Fin 14) → Finset (Finset (Fin 14)) := fun C => F0.filter (fun t => t ⊆ C)
  let compChi : Finset (Fin 14) → ℤ := fun C => (C.card : ℤ) - ((compE C).card : ℤ) + ((compF C).card : ℤ)
  -- Every component `C ∈ comps` is nonempty, contained in `V0`, closed under edges/triangles, and satisfies `1 ≤ compChi C ≤ 2`!
  have hcomp_prop : ∀ C ∈ comps,
      C.Nonempty ∧ C ⊆ V0 ∧
      (∀ e ∈ E0, (∃ v ∈ C, v ∈ e) → e ∈ compE C) ∧
      (∀ t ∈ F0, (∃ v ∈ C, v ∈ t) → t ∈ compF C) ∧
      2 * (compE C).card = 3 * (compF C).card ∧
      1 ≤ compChi C ∧ compChi C ≤ 2 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u₀, hu₀, rfl⟩
    have hneC : (gComp V0 E0 u₀).Nonempty := ⟨u₀, mem_gComp_self hu₀⟩
    have hsubV : gComp V0 E0 u₀ ⊆ V0 := Finset.filter_subset _ _
    have hEclosed : ∀ e ∈ E0, (∃ v ∈ gComp V0 E0 u₀, v ∈ e) → e ∈ compE (gComp V0 E0 u₀) := by
      intro e he ⟨v, hvC, hve⟩
      refine Finset.mem_filter.mpr ⟨he, fun w hwe => ?_⟩
      by_cases hwv : w = v
      · exact hwv ▸ hvC
      · have hev := hE0_valid e he
        have he_eq : e = {v, w} := by
          have hsub : ({v, w} : Finset (Fin 14)) ⊆ e := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hev.1, Finset.card_pair (Ne.symm hwv)])).symm
        have hwV : w ∈ V0 := hev.2 hwe
        have hvV : v ∈ V0 := hsubV hvC
        exact Finset.mem_filter.mpr ⟨hwV, gReach_trans (Finset.mem_filter.mp hvC).2
          (Relation.ReflTransGen.single ⟨hvV, hwV, Ne.symm hwv, he_eq ▸ he⟩)⟩
    have hFclosed : ∀ t ∈ F0, (∃ v ∈ gComp V0 E0 u₀, v ∈ t) → t ∈ compF (gComp V0 E0 u₀) := by
      intro t htF ⟨v, hvC, hvt⟩
      refine Finset.mem_filter.mpr ⟨htF, fun w hwt => ?_⟩
      by_cases hwv : w = v
      · exact hwv ▸ hvC
      · have he_sub : ({v, w} : Finset (Fin 14)) ⊆ t := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have heE0 : ({v, w} : Finset (Fin 14)) ∈ E0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Ne.symm hwv)⟩,
            t, htF, he_sub⟩
        exact (Finset.mem_filter.mp (hEclosed {v, w} heE0 ⟨v, hvC, Finset.mem_insert_self v {w}⟩)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hEdeg2C : ∀ e ∈ compE (gComp V0 E0 u₀), ((compF (gComp V0 E0 u₀)).filter (fun t => e ⊆ t)).card = 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE0, heC⟩
      have hEq : (compF (gComp V0 E0 u₀)).filter (fun t => e ⊆ t) = F0.filter (fun t => e ⊆ t) := by
        ext t; simp only [compF, Finset.mem_filter]
        constructor
        · exact fun ⟨⟨htF, _⟩, het⟩ => ⟨htF, het⟩
        · intro ⟨htF, het⟩
          obtain ⟨v, _, _, rfl⟩ := Finset.card_eq_two.mp (hE0_valid e heE0).1
          exact ⟨⟨htF, (Finset.mem_filter.mp (hFclosed t htF ⟨v, heC (Finset.mem_insert_self v _),
            het (Finset.mem_insert_self v _)⟩)).2⟩, het⟩
      rw [hEq, hE0_deg2 e heE0]
    have h2E3F : 2 * (compE (gComp V0 E0 u₀)).card = 3 * (compF (gComp V0 E0 u₀)).card := by
      have h1 : ∑ e ∈ compE (gComp V0 E0 u₀), ((compF (gComp V0 E0 u₀)).filter (fun t => e ⊆ t)).card =
          2 * (compE (gComp V0 E0 u₀)).card := by
        rw [Finset.sum_congr rfl hEdeg2C, Finset.sum_const, smul_eq_mul]; ring
      have h2 : ∑ e ∈ compE (gComp V0 E0 u₀), ((compF (gComp V0 E0 u₀)).filter (fun t => e ⊆ t)).card =
          3 * (compF (gComp V0 E0 u₀)).card := by
        have hsw : ∑ e ∈ compE (gComp V0 E0 u₀), ((compF (gComp V0 E0 u₀)).filter (fun t => e ⊆ t)).card =
            ∑ t ∈ compF (gComp V0 E0 u₀), ((compE (gComp V0 E0 u₀)).filter (fun e => e ⊆ t)).card := by
          have ha : ∀ e ∈ compE (gComp V0 E0 u₀),
              ((compF (gComp V0 E0 u₀)).filter (fun t => e ⊆ t)).card =
              ∑ t ∈ compF (gComp V0 E0 u₀), if e ⊆ t then 1 else 0 := fun _ _ => by rw [Finset.card_filter]
          rw [Finset.sum_congr rfl ha, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro t _; rw [Finset.card_filter]
        rw [hsw]
        have h3t : ∀ t ∈ compF (gComp V0 E0 u₀), ((compE (gComp V0 E0 u₀)).filter (fun e => e ⊆ t)).card = 3 := by
          intro t ht; rcases Finset.mem_filter.mp ht with ⟨htF, htC⟩
          have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2
          have hflt : (compE (gComp V0 E0 u₀)).filter (fun e => e ⊆ t) = Finset.powersetCard 2 t := by
            ext e; simp only [compE, Finset.mem_filter, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨heE0, _⟩, het⟩; exact ⟨het, (hE0_valid e heE0).1⟩
            · rintro ⟨het, he2⟩
              exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he2⟩, t, htF, het⟩,
                Finset.Subset.trans het htC⟩, het⟩
          rw [hflt, Finset.card_powersetCard, ht3]; norm_num
        rw [Finset.sum_congr rfl h3t, Finset.sum_const, smul_eq_mul]; ring
      omega
    have hchi_ge1 : 1 ≤ compChi (gComp V0 E0 u₀) := by
      have h2Ele5C : 2 * (compE (gComp V0 E0 u₀)).card ≤ 5 * (gComp V0 E0 u₀).card := by
        have hsumE : ∑ v ∈ gComp V0 E0 u₀, ((compE (gComp V0 E0 u₀)).filter (fun e => v ∈ e)).card =
            2 * (compE (gComp V0 E0 u₀)).card := by
          have ha : ∀ v ∈ gComp V0 E0 u₀, ((compE (gComp V0 E0 u₀)).filter (fun e => v ∈ e)).card =
              ∑ e ∈ compE (gComp V0 E0 u₀), if v ∈ e then 1 else 0 := fun _ _ => by rw [Finset.card_filter]
          rw [Finset.sum_congr rfl ha, Finset.sum_comm]
          have h2e : ∀ e ∈ compE (gComp V0 E0 u₀), (∑ v ∈ gComp V0 E0 u₀, if v ∈ e then 1 else 0) = 2 := by
            intro e he; rw [← Finset.card_filter]
            rcases Finset.mem_filter.mp he with ⟨heE0, heC⟩
            rw [show (gComp V0 E0 u₀).filter (fun v => v ∈ e) = e by
              ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hve => ⟨heC hve, hve⟩⟩]
            exact (hE0_valid e heE0).1
          rw [Finset.sum_congr rfl h2e, Finset.sum_const, smul_eq_mul]; ring
        rw [← hsumE]
        calc ∑ v ∈ gComp V0 E0 u₀, ((compE (gComp V0 E0 u₀)).filter (fun e => v ∈ e)).card
            ≤ ∑ v ∈ gComp V0 E0 u₀, 5 := by
              apply Finset.sum_le_sum; intro v hvC
              have hsub : (compE (gComp V0 E0 u₀)).filter (fun e => v ∈ e) ⊆ E0.filter (fun e => v ∈ e) :=
                Finset.filter_subset_filter _ (Finset.filter_subset _ _)
              calc ((compE (gComp V0 E0 u₀)).filter (fun e => v ∈ e)).card
                  ≤ (E0.filter (fun e => v ∈ e)).card := Finset.card_le_card hsub
                _ = (F0.filter (fun t => v ∈ t)).card := hE0_deg_eq v (hsubV hvC)
                _ ≤ 5 := (hV0_deg_range v (hsubV hvC)).2
          _ = 5 * (gComp V0 E0 u₀).card := by rw [Finset.sum_const, smul_eq_mul]; ring
      have hCpos : 1 ≤ (gComp V0 E0 u₀).card := Finset.card_pos.mpr hneC
      dsimp only [compChi]; omega
    -- Prove `compChi (gComp V0 E0 u₀) ≤ 2` via `closed_simplicial_2manifold_euler_le_two`!
    have hFneC : (compF (gComp V0 E0 u₀)).Nonempty := by
      rcases (Finset.mem_filter.mp hu₀).2 with ⟨t, htF, hu₀t⟩
      exact ⟨t, hFclosed t htF ⟨u₀, mem_gComp_self hu₀, hu₀t⟩⟩
    have hVconnC : ∀ u ∈ gComp V0 E0 u₀, ∀ v ∈ gComp V0 E0 u₀, gReach (gComp V0 E0 u₀) (compE (gComp V0 E0 u₀)) u v := by
      intro u hu v hv
      have hpath : gReach V0 E0 u v :=
        gReach_trans (gReach_symm (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
      -- Every vertex & edge along `hpath` stays in `gComp V0 E0 u₀` and `compE`!
      have hlift : ∀ x y, gReach V0 E0 x y → x ∈ gComp V0 E0 u₀ →
          gReach (gComp V0 E0 u₀) (compE (gComp V0 E0 u₀)) x y := by
        intro x y hp hxC
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hxa hab ih =>
          have haC : a ∈ gComp V0 E0 u₀ :=
            Finset.mem_filter.mpr ⟨hab.1, gReach_trans (Finset.mem_filter.mp hxC).2 hxa⟩
          have heC := hEclosed {a, b} hab.2.2.2 ⟨a, haC, Finset.mem_insert_self a {b}⟩
          have hbC : b ∈ gComp V0 E0 u₀ :=
            (Finset.mem_filter.mp heC).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          exact gReach_trans ih (Relation.ReflTransGen.single ⟨haC, hbC, hab.2.2.1, heC⟩)
      exact hlift u v hpath hu
    have hFconnC : ∀ t₁ ∈ compF (gComp V0 E0 u₀), ∀ t₂ ∈ compF (gComp V0 E0 u₀),
        gReach (compF (gComp V0 E0 u₀))
          ((compE (gComp V0 E0 u₀)).image (fun e => (compF (gComp V0 E0 u₀)).filter (fun t => e ⊆ t))) t₁ t₂ := by
      let C := gComp V0 E0 u₀
      let FC := compF C
      let EC := compE C
      let DC := EC.image (fun e => FC.filter (fun t => e ⊆ t))
      -- Helper 1: Any two triangles sharing an edge `e ∈ EC` are `DC`-reachable!
      have hshare_edge : ∀ t₁ ∈ FC, ∀ t₂ ∈ FC, ∀ e ∈ EC, e ⊆ t₁ → e ⊆ t₂ → gReach FC DC t₁ t₂ := by
        intro t₁ ht1 t₂ ht2 e he het1 het2
        by_cases hEq : t₁ = t₂
        · subst hEq; exact Relation.ReflTransGen.refl
        · have hde2 : (FC.filter (fun t => e ⊆ t)).card = 2 := hEdeg2C e he
          have hsub : ({t₁, t₂} : Finset (Finset (Fin 14))) ⊆ FC.filter (fun t => e ⊆ t) := by
            intro t ht; simp at ht; rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨ht1, het1⟩
            · exact Finset.mem_filter.mpr ⟨ht2, het2⟩
          have hdeEq : FC.filter (fun t => e ⊆ t) = {t₁, t₂} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hde2, Finset.card_pair hEq])).symm
          exact Relation.ReflTransGen.single ⟨ht1, ht2, hEq, hdeEq ▸ Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
      -- Helper 2: Any two triangles sharing a vertex `v ∈ C` are `DC`-reachable (since `linkOf v` is connected!)
      have hshare_vert : ∀ v ∈ C, ∀ t₁ ∈ FC, ∀ t₂ ∈ FC, v ∈ t₁ → v ∈ t₂ → gReach FC DC t₁ t₂ := by
        intro v hvC t₁ ht1 t₂ ht2 hvt1 hvt2
        have hvV : v ∈ V0 := hsubV hvC
        have hne_v := hV0_not_ij v hvV
        have hlv := even_simple_graph_le5 (linkOf v) (hlink_2 v) (hlink_even v hne_v.1 hne_v.2)
        have hlv_r := hV0_deg_range v hvV
        rw [← hlink_card v] at hlv_r
        have hlv_conn := (hlv.2.2 hlv_r.1 hlv_r.2).2.2.1
        let Wv := Finset.univ.filter (fun w : Fin 14 => 0 < ((linkOf v).filter (fun e => w ∈ e)).card)
        -- Pick `a ∈ t₁.erase v` and `b ∈ t₂.erase v`; walk from `a` to `b` in `(Wv, linkOf v)`!
        have ht1F : t₁ ∈ F0 := (Finset.mem_filter.mp ht1).1
        have ht2F : t₂ ∈ F0 := (Finset.mem_filter.mp ht2).1
        have ht1_3 : t₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht1F).1).2
        have ht2_3 : t₂.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht2F).1).2
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvt1, ht1_3]; omega : 0 < (t₁.erase v).card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvt2, ht2_3]; omega : 0 < (t₂.erase v).card)
        have haW : a ∈ Wv := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.card_pos.mpr
          ⟨t₁.erase v, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t₁, Finset.mem_filter.mpr ⟨ht1F, hvt1⟩, rfl⟩, ha⟩⟩⟩
        have hbW : b ∈ Wv := Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.card_pos.mpr
          ⟨t₂.erase v, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t₂, Finset.mem_filter.mpr ⟨ht2F, hvt2⟩, rfl⟩, hb⟩⟩⟩
        -- Every `w ∈ Wv` admits a triangle `triOf w ∈ FC` containing `{v, w}`, and along every link edge `{x, y} ∈ linkOf v`,
        -- `{v, x, y} ∈ FC` shares `{v, x}` with `triOf x` and `{v, y}` with `triOf y`!
        have hwalk : ∀ x y, gReach Wv (linkOf v) x y →
            ∀ tx ∈ FC, ∀ ty ∈ FC, v ∈ tx → x ∈ tx → x ≠ v → v ∈ ty → y ∈ ty → y ≠ v →
            gReach FC DC tx ty := by
          intro x y hpath
          induction hpath with
          | refl =>
            intro tx htx ty hty hvx hxx hxne hvy hxy _
            have hesub1 : ({v, x} : Finset (Fin 14)) ⊆ tx := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
            have hesub2 : ({v, x} : Finset (Fin 14)) ⊆ ty := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
            have heEC : ({v, x} : Finset (Fin 14)) ∈ EC :=
              hEclosed {v, x} (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ _, Finset.card_pair hxne.symm⟩, tx, (Finset.mem_filter.mp htx).1, hesub1⟩)
                ⟨v, hvC, Finset.mem_insert_self v {x}⟩
            exact hshare_edge tx htx ty hty {v, x} heEC hesub1 hesub2
          | @tail w z _ hwz ih =>
            intro tx htx tz htz hvx hxx hxne hvz hzz hzne
            rcases hwz with ⟨_, _, hwzne, hlink_mem⟩
            rcases Finset.mem_image.mp hlink_mem with ⟨tm, htm, htmEq⟩
            rcases Finset.mem_filter.mp htm with ⟨htmF, hvtm⟩
            have htmFC : tm ∈ FC := hFclosed tm htmF ⟨v, hvC, hvtm⟩
            have hw_er : w ∈ tm.erase v := htmEq.symm ▸ Finset.mem_insert_self w {z}
            have hz_er : z ∈ tm.erase v := htmEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
            have h1 := ih tx htx tm htmFC hvx hxx hxne hvtm (Finset.mem_of_mem_erase hw_er) (Finset.ne_of_mem_erase hw_er)
            have hesub1 : ({v, z} : Finset (Fin 14)) ⊆ tm := by
              intro r hr; simp at hr; rcases hr with rfl | rfl
              · exact hvtm
              · exact Finset.mem_of_mem_erase hz_er
            have hesub2 : ({v, z} : Finset (Fin 14)) ⊆ tz := by intro r hr; simp at hr; rcases hr with rfl | rfl <;> assumption
            have heEC : ({v, z} : Finset (Fin 14)) ∈ EC :=
              hEclosed {v, z} (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ _, Finset.card_pair hzne.symm⟩, tm, htmF, hesub1⟩)
                ⟨v, hvC, Finset.mem_insert_self v {z}⟩
            exact gReach_trans h1 (hshare_edge tm htmFC tz htz {v, z} heEC hesub1 hesub2)
        exact hwalk a b (hlv_conn a haW b hbW) t₁ ht1 t₂ ht2 hvt1
          (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) hvt2
          (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
      -- Now walk from a vertex `v₁ ∈ t₁` to a vertex `v₂ ∈ t₂` in `(C, EC)`!
      intro t₁ ht1 t₂ ht2
      have ht1_3 : t₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1).2
      have ht2_3 : t₂.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).1).2
      obtain ⟨v₁, hv1t1⟩ := Finset.card_pos.mp (by omega : 0 < t₁.card)
      obtain ⟨v₂, hv2t2⟩ := Finset.card_pos.mp (by omega : 0 < t₂.card)
      have hv1C : v₁ ∈ C := (Finset.mem_filter.mp ht1).2 hv1t1
      have hv2C : v₂ ∈ C := (Finset.mem_filter.mp ht2).2 hv2t2
      have hvpath := hVconnC v₁ hv1C v₂ hv2C
      have hwalkV : ∀ x y, gReach C EC x y → ∀ tx ∈ FC, ∀ ty ∈ FC, x ∈ tx → y ∈ ty → gReach FC DC tx ty := by
        intro x y hp
        induction hp with
        | refl => intro tx htx ty hty hxt hyt; exact hshare_vert x ((Finset.mem_filter.mp htx).2 hxt) tx htx ty hty hxt hyt
        | @tail a b _ hab ih =>
          intro tx htx tb htb hxt hbt
          rcases hab with ⟨haC, hbC, _, heEC⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp heEC).1).2 with ⟨tm, htmF, habtm⟩
          have htmFC : tm ∈ FC := hFclosed tm htmF ⟨a, haC, habtm (Finset.mem_insert_self a {b})⟩
          have h1 := ih tx htx tm htmFC hxt (habtm (Finset.mem_insert_self a {b}))
          have h2 := hshare_vert b hbC tm htmFC tb htb (habtm (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hbt
          exact gReach_trans h1 h2
      exact hwalkV v₁ v₂ hvpath t₁ ht1 t₂ ht2 hv1t1 hv2t2
    have hchi_le2 : compChi (gComp V0 E0 u₀) ≤ 2 :=
      closed_simplicial_2manifold_euler_le_two (gComp V0 E0 u₀) (compE (gComp V0 E0 u₀)) (compF (gComp V0 E0 u₀))
        hneC hFneC
        (fun e he => ⟨(hE0_valid e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩)
        (fun t ht => by
          rcases Finset.mem_filter.mp ht with ⟨htF, htC⟩
          refine ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2, htC, fun e he2 het => ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he2⟩, t, htF, het⟩, Finset.Subset.trans het htC⟩)
        hEdeg2C hVconnC hFconnC
    exact ⟨hneC, hsubV, hEclosed, hFclosed, h2E3F, hchi_ge1, hchi_le2⟩
  -- Step 11: Sums over components equal global `|V0|, |E0|, |F0|, χ(K0) = 3`!
  have hcomps_disj : (comps : Set (Finset (Fin 14))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨u₂, _, rfl⟩
    exact gComp_disjoint_of_not_reach (fun h => hne (gComp_eq_of_reach h))
  have hsum_V : ∑ C ∈ comps, C.card = V0.card := by
    change ∑ C ∈ comps, (id C).card = V0.card
    rw [← Finset.card_biUnion hcomps_disj]
    congr 1; ext v; simp only [Finset.mem_biUnion, comps, gComps, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨C, ⟨u, _, rfl⟩, hvC⟩; exact (Finset.mem_filter.mp hvC).1
    · intro hv; exact ⟨gComp V0 E0 v, ⟨v, hv, rfl⟩, mem_gComp_self hv⟩
  have hsum_E : ∑ C ∈ comps, (compE C).card = E0.card := by
    have hdisjE : (comps : Set (Finset (Fin 14))).PairwiseDisjoint compE := by
      intro C₁ hC₁ C₂ hC₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e he1 he2
      have hev := hE0_valid e (Finset.mem_filter.mp he1).1
      obtain ⟨v, _, _, rfl⟩ := Finset.card_eq_two.mp hev.1
      exact Finset.disjoint_left.mp (hcomps_disj hC₁ hC₂ hne)
        ((Finset.mem_filter.mp he1).2 (Finset.mem_insert_self v _))
        ((Finset.mem_filter.mp he2).2 (Finset.mem_insert_self v _))
    rw [← Finset.card_biUnion (t := compE) hdisjE]
    congr 1; ext e; simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨C, _, heC⟩; exact (Finset.mem_filter.mp heC).1
    · intro heE0
      obtain ⟨v, _, _, rfl⟩ := Finset.card_eq_two.mp (hE0_valid e heE0).1
      have hvV : v ∈ V0 := (hE0_valid _ heE0).2 (Finset.mem_insert_self v _)
      have hCm : gComp V0 E0 v ∈ comps := Finset.mem_image.mpr ⟨v, hvV, rfl⟩
      exact ⟨gComp V0 E0 v, hCm, (hcomp_prop _ hCm).2.2.1 _ heE0 ⟨v, mem_gComp_self hvV, Finset.mem_insert_self v _⟩⟩
  have hsum_F : ∑ C ∈ comps, (compF C).card = F0.card := by
    have hdisjF : (comps : Set (Finset (Fin 14))).PairwiseDisjoint compF := by
      intro C₁ hC₁ C₂ hC₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro t ht1 ht2
      have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1).2
      obtain ⟨v, hvt⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      exact Finset.disjoint_left.mp (hcomps_disj hC₁ hC₂ hne)
        ((Finset.mem_filter.mp ht1).2 hvt) ((Finset.mem_filter.mp ht2).2 hvt)
    rw [← Finset.card_biUnion (t := compF) hdisjF]
    congr 1; ext t; simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨C, _, htC⟩; exact (Finset.mem_filter.mp htC).1
    · intro htF
      have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htF).1).2
      obtain ⟨v, hvt⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      have hvV : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, htF, hvt⟩
      have hCm : gComp V0 E0 v ∈ comps := Finset.mem_image.mpr ⟨v, hvV, rfl⟩
      exact ⟨gComp V0 E0 v, hCm, (hcomp_prop _ hCm).2.2.2.1 t htF ⟨v, mem_gComp_self hvV, hvt⟩⟩
  have hsum_chi : ∑ C ∈ comps, compChi C = 3 := by
    have hV_z : (∑ C ∈ comps, (C.card : ℤ)) = (V0.card : ℤ) := by exact_mod_cast hsum_V
    have hE_z : (∑ C ∈ comps, ((compE C).card : ℤ)) = (E0.card : ℤ) := by exact_mod_cast hsum_E
    have hF_z : (∑ C ∈ comps, ((compF C).card : ℤ)) = (F0.card : ℤ) := by exact_mod_cast hsum_F
    simp only [compChi, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  -- Step 12: Every `compChi C = 1` component has `C.card = 6` and ALL vertices of degree 5 (so disjoint from `tstar`!)
  have hchi1_prop : ∀ C ∈ comps, compChi C = 1 → C.card = 6 ∧ Disjoint C tstar := by
    intro C hC hchi1
    have hp := hcomp_prop C hC
    have h2E3F := hp.2.2.2.2.1
    have hEC_eq : (compE C).card = 3 * (C.card - 1) := by
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr hp.1
      dsimp only [compChi] at hchi1; omega
    -- Simple graph upper bound: `2 * |E(C)| ≤ |C| * (|C| - 1)`!
    have hE_simple : 2 * (compE C).card ≤ C.card * (C.card - 1) := by
      have hsub : compE C ⊆ Finset.powersetCard 2 C := by
        intro e he; exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, (hE0_valid e (Finset.mem_filter.mp he).1).1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
      have hdiv : 2 ∣ C.card * (C.card - 1) := Nat.even_mul_pred_self C.card |>.two_dvd
      omega
    -- Max-degree 5 upper bound: `2 * |E(C)| = ∑_{v ∈ C} deg(v) ≤ 5 * |C|`!
    have hsum_degC : ∑ v ∈ C, (F0.filter (fun t => v ∈ t)).card = 2 * (compE C).card := by
      have h1 : ∀ v ∈ C, (F0.filter (fun t => v ∈ t)).card = ((compE C).filter (fun e => v ∈ e)).card := by
        intro v hvC; rw [← hE0_deg_eq v (hp.2.1 hvC)]
        congr 1; ext e; simp only [Finset.mem_filter]
        exact ⟨fun ⟨heE0, hve⟩ => ⟨hp.2.2.1 e heE0 ⟨v, hvC, hve⟩, hve⟩, fun ⟨heC, hve⟩ => ⟨(Finset.mem_filter.mp heC).1, hve⟩⟩
      rw [Finset.sum_congr rfl h1]
      have ha : ∀ v ∈ C, ((compE C).filter (fun e => v ∈ e)).card = ∑ e ∈ compE C, if v ∈ e then 1 else 0 :=
        fun _ _ => by rw [Finset.card_filter]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      have h2e : ∀ e ∈ compE C, (∑ v ∈ C, if v ∈ e then 1 else 0) = 2 := by
        intro e he; rw [← Finset.card_filter]
        rw [show C.filter (fun v => v ∈ e) = e by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hve => ⟨(Finset.mem_filter.mp he).2 hve, hve⟩⟩]
        exact (hE0_valid e (Finset.mem_filter.mp he).1).1
      rw [Finset.sum_congr rfl h2e, Finset.sum_const, smul_eq_mul]; ring
    have h2Ele5 : 2 * (compE C).card ≤ 5 * C.card := by
      rw [← hsum_degC]
      calc ∑ v ∈ C, (F0.filter (fun t => v ∈ t)).card ≤ ∑ _v ∈ C, 5 :=
            Finset.sum_le_sum (fun v hv => (hV0_deg_range v (hp.2.1 hv)).2)
        _ = 5 * C.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    have hC6 : C.card = 6 := by
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr hp.1
      have h3C_le : 3 * C.card ≤ 2 * (compE C).card := by
        rw [← hsum_degC]
        calc 3 * C.card = ∑ _v ∈ C, 3 := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ v ∈ C, (F0.filter (fun t => v ∈ t)).card :=
                Finset.sum_le_sum (fun v hv => (hV0_deg_range v (hp.2.1 hv)).1)
      have hCge2 : 2 ≤ C.card := by omega
      have hge6 : 6 ≤ C.card := by
        have : 6 * (C.card - 1) ≤ C.card * (C.card - 1) := by omega
        by_contra hlt; push Not at hlt
        interval_cases hcv : C.card <;> simp [hcv] at this
      omega
    refine ⟨hC6, ?_⟩
    rw [Finset.disjoint_left]; intro v hvC hvts
    have hdv3 := (hd_ts v hvts).1
    have hrest : ∑ w ∈ C.erase v, (F0.filter (fun t => w ∈ t)).card ≤ 5 * 5 := by
      calc ∑ w ∈ C.erase v, (F0.filter (fun t => w ∈ t)).card ≤ ∑ _w ∈ C.erase v, 5 :=
            Finset.sum_le_sum (fun w hw => (hV0_deg_range w (hp.2.1 (Finset.mem_of_mem_erase hw))).2)
        _ = 5 * (C.erase v).card := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ = 5 * 5 := by rw [Finset.card_erase_of_mem hvC, hC6]
    have htot := Finset.add_sum_erase C (fun w => (F0.filter (fun t => w ∈ t)).card) hvC
    omega
  -- Step 13: `∑ compChi = 3`, `compChi ∈ {1, 2}`, `|V0| ≤ 12` forces EXACTLY ONE `χ=1` component (`size 6`)
  -- and EXACTLY ONE `χ=2` component `C₂` (`size ≤ 6`) containing ALL THREE vertices of `tstar`!
  have hex_chi2 : ∃ C₂ ∈ comps, compChi C₂ = 2 ∧ C₂.card ≤ 6 ∧ tstar ⊆ C₂ := by
    have hnot_all1 : ∃ C₂ ∈ comps, compChi C₂ = 2 := by
      by_contra hall1; push Not at hall1
      have hall_eq1 : ∀ C ∈ comps, compChi C = 1 := by
        intro C hC; have hp := hcomp_prop C hC; have hne := hall1 C hC; omega
      have hcard3 : comps.card = 3 := by
        rw [Finset.sum_congr rfl hall_eq1, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_chi; omega
      have hV18 : V0.card = 18 := by
        rw [← hsum_V, Finset.sum_congr rfl (fun C hC => (hchi1_prop C hC (hall_eq1 C hC)).1),
            Finset.sum_const, smul_eq_mul, hcard3]
      omega
    obtain ⟨C₂, hC₂, hchi2⟩ := hnot_all1
    -- Sum of `compChi` over `comps.erase C₂` is `1`, so there is a unique `C₁ ∈ comps.erase C₂` with `compChi C₁ = 1`!
    have hrest_sum : ∑ C ∈ comps.erase C₂, compChi C = 1 := by
      have := Finset.add_sum_erase comps compChi hC₂; linarith
    have hne_er : (comps.erase C₂).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hrest_sum; omega
    obtain ⟨C₁, hC₁er⟩ := hne_er
    have hC₁ : C₁ ∈ comps := Finset.mem_of_mem_erase hC₁er
    have hchi1_ge : 1 ≤ compChi C₁ := (hcomp_prop C₁ hC₁).2.2.2.2.2.1
    have hchi1_le : compChi C₁ ≤ 1 := by
      have := Finset.single_le_sum (f := compChi) (fun C hC => by
        have := (hcomp_prop C (Finset.mem_of_mem_erase hC)).2.2.2.2.2.1; omega) hC₁er
      omega
    have hchi1 : compChi C₁ = 1 := by omega
    have hC1_6 : C₁.card = 6 := (hchi1_prop C₁ hC₁ hchi1).1
    have hC2_le6 : C₂.card ≤ 6 := by
      have hpair_le : C₁.card + C₂.card ≤ V0.card := by
        have hsub : ({C₁, C₂} : Finset (Finset (Fin 14))) ⊆ comps := by
          intro Z hZ; simp at hZ; rcases hZ with rfl | rfl <;> assumption
        have hsum_le : ∑ Z ∈ ({C₁, C₂} : Finset (Finset (Fin 14))), Z.card ≤ ∑ Z ∈ comps, Z.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Finset.ne_of_mem_erase hC₁er), hsum_V] at hsum_le; exact hsum_le
      omega
    have hrest_eq : comps = {C₁, C₂} := by
      ext C; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hCm
        by_cases h2 : C = C₂
        · exact Or.inr h2
        · left
          by_contra h1
          have hsub : ({C₁, C} : Finset (Finset (Fin 14))) ⊆ comps.erase C₂ := by
            intro Z hZ; simp at hZ; rcases hZ with rfl | rfl
            · exact hC₁er
            · exact Finset.mem_erase.mpr ⟨h2, hCm⟩
          have hsum_ge : ∑ Z ∈ ({C₁, C} : Finset (Finset (Fin 14))), compChi Z ≤
              ∑ Z ∈ comps.erase C₂, compChi Z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Z hZ _ => by
              have := (hcomp_prop Z (Finset.mem_of_mem_erase hZ)).2.2.2.2.2.1; omega)
          rw [Finset.sum_pair (Ne.symm h1), hrest_sum] at hsum_ge
          have := (hcomp_prop C hCm).2.2.2.2.2.1; omega
      · rintro (rfl | rfl) <;> assumption
    have hts_sub_C2 : tstar ⊆ C₂ := by
      intro v hvts
      have hvV : v ∈ V0 := hts_sub_V0 hvts
      have hv_comp : gComp V0 E0 v ∈ comps := Finset.mem_image.mpr ⟨v, hvV, rfl⟩
      rw [hrest_eq, Finset.mem_insert, Finset.mem_singleton] at hv_comp
      rcases hv_comp with hEq1 | hEq2
      · exfalso
        have hvC1 : v ∈ C₁ := hEq1 ▸ mem_gComp_self hvV
        exact Finset.disjoint_left.mp (hchi1_prop C₁ hC₁ hchi1).2 hvC1 hvts
      · exact hEq2 ▸ mem_gComp_self hvV
    exact ⟨C₂, hC₂, hchi2, hC2_le6, hts_sub_C2⟩
  -- Step 14: Elementary refutation of `C₂` (`compChi C₂ = 2`, `|C₂| ≤ 6`, `tstar ⊆ C₂`) for `|C₂| ∈ {3, 4, 5, 6}`!
  obtain ⟨C₂, hC₂, hchi2, hC2_le6, hts_C2⟩ := hex_chi2
  have hp2 := hcomp_prop C₂ hC₂
  have h2E3F2 := hp2.2.2.2.1
  have hEC2_eq : (compE C₂).card = 3 * C₂.card - 6 := by
    have hge3 : 3 ≤ C₂.card := by have := Finset.card_le_card hts_C2; omega
    dsimp only [compChi] at hchi2; omega
  -- Degree sum in `C₂`: `∑_{v ∈ C₂} deg(v) = 2 * |E(C₂)| = 6 * |C₂| - 12`!
  have hdegC2_eq : ∀ v ∈ C₂, ((compE C₂).filter (fun e => v ∈ e)).card = (F0.filter (fun t => v ∈ t)).card := by
    intro v hvC; rw [← hE0_deg_eq v (hp2.2.1 hvC)]
    congr 1; ext e; simp only [Finset.mem_filter]
    exact ⟨fun ⟨heC, hve⟩ => ⟨(Finset.mem_filter.mp heC).1, hve⟩, fun ⟨heE0, hve⟩ => ⟨hp2.2.2.1 e heE0 ⟨v, hvC, hve⟩, hve⟩⟩
  have hsum_degC2 : ∑ v ∈ C₂, (F0.filter (fun t => v ∈ t)).card = 2 * (compE C₂).card := by
    rw [← Finset.sum_congr rfl hdegC2_eq]
    have ha : ∀ v ∈ C₂, ((compE C₂).filter (fun e => v ∈ e)).card = ∑ e ∈ compE C₂, if v ∈ e then 1 else 0 :=
      fun _ _ => by rw [Finset.card_filter]
    rw [Finset.sum_congr rfl ha, Finset.sum_comm]
    have h2e : ∀ e ∈ compE C₂, (∑ v ∈ C₂, if v ∈ e then 1 else 0) = 2 := by
      intro e he; rw [← Finset.card_filter]
      rw [show C₂.filter (fun v => v ∈ e) = e by
        ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hve => ⟨(Finset.mem_filter.mp he).2 hve, hve⟩⟩]
      exact (hE0_valid e (Finset.mem_filter.mp he).1).1
    rw [Finset.sum_congr rfl h2e, Finset.sum_const, smul_eq_mul]; ring
  -- Simple-graph degree bound inside `C₂`: `deg(v) + 1 ≤ C₂.card`!
  have hdeg_lt_C2 : ∀ v ∈ C₂, (F0.filter (fun t => v ∈ t)).card + 1 ≤ C₂.card := by
    intro v hvC
    rw [← hdegC2_eq v hvC]
    have hsub : ((compE C₂).filter (fun e => v ∈ e)).image (fun e => e.erase v) ⊆
        (C₂.erase v).image (fun w => ({w} : Finset (Fin 14))) := by
      intro S hS; rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heC, hve⟩
      obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hve, (hE0_valid e (Finset.mem_filter.mp heC).1).1])
      have hw_er : w ∈ e.erase v := hwEq ▸ Finset.mem_singleton_self w
      exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
        ⟨Finset.ne_of_mem_erase hw_er, (Finset.mem_filter.mp heC).2 (Finset.mem_of_mem_erase hw_er)⟩, hwEq.symm⟩
    have hinj : Set.InjOn (fun e : Finset (Fin 14) => e.erase v) ((compE C₂).filter (fun e => v ∈ e)) := by
      intro e₁ he₁ e₂ he₂ hEq
      dsimp only at hEq
      rw [← Finset.insert_erase (Finset.mem_filter.mp he₁).2, ← Finset.insert_erase (Finset.mem_filter.mp he₂).2, hEq]
    have hle : ((compE C₂).filter (fun e => v ∈ e)).card ≤ (C₂.erase v).card := by
      calc _ = (((compE C₂).filter (fun e => v ∈ e)).image (fun e => e.erase v)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((C₂.erase v).image (fun w => ({w} : Finset (Fin 14)))).card := Finset.card_le_card hsub
        _ ≤ (C₂.erase v).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem hvC] at hle
    have hpos : 1 ≤ C₂.card := Finset.card_pos.mpr hp2.1; omega
  -- Split `∑_{v ∈ C₂} deg(v) = 9 + ∑_{w ∈ C₂ \ tstar} deg(w)`!
  have hsum_split : 9 + ∑ w ∈ C₂ \ tstar, (F0.filter (fun t => w ∈ t)).card = 2 * (compE C₂).card := by
    have hun : tstar ∪ (C₂ \ tstar) = C₂ := Finset.union_sdiff_of_subset hts_C2
    have hdisj : Disjoint tstar (C₂ \ tstar) := Finset.disjoint_sdiff
    have h9 : ∑ v ∈ tstar, (F0.filter (fun t => v ∈ t)).card = 9 := by
      rw [Finset.sum_congr rfl (fun v hv => (hd_ts v hv).1), Finset.sum_const, smul_eq_mul, htstar_card]
    calc 9 + ∑ w ∈ C₂ \ tstar, (F0.filter (fun t => w ∈ t)).card
        = ∑ v ∈ tstar, (F0.filter (fun t => v ∈ t)).card + ∑ w ∈ C₂ \ tstar, (F0.filter (fun t => w ∈ t)).card := by rw [h9]
      _ = ∑ v ∈ tstar ∪ (C₂ \ tstar), (F0.filter (fun t => v ∈ t)).card := (Finset.sum_union hdisj).symm
      _ = ∑ v ∈ C₂, (F0.filter (fun t => v ∈ t)).card := by rw [hun]
      _ = 2 * (compE C₂).card := hsum_degC2
  -- Every `w ∈ C₂ \ tstar` has `deg(w) ∈ {4, 5}`!
  have hdeg_rem_ge4 : ∀ w ∈ C₂ \ tstar, 4 ≤ (F0.filter (fun t => w ∈ t)).card := by
    intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwC, hwnts⟩
    have hwV := hp2.2.1 hwC; have hne := hV0_not_ij w hwV
    have hpos := (hV0_deg_range w hwV).1
    by_cases hwQ : w ∈ Q
    · rw [(hd_nots w hne.1 hne.2 hwnts).1 hwQ]; omega
    · rcases (hd_nots w hne.1 hne.2 hwnts).2 hwQ with h0' | h4' <;> omega
  -- Case split on `C₂.card ∈ {3, 4, 5, 6}`!
  have hC2_ge4 : 4 ≤ C₂.card := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < tstar.card)
    have := hdeg_lt_C2 v (hts_C2 hv); rw [(hd_ts v hv).1] at this; omega
  have hrem_card : (C₂ \ tstar).card = C₂.card - 3 := by
    rw [Finset.card_sdiff_of_subset hts_C2, htstar_card]
  interval_cases hcv : C₂.card
  · -- `|C₂| = 4`: `∑_{w ∈ C₂ \ tstar} deg(w) = 3`, contradicting `deg(w) ≥ 4`!
    have h1 : (C₂ \ tstar).card = 1 := by omega
    obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp h1
    rw [hwEq, Finset.sum_singleton] at hsum_split
    have := hdeg_rem_ge4 w (hwEq ▸ Finset.mem_singleton_self w); omega
  · -- `|C₂| = 5`: `∑_{w ∈ C₂ \ tstar} deg(w) = 9`, contradicting `deg(w) ≤ 4` for both!
    have hle8 : ∑ w ∈ C₂ \ tstar, (F0.filter (fun t => w ∈ t)).card ≤ 4 * (C₂ \ tstar).card := by
      calc _ ≤ ∑ _w ∈ C₂ \ tstar, 4 := Finset.sum_le_sum (fun w hw => by
            have := hdeg_lt_C2 w (Finset.mem_sdiff.mp hw).1; omega)
        _ = 4 * (C₂ \ tstar).card := by rw [Finset.sum_const, smul_eq_mul]; ring
    omega
  · -- `|C₂| = 6`: `|C₂ \ tstar| = 3`, `∑_{w ∈ C₂ \ tstar} deg(w) = 15` ⇒ EVERY `w ∈ C₂ \ tstar` has `deg(w) = 5`!
    have hrem3 : (C₂ \ tstar).card = 3 := by omega
    have hrem_deg5 : ∀ w ∈ C₂ \ tstar, (F0.filter (fun t => w ∈ t)).card = 5 := by
      intro w hw
      have hle : (F0.filter (fun t => w ∈ t)).card ≤ 5 := (hV0_deg_range w (hp2.2.1 (Finset.mem_sdiff.mp hw).1)).2
      have hrest : ∑ z ∈ (C₂ \ tstar).erase w, (F0.filter (fun t => z ∈ t)).card ≤ 5 * 2 := by
        calc _ ≤ ∑ _z ∈ (C₂ \ tstar).erase w, 5 :=
              Finset.sum_le_sum (fun z hz => (hV0_deg_range z (hp2.2.1 (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).1)).2)
          _ = 5 * ((C₂ \ tstar).erase w).card := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ = 5 * 2 := by rw [Finset.card_erase_of_mem hw, hrem3]
      have htot := Finset.add_sum_erase (C₂ \ tstar) (fun z => (F0.filter (fun t => z ∈ t)).card) hw
      omega
    -- Every `w ∈ C₂ \ tstar` has `deg_{C₂}(w) = 5 = |C₂ \ {w}|`, so `w` is adjacent to ALL 5 other vertices of `C₂`!
    have hrem_adj_all : ∀ w ∈ C₂ \ tstar, ∀ u ∈ C₂, u ≠ w → ({w, u} : Finset (Fin 14)) ∈ compE C₂ := by
      intro w hw u hu huw
      have hwC : w ∈ C₂ := (Finset.mem_sdiff.mp hw).1
      have hdw5 : ((compE C₂).filter (fun e => w ∈ e)).card = 5 := by rw [hdegC2_eq w hwC, hrem_deg5 w hw]
      have hnb : ((compE C₂).filter (fun e => w ∈ e)).image (fun e => e.erase w) =
          (C₂.erase w).image (fun z => ({z} : Finset (Fin 14))) := by
        apply Finset.eq_of_subset_of_card_le
        · intro S hS; rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
          rcases Finset.mem_filter.mp he with ⟨heC, hwe⟩
          obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hwe, (hE0_valid e (Finset.mem_filter.mp heC).1).1])
          have hz_er : z ∈ e.erase w := hzEq ▸ Finset.mem_singleton_self z
          exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
            ⟨Finset.ne_of_mem_erase hz_er, (Finset.mem_filter.mp heC).2 (Finset.mem_of_mem_erase hz_er)⟩, hzEq.symm⟩
        · have hinj1 : Set.InjOn (fun e : Finset (Fin 14) => e.erase w) ((compE C₂).filter (fun e => w ∈ e)) := by
            intro e₁ he₁ e₂ he₂ hEq
            dsimp only at hEq
            rw [← Finset.insert_erase (Finset.mem_filter.mp he₁).2, ← Finset.insert_erase (Finset.mem_filter.mp he₂).2, hEq]
          have hinj2 : Set.InjOn (fun z : Fin 14 => ({z} : Finset (Fin 14))) (C₂.erase w) :=
            fun a _ b _ h => Finset.singleton_injective h
          rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2, Finset.card_erase_of_mem hwC, hcv, hdw5]
      have humem : ({u} : Finset (Fin 14)) ∈ ((compE C₂).filter (fun e => w ∈ e)).image (fun e => e.erase w) := by
        rw [hnb]; exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, rfl⟩
      rcases Finset.mem_image.mp humem with ⟨e, he, heEq⟩
      rcases Finset.mem_filter.mp he with ⟨heC, hwe⟩
      have : e = {w, u} := by rw [← Finset.insert_erase hwe, heEq]
      exact this ▸ heC
    -- Pick two distinct vertices `w₁, w₂ ∈ C₂ \ tstar`!
    obtain ⟨w₁, hw1⟩ := Finset.card_pos.mp (by omega : 0 < (C₂ \ tstar).card)
    obtain ⟨w₂, hw2_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw1, hrem3]; omega : 0 < ((C₂ \ tstar).erase w₁).card)
    have hw2 : w₂ ∈ C₂ \ tstar := Finset.mem_of_mem_erase hw2_er
    have hw12 : w₁ ≠ w₂ := (Finset.ne_of_mem_erase hw2_er).symm
    -- For EVERY `u ∈ tstar`, the active link vertices of `u` in `linkOf u` contain `w₁, w₂` (in fact = `C₂ \ tstar`!),
    -- and since `(linkOf u).card = 3`, `{w₁, w₂} ∈ linkOf u`, i.e., `{u, w₁, w₂} ∈ F0`!!
    have htri_all : ∀ u ∈ tstar, ({u, w₁, w₂} : Finset (Fin 14)) ∈ F0 := by
      intro u hu
      have huV : u ∈ V0 := hts_sub_V0 hu
      have hne_u := hV0_not_ij u huV
      have hlu := even_simple_graph_le5 (linkOf u) (hlink_2 u) (hlink_even u hne_u.1 hne_u.2)
      have hlu3 : (linkOf u).card = 3 := by rw [hlink_card u, (hd_ts u hu).1]
      have hK3 := (hlu.2.2 (by omega) (by omega)).2.2.2 hlu3
      have hw_act : ∀ w ∈ C₂ \ tstar, 0 < ((linkOf u).filter (fun e => w ∈ e)).card := by
        intro w hw
        have huw : u ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hu)
        have heC : ({w, u} : Finset (Fin 14)) ∈ compE C₂ := hrem_adj_all w hw u (hts_C2 hu) huw
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp heC).1).2 with ⟨t, htF, hsub⟩
        have hut : u ∈ t := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        have hwt : w ∈ t := hsub (Finset.mem_insert_self w {u})
        exact Finset.card_pos.mpr ⟨t.erase u, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hut⟩, rfl⟩,
           Finset.mem_erase.mpr ⟨huw.symm, hwt⟩⟩⟩
      have hmemL : ({w₁, w₂} : Finset (Fin 14)) ∈ linkOf u :=
        hK3 w₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw_act w₁ hw1⟩)
            w₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hw_act w₂ hw2⟩) hw12
      rcases Finset.mem_image.mp hmemL with ⟨t, ht, htEq⟩
      rcases Finset.mem_filter.mp ht with ⟨htF, hut⟩
      have : t = {u, w₁, w₂} := by rw [← Finset.insert_erase hut, htEq]
      exact this ▸ htF
    -- That gives 3 DISTINCT triangles in `F0` containing `{w₁, w₂}`, contradicting `hE0_deg2` (`= 2`)!!
    have he12_E0 : ({w₁, w₂} : Finset (Fin 14)) ∈ E0 :=
      (Finset.mem_filter.mp (hrem_adj_all w₁ hw1 w₂ (Finset.mem_sdiff.mp hw2).1 hw12.symm)).1
    have hdeg2_w12 := hE0_deg2 {w₁, w₂} he12_E0
    have h3_le : 3 ≤ (F0.filter (fun t => ({w₁, w₂} : Finset (Fin 14)) ⊆ t)).card := by
      have hsub : tstar.image (fun u => ({u, w₁, w₂} : Finset (Fin 14))) ⊆
          F0.filter (fun t => ({w₁, w₂} : Finset (Fin 14)) ⊆ t) := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        exact Finset.mem_filter.mpr ⟨htri_all u hu, by intro z hz; simp at hz ⊢; tauto⟩
      have hinj : Set.InjOn (fun u : Fin 14 => ({u, w₁, w₂} : Finset (Fin 14))) tstar := by
        intro u₁ hu1 u₂ hu2 hEq
        dsimp only at hEq
        have hm : u₁ ∈ ({u₂, w₁, w₂} : Finset (Fin 14)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rfl
        · exact absurd hu1 (Finset.mem_sdiff.mp hw1).2
        · exact absurd hu1 (Finset.mem_sdiff.mp hw2).2
      calc 3 = tstar.card := htstar_card.symm
        _ = (tstar.image (fun u => ({u, w₁, w₂} : Finset (Fin 14)))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega

end LinkAndPos2

/-! ### Part 3: Sharpened Branch B (`S_2 = 90`) & Unconditional `S_2 = 91` (`N_0 = 0`) Bounds -/

/-- Exact double-coverage upper bound for `2` distinct 5-subsets (or `≤ 5`-subsets) of `Fin 14`:
two distinct subsets of size `≤ 5` share at most `4` elements, hence at most `6` unordered pairs! -/
private lemma two_distinct_le5_common_pairs_le_6 (A B : Finset (Fin 14))
    (hA : A.card ≤ 5) (hB : B.card ≤ 5) (hAB : A ≠ B) :
    (Finset.powersetCard 2 (A ∩ B)).card ≤ 6 := by
  have hinter : (A ∩ B).card ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h5 : (A ∩ B).card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B)); omega
    have hEqA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hEqB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hAB (hEqA.symm.trans hEqB)
  rw [Finset.card_powersetCard]
  have := Nat.choose_le_choose 2 hinter
  norm_num at this; exact this

/-- Exact double-coverage upper bound for `3` subsets `A, B, C ⊆ I` of sizes `≤ 5` whose sum
of cardinalities is `≤ 13`, and such that if any two have size `5` they are distinct:
at most `9` unordered pairs lie in at least `2` of `{A, B, C}`! -/
private lemma three_le5_sum_le13_double_pairs_le_9 (A B C : Finset (Fin 14))
    (hA : A.card ≤ 5) (hB : B.card ≤ 5) (hC : C.card ≤ 5)
    (hsum : A.card + B.card + C.card ≤ 13)
    (hdistAB : A.card = 5 → B.card = 5 → A ≠ B)
    (hdistAC : A.card = 5 → C.card = 5 → A ≠ C)
    (hdistBC : B.card = 5 → C.card = 5 → B ≠ C) :
    ((Finset.powersetCard 2 (A ∩ B)) ∪ (Finset.powersetCard 2 (A ∩ C)) ∪
      (Finset.powersetCard 2 (B ∩ C))).card ≤ 9 := by
  classical
  -- Express cardinality via inclusion-exclusion in Venn region sizes!
  let n7 := (A ∩ B ∩ C).card
  let n3 := ((A ∩ B) \ C).card
  let n5 := ((A ∩ C) \ B).card
  let n6 := ((B ∩ C) \ A).card
  have hAB : (A ∩ B).card = n7 + n3 := by
    have h := Finset.card_sdiff_add_card_inter (A ∩ B) C; dsimp only [n7, n3]; omega
  have hAC : (A ∩ C).card = n7 + n5 := by
    have h := Finset.card_sdiff_add_card_inter (A ∩ C) B
    have hc : (A ∩ C) ∩ B = A ∩ B ∩ C := by ext x; simp; tauto
    rw [hc] at h; dsimp only [n7, n5]; omega
  have hBC : (B ∩ C).card = n7 + n6 := by
    have h := Finset.card_sdiff_add_card_inter (B ∩ C) A
    have hc : (B ∩ C) ∩ A = A ∩ B ∩ C := by ext x; simp; tauto
    rw [hc] at h; dsimp only [n7, n6]; omega
  -- Sum of sizes: `|A| ≥ n7 + n3 + n5`, `|B| ≥ n7 + n3 + n6`, `|C| ≥ n7 + n5 + n6`!
  have hA_ge : n7 + n3 + n5 ≤ A.card := by
    have hsub : (A ∩ B ∩ C) ∪ ((A ∩ B) \ C) ∪ ((A ∩ C) \ B) ⊆ A := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx; tauto
    have hd1 : Disjoint (A ∩ B ∩ C) ((A ∩ B) \ C) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint ((A ∩ B ∩ C) ∪ ((A ∩ B) \ C)) ((A ∩ C) \ B) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hnb : x ∉ B := (Finset.mem_sdiff.mp h2).2
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1; tauto
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle; exact hle
  have hB_ge : n7 + n3 + n6 ≤ B.card := by
    have hsub : (A ∩ B ∩ C) ∪ ((A ∩ B) \ C) ∪ ((B ∩ C) \ A) ⊆ B := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx; tauto
    have hd1 : Disjoint (A ∩ B ∩ C) ((A ∩ B) \ C) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint ((A ∩ B ∩ C) ∪ ((A ∩ B) \ C)) ((B ∩ C) \ A) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hna : x ∉ A := (Finset.mem_sdiff.mp h2).2
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1; tauto
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle; exact hle
  have hC_ge : n7 + n5 + n6 ≤ C.card := by
    have hsub : (A ∩ B ∩ C) ∪ ((A ∩ C) \ B) ∪ ((B ∩ C) \ A) ⊆ C := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx; tauto
    have hd1 : Disjoint (A ∩ B ∩ C) ((A ∩ C) \ B) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
    have hd2 : Disjoint ((A ∩ B ∩ C) ∪ ((A ∩ C) \ B)) ((B ∩ C) \ A) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hna : x ∉ A := (Finset.mem_sdiff.mp h2).2
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1; tauto
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle; exact hle
  -- Note: `(A ∩ B).card ≤ 4` (if both 5, distinct; else one ≤ 4)! Similarly for `(A ∩ C)` and `(B ∩ C)`!
  have hAB4 : n7 + n3 ≤ 4 := by
    rw [← hAB]; by_contra hgt; push Not at hgt
    have h5 : (A ∩ B).card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B)); omega
    have hA5 : A.card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B)); omega
    have hB5 : B.card = 5 := by have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B)); omega
    exact hdistAB hA5 hB5 ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have hAC4 : n7 + n5 ≤ 4 := by
    rw [← hAC]; by_contra hgt; push Not at hgt
    have h5 : (A ∩ C).card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := C)); omega
    have hA5 : A.card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := C)); omega
    have hC5 : C.card = 5 := by have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := C)); omega
    exact hdistAC hA5 hC5 ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have hBC4 : n7 + n6 ≤ 4 := by
    rw [← hBC]; by_contra hgt; push Not at hgt
    have h5 : (B ∩ C).card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := C)); omega
    have hB5 : B.card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := C)); omega
    have hC5 : C.card = 5 := by have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := C)); omega
    exact hdistBC hB5 hC5 ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  -- Inclusion-exclusion upper bound on the union of the 3 powersetCard-2 sets:
  -- `|P1 ∪ P2 ∪ P3| = |P1| + |P2| - |P1 ∩ P2| + |P3| - |(P1 ∪ P2) ∩ P3|`
  -- And `P1 ∩ P2 = powersetCard 2 (A ∩ B ∩ C)`, while `powersetCard 2 (A ∩ B ∩ C) ⊆ (P1 ∪ P2) ∩ P3`!
  let P1 := Finset.powersetCard 2 (A ∩ B)
  let P2 := Finset.powersetCard 2 (A ∩ C)
  let P3 := Finset.powersetCard 2 (B ∩ C)
  let P0 := Finset.powersetCard 2 (A ∩ B ∩ C)
  have hP0_12 : P0 ⊆ P1 ∩ P2 := by
    intro e he; rcases Finset.mem_powersetCard.mp he with ⟨hsub, h2⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hsub Finset.inter_subset_left, h2⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hsub (by intro x hx; simp at hx ⊢; tauto), h2⟩⟩
  have hP0_123 : P0 ⊆ (P1 ∪ P2) ∩ P3 := by
    intro e he; rcases Finset.mem_powersetCard.mp he with ⟨hsub, h2⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left P2 (Finset.mem_powersetCard.mpr
      ⟨Finset.Subset.trans hsub Finset.inter_subset_left, h2⟩),
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hsub (by intro x hx; simp at hx ⊢; tauto), h2⟩⟩
  have hu1 := Finset.card_union_add_card_inter P1 P2
  have hu2 := Finset.card_union_add_card_inter (P1 ∪ P2) P3
  have hc12 : P0.card ≤ (P1 ∩ P2).card := Finset.card_le_card hP0_12
  have hc123 : P0.card ≤ ((P1 ∪ P2) ∩ P3).card := Finset.card_le_card hP0_123
  have hbound : (P1 ∪ P2 ∪ P3).card + 2 * P0.card ≤ P1.card + P2.card + P3.card := by omega
  simp only [P0, P1, P2, P3, Finset.card_powersetCard, hAB, hAC, hBC] at hbound
  -- Now pure finite-arithmetic check on `n7, n3, n5, n6 ≤ 4` with `3*n7 + 2*(n3 + n5 + n6) ≤ 13`!
  have h32 : 3 * n7 + 2 * (n3 + n5 + n6) ≤ 13 := by omega
  have hchoose_le : Nat.choose (n7 + n3) 2 + Nat.choose (n7 + n5) 2 + Nat.choose (n7 + n6) 2 ≤
      9 + 2 * Nat.choose n7 2 := by
    have hall : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5, ∀ c ∈ Finset.range 5, ∀ d ∈ Finset.range 5,
        a + b ≤ 4 → a + c ≤ 4 → a + d ≤ 4 → 3 * a + 2 * (b + c + d) ≤ 13 →
        Nat.choose (a + b) 2 + Nat.choose (a + c) 2 + Nat.choose (a + d) 2 ≤ 9 + 2 * Nat.choose a 2 := by decide
    exact hall n7 (Finset.mem_range.mpr (by omega)) n3 (Finset.mem_range.mpr (by omega))
      n5 (Finset.mem_range.mpr (by omega)) n6 (Finset.mem_range.mpr (by omega)) hAB4 hAC4 hBC4 h32
  change (P1 ∪ P2 ∪ P3).card ≤ 9
  have hbound' : (P1 ∪ P2 ∪ P3).card + 2 * Nat.choose n7 2 ≤
      Nat.choose (n7 + n3) 2 + Nat.choose (n7 + n5) 2 + Nat.choose (n7 + n6) 2 := hbound
  omega

private lemma three_distinct_5_double_pairs_le_12 (A B C : Finset (Fin 14))
    (hA5 : A.card = 5) (hB5 : B.card = 5) (hC5 : C.card = 5)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ((Finset.powersetCard 2 (A ∩ B)) ∪ (Finset.powersetCard 2 (A ∩ C)) ∪
      (Finset.powersetCard 2 (B ∩ C))).card ≤ 12 := by
  let n7 := (A ∩ B ∩ C).card; let n3 := ((A ∩ B) \ C).card
  let n5 := ((A ∩ C) \ B).card; let n6 := ((B ∩ C) \ A).card
  have hABc : (A ∩ B).card = n7 + n3 := by have := Finset.card_sdiff_add_card_inter (A ∩ B) C; dsimp only [n7, n3]; omega
  have hACc : (A ∩ C).card = n7 + n5 := by
    have h := Finset.card_sdiff_add_card_inter (A ∩ C) B
    have hc : (A ∩ C) ∩ B = A ∩ B ∩ C := by ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩⟩
    rw [hc] at h; dsimp only [n7, n5]; omega
  have hBCc : (B ∩ C).card = n7 + n6 := by
    have h := Finset.card_sdiff_add_card_inter (B ∩ C) A
    have hc : (B ∩ C) ∩ A = A ∩ B ∩ C := by ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨⟨b, c⟩, a⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨b, c⟩, a⟩⟩
    rw [hc] at h; dsimp only [n7, n6]; omega
  have hAB4 : n7 + n3 ≤ 4 := by
    rw [← hABc]; by_contra hgt; push Not at hgt
    have : (A ∩ B).card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B)); omega
    exact hAB ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have hAC4 : n7 + n5 ≤ 4 := by
    rw [← hACc]; by_contra hgt; push Not at hgt
    have : (A ∩ C).card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := C)); omega
    exact hAC ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have hBC4 : n7 + n6 ≤ 4 := by
    rw [← hBCc]; by_contra hgt; push Not at hgt
    have : (B ∩ C).card = 5 := by have := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := C)); omega
    exact hBC ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have hA_le5 : n7 + n3 + n5 ≤ 5 := by
    have hsub : (A ∩ B ∩ C) ∪ ((A ∩ B) \ C) ∪ ((A ∩ C) \ B) ⊆ A := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_union.mp h1 with h11 | h12
        · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h11).1).1
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h12).1).1
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
    have hd1 : Disjoint (A ∩ B ∩ C) ((A ∩ B) \ C) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint ((A ∩ B ∩ C) ∪ ((A ∩ B) \ C)) ((A ∩ C) \ B) := by
      rw [Finset.disjoint_left]; intro x h1 h2; have hnb := (Finset.mem_sdiff.mp h2).2
      rcases Finset.mem_union.mp h1 with h11 | h12
      · exact hnb (Finset.mem_inter.mp (Finset.mem_inter.mp h11).1).2
      · exact hnb (Finset.mem_inter.mp (Finset.mem_sdiff.mp h12).1).2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hA5] at this; exact this
  have hB_le5 : n7 + n3 + n6 ≤ 5 := by
    have hsub : (A ∩ B ∩ C) ∪ ((A ∩ B) \ C) ∪ ((B ∩ C) \ A) ⊆ B := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_union.mp h1 with h11 | h12
        · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h11).1).2
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h12).1).2
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
    have hd1 : Disjoint (A ∩ B ∩ C) ((A ∩ B) \ C) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint ((A ∩ B ∩ C) ∪ ((A ∩ B) \ C)) ((B ∩ C) \ A) := by
      rw [Finset.disjoint_left]; intro x h1 h2; have hna := (Finset.mem_sdiff.mp h2).2
      rcases Finset.mem_union.mp h1 with h11 | h12
      · exact hna (Finset.mem_inter.mp (Finset.mem_inter.mp h11).1).1
      · exact hna (Finset.mem_inter.mp (Finset.mem_sdiff.mp h12).1).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hB5] at this; exact this
  have hC_le5 : n7 + n5 + n6 ≤ 5 := by
    have hsub : (A ∩ B ∩ C) ∪ ((A ∩ C) \ B) ∪ ((B ∩ C) \ A) ⊆ C := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_union.mp h1 with h11 | h12
        · exact (Finset.mem_inter.mp h11).2
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h12).1).2
      · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
    have hd1 : Disjoint (A ∩ B ∩ C) ((A ∩ C) \ B) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
    have hd2 : Disjoint ((A ∩ B ∩ C) ∪ ((A ∩ C) \ B)) ((B ∩ C) \ A) := by
      rw [Finset.disjoint_left]; intro x h1 h2; have hna := (Finset.mem_sdiff.mp h2).2
      rcases Finset.mem_union.mp h1 with h11 | h12
      · exact hna (Finset.mem_inter.mp (Finset.mem_inter.mp h11).1).1
      · exact hna (Finset.mem_inter.mp (Finset.mem_sdiff.mp h12).1).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hC5] at this; exact this
  let Pa := Finset.powersetCard 2 (A ∩ B); let Pb := Finset.powersetCard 2 (A ∩ C)
  let Pc := Finset.powersetCard 2 (B ∩ C); let P0 := Finset.powersetCard 2 (A ∩ B ∩ C)
  have hu1 := Finset.card_union_add_card_inter Pa Pb
  have hu2 := Finset.card_union_add_card_inter (Pa ∪ Pb) Pc
  have hsub_AC : A ∩ B ∩ C ⊆ A ∩ C := fun x hx =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1, (Finset.mem_inter.mp hx).2⟩
  have hsub_BC : A ∩ B ∩ C ⊆ B ∩ C := fun x hx =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp hx).2⟩
  have hc1 : P0.card ≤ (Pa ∩ Pb).card := Finset.card_le_card (fun e he => by
    rcases Finset.mem_powersetCard.mp he with ⟨hs, h2⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hs Finset.inter_subset_left, h2⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hs hsub_AC, h2⟩⟩)
  have hc2 : P0.card ≤ ((Pa ∪ Pb) ∩ Pc).card := Finset.card_le_card (fun e he => by
    rcases Finset.mem_powersetCard.mp he with ⟨hs, h2⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left Pb (Finset.mem_powersetCard.mpr
      ⟨Finset.Subset.trans hs Finset.inter_subset_left, h2⟩),
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hs hsub_BC, h2⟩⟩)
  have hb : (Pa ∪ Pb ∪ Pc).card + 2 * P0.card ≤ Pa.card + Pb.card + Pc.card := by omega
  simp only [P0, Pa, Pb, Pc, Finset.card_powersetCard, hABc, hACc, hBCc] at hb
  have h12 : Nat.choose (n7 + n3) 2 + Nat.choose (n7 + n5) 2 + Nat.choose (n7 + n6) 2 ≤
      12 + 2 * Nat.choose n7 2 := by
    have hall : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5, ∀ c ∈ Finset.range 5, ∀ d ∈ Finset.range 5,
        a + b ≤ 4 → a + c ≤ 4 → a + d ≤ 4 → a + b + c ≤ 5 → a + b + d ≤ 5 → a + c + d ≤ 5 →
        Nat.choose (a + b) 2 + Nat.choose (a + c) 2 + Nat.choose (a + d) 2 ≤ 12 + 2 * Nat.choose a 2 := by decide
    exact hall n7 (Finset.mem_range.mpr (by omega)) n3 (Finset.mem_range.mpr (by omega))
      n5 (Finset.mem_range.mpr (by omega)) n6 (Finset.mem_range.mpr (by omega))
      hAB4 hAC4 hBC4 hA_le5 hB_le5 hC_le5
  have hb' : (Pa ∪ Pb ∪ Pc).card + 2 * Nat.choose n7 2 ≤
      Nat.choose (n7 + n3) 2 + Nat.choose (n7 + n5) 2 + Nat.choose (n7 + n6) 2 := hb
  change (Pa ∪ Pb ∪ Pc).card ≤ 12
  omega

set_option maxHeartbeats 1600000 in
/-- **Sharpened Branch B (`S_2 = 90`) Anomaly-Count Theorem (`M4`)**:
For any normalized, origin-sensitive, pointwise self-dual degree-`≤ 5` Boolean function
`f : {0,1}^14 → {0,1}` with `S_2(f) = 90` in Branch B (no intersecting isolated clean pairs):
Let `anom := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)`,
`p := (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card`,
`q := (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card`,
`n_3 := (anom.filter (fun T => T.card = 3)).card`,
`n_1 := (anom.filter (fun T => T.card = 1)).card`,
and `c5odd := (Finset.powersetCard 5 Finset.univ |>.filter (fun T => Odd (zCoeff f T))).card`.
Then:
1. **Unconditional (`M4`)**:
   - `p + q + n_3 + n_1 = 8`,
   - `5 * p + 7 * n_3 + 10 * n_1 ≤ 20`,
   - and if `n_1 = 0 ∧ n_3 = 1`, exact double-coverage of `(+2)` blocks forces `p ≤ 1 ∧ 6 ≤ q`.
2. **Conditional under explicit Full Anomaly Coverage (`∀ v : Fin 14, ∃ T ∈ anom, v ∈ T`)**:
   - **`p + n_3 ≤ 2 ∧ 6 ≤ q ∧ 114 ≤ c5odd`** (sharpening `p + n_3 ≤ 3, q ≥ 5, c5odd ≥ 110`). -/
theorem s2_eq_90_branchB_anomaly_count_bounds_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      layerTrueCard f 2 = 90 →
      (¬ ∃ i j k : Fin 14, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          defectDeg f i = 0 ∧ defectDeg f j = 0 ∧ defectDeg f k = 0 ∧
          pairSlack f i j = 0 ∧ pairSlack f i k = 0) →
      let anom := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
      let p := (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card
      let q := (anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)).card
      let n3 := (anom.filter (fun T => T.card = 3)).card
      let n1 := (anom.filter (fun T => T.card = 1)).card
      let c5odd := ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => Odd (zCoeff f T))).card
      (p + q + n3 + n1 = 8 ∧
       5 * p + 7 * n3 + 10 * n1 ≤ 20 ∧
       (n1 = 0 → n3 = 1 → p ≤ 1 ∧ 6 ≤ q)) ∧
      ((∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
        p + n3 ≤ 2 ∧ 6 ≤ q ∧ 114 ≤ c5odd) := by
  classical
  intro f hdeg h0 h1 hsd hs2 hnoA
  have hB := s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies_proof f hdeg h0 h1 hsd hs2
  rcases hB with hA | hBrB
  · rcases hA with ⟨i, j, k, hi, hj, hk, h1', h2', h3', h4', h5'⟩
    exact absurd ⟨i, j, k, h1', h2', h3', (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
      (Finset.mem_filter.mp hk).2, h4', h5'⟩ hnoA
  rcases hBrB with ⟨hcard8, hall_r2, _, h2n1n3, hFAC_impl⟩
  dsimp only
  set anom := subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)
  set P2 := anom.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)
  set Qm1 := anom.filter (fun T => T.card = 5 ∧ zCoeff f T = -1)
  set N3 := anom.filter (fun T => T.card = 3)
  set N1 := anom.filter (fun T => T.card = 1)
  set I : Finset (Fin 14) := Finset.univ.filter (fun v : Fin 14 => defectDeg f v = 0)
  set D : Finset (Fin 14) := Finset.univ.filter (fun v : Fin 14 => defectDeg f v ≠ 0)
  have hI12 : I.card = 12 := by
    -- From `layerTrueCard f 2 = 90`: `2 * (91 - 90) = 2` defect-degree sum, so `D.card = 2`, `I.card = 12`!
    have hord : ∑ v : Fin 14, defectDeg f v = 2 := by
      have htot : (∑ v : Fin 14, defectDeg f v) + 2 * (layerTrueCard f 2 : ℤ) = 182 := by
        -- Each ordered pair `(a, b)` with `a ≠ b` has `f(e_a+e_b) = false` or `true`; total = `14 * 13 = 182`!
        have h182 : (∑ a : Fin 14, ∑ b ∈ Finset.univ.erase a, (1 : ℤ)) = 182 := by decide
        have hsplit : (∑ a : Fin 14, ∑ b ∈ Finset.univ.erase a, (1 : ℤ)) =
            (∑ a : Fin 14, defectDeg f a) +
            (∑ a : Fin 14, ∑ b ∈ Finset.univ.erase a,
              if f (fun r => decide (r = a ∨ r = b)) = true then (1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a _
          unfold defectDeg; rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro b _; cases f (fun r => decide (r = a ∨ r = b)) <;> norm_num
        have h2s2 : (∑ a : Fin 14, ∑ b ∈ Finset.univ.erase a,
              if f (fun r => decide (r = a ∨ r = b)) = true then (1 : ℤ) else 0) = 2 * (layerTrueCard f 2 : ℤ) := by
          -- Biject ordered pairs with `2` copies of `layerTrueCard f 2`!
          let L2 := Finset.univ.filter (fun x : Fin 14 → Bool =>
            (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)
          let OP := Finset.univ.filter (fun p : Fin 14 × Fin 14 =>
            p.1 ≠ p.2 ∧ f (fun r => decide (r = p.1 ∨ r = p.2)) = true)
          have hlhs : (∑ a : Fin 14, ∑ b ∈ Finset.univ.erase a,
                if f (fun r => decide (r = a ∨ r = b)) = true then (1 : ℤ) else 0) = (OP.card : ℤ) := by
            have h1' : (OP.card : ℤ) = ∑ p : Fin 14 × Fin 14,
                if p.1 ≠ p.2 ∧ f (fun r => decide (r = p.1 ∨ r = p.2)) = true then (1 : ℤ) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [h1', Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro a _
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase a))]
            · apply Finset.sum_congr rfl; intro b hb
              dsimp only
              have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
              by_cases hfa : f (fun r => decide (r = a ∨ r = b)) = true <;> simp [hfa, hne]
            · intro b _ hb; simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hb
              subst hb; simp
          have hop_eq : OP.card = 2 * L2.card := by
            rw [Finset.card_eq_sum_ones,
              ← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 14 × Fin 14 => fun r => decide (r = p.1 ∨ r = p.2)) (t := L2)]
            · have h2 : ∀ x ∈ L2, ∑ _ ∈ OP.filter (fun p => (fun r => decide (r = p.1 ∨ r = p.2)) = x), 1 = 2 := by
                intro x hx; simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hx.1
                have hfib : OP.filter (fun p => (fun r => decide (r = p.1 ∨ r = p.2)) = x) = {(u, v), (v, u)} := by
                  ext ⟨a, b⟩; simp only [OP, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
                  constructor
                  · rintro ⟨⟨hab, _⟩, hfEq⟩
                    have ha : a = u ∨ a = v := by
                      have : a ∈ ({u, v} : Finset (Fin 14)) := by rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hfEq]; simp⟩
                      simpa using this
                    have hb : b = u ∨ b = v := by
                      have : b ∈ ({u, v} : Finset (Fin 14)) := by rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hfEq]; simp⟩
                      simpa using this
                    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                    · exact absurd rfl hab
                    · exact Or.inl ⟨rfl, rfl⟩
                    · exact Or.inr ⟨rfl, rfl⟩
                    · exact absurd rfl hab
                  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · have hfx : (fun r => decide (r = a ∨ r = b)) = x := by
                        funext r; have : r ∈ ({a, b} : Finset (Fin 14)) ↔ x r = true := by rw [← hset]; simp
                        simp only [Finset.mem_insert, Finset.mem_singleton] at this; cases hxr : x r <;> simp_all
                      exact ⟨⟨huv, hfx.symm ▸ hx.2⟩, hfx⟩
                    · have hfx : (fun r => decide (r = a ∨ r = b)) = x := by
                        funext r; have : r ∈ ({b, a} : Finset (Fin 14)) ↔ x r = true := by rw [← hset]; simp
                        simp only [Finset.mem_insert, Finset.mem_singleton] at this
                        have hcomm : (r = a ∨ r = b) ↔ x r = true := by rw [or_comm]; exact this
                        cases hxr : x r <;> simp_all
                      exact ⟨⟨huv.symm, hfx.symm ▸ hx.2⟩, hfx⟩
                rw [hfib, Finset.sum_pair (by intro h; exact huv (Prod.mk.inj h).1)]
              rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; ring
            · intro ⟨a, b⟩ hp; simp only [OP, L2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              have hs : Finset.univ.filter (fun r : Fin 14 => decide (r = a ∨ r = b) = true) = {a, b} := by ext r; simp
              rw [hs, Finset.card_pair hp.1]; exact ⟨rfl, hp.2⟩
          rw [hlhs, hop_eq]; push_cast; rfl
        linarith
      rw [hs2] at htot; norm_num at htot; omega
    -- Every `v ∈ D` has `defectDeg f v ≥ 1`, and since `defectDeg` is a sum over an undirected edge, if `defectDeg f a ≥ 1`
    -- there is `b ≠ a` with `defectDeg f b ≥ 1`, so `D.card ≥ 2`, while `∑_{v ∈ D} defectDeg f v = 2` forces `D.card = 2`!
    have hD_le2 : D.card ≤ 2 := by
      have hge : (D.card : ℤ) ≤ ∑ v ∈ D, defectDeg f v := by
        calc (D.card : ℤ) = ∑ _v ∈ D, (1 : ℤ) := by simp
          _ ≤ ∑ v ∈ D, defectDeg f v := Finset.sum_le_sum (fun v hv => by
            have hne := (Finset.mem_filter.mp hv).2
            have hnn : 0 ≤ defectDeg f v := Finset.sum_nonneg (fun _ _ => by split_ifs <;> omega)
            omega)
      have hDeq : ∑ v ∈ D, defectDeg f v = ∑ v : Fin 14, defectDeg f v := by
        apply Finset.sum_subset (Finset.subset_univ D)
        intro v _ hvD; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hvD; exact hvD
      omega
    have hD_ge2 : 2 ≤ D.card := by
      have hex : ∃ a : Fin 14, defectDeg f a ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ v : Fin 14, defectDeg f v = 0 := Finset.sum_eq_zero (fun v _ => hall v)
        omega
      obtain ⟨a, ha⟩ := hex
      have hex_b : ∃ b ∈ Finset.univ.erase a, f (fun r => decide (r = a ∨ r = b)) = false := by
        by_contra hnb; push Not at hnb
        apply ha; unfold defectDeg
        apply Finset.sum_eq_zero; intro b hb; rw [if_neg (hnb b hb)]
      obtain ⟨b, hb_er, hfab⟩ := hex_b
      have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
      have hb_def : defectDeg f b ≠ 0 := by
        have hge1 : (1 : ℤ) ≤ defectDeg f b := by
          unfold defectDeg
          have hle := Finset.single_le_sum
            (f := fun m => if f (fun r => decide (r = b ∨ r = m)) = false then (1 : ℤ) else 0)
            (fun _ _ => by split_ifs <;> omega) (Finset.mem_erase.mpr ⟨hba.symm, Finset.mem_univ a⟩)
          have hsym : (fun r : Fin 14 => decide (r = b ∨ r = a)) = fun r => decide (r = a ∨ r = b) := by
            funext r; simp [or_comm]
          rw [hsym, hfab] at hle; simpa using hle
        omega
      have hsub : ({a, b} : Finset (Fin 14)) ⊆ D := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hba.symm] at this
    have hID : I.card + D.card = 14 := by
      have hdisj : Disjoint I D := by
        rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hun : I ∪ D = Finset.univ := by
        ext v; simp only [I, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em (defectDeg f v = 0)
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    omega
  have hD2 : D.card = 2 := by
    have hdisj : Disjoint I D := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : I ∪ D = Finset.univ := by
      ext v; simp only [I, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (defectDeg f v = 0)
    have : I.card + D.card = 14 := by rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    omega
  -- Partition `anom` into `P2 ⊔ Qm1 ⊔ N3 ⊔ N1`!
  have hanom_class : ∀ T ∈ anom, (T.card = 5 ∧ (zCoeff f T = 2 ∨ zCoeff f T = -1)) ∨ T.card = 3 ∨ T.card = 1 := by
    intro T hT
    have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    have hr2 : coeffSlack f T = 2 := hall_r2 T hT
    have hz_ev : Even T.card → zCoeff f T = 0 := fun hev => zCoeff_eq_zero_of_self_dual_even f hdeg hsd hT5 hev
    interval_cases hc : T.card
    · unfold coeffSlack at hr2; simp [hc] at hr2
    · exact Or.inr (Or.inr rfl)
    · unfold coeffSlack at hr2; simp [hc, hz_ev ⟨1, by omega⟩] at hr2
    · exact Or.inr (Or.inl rfl)
    · unfold coeffSlack at hr2; simp [hc, hz_ev ⟨2, by omega⟩] at hr2
    · left; refine ⟨rfl, ?_⟩
      unfold coeffSlack at hr2; simp only [hc] at hr2
      change zCoeff f T * (zCoeff f T - 1) = 2 at hr2
      have hfac : (zCoeff f T - 2) * (zCoeff f T + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have hpart_card : P2.card + Qm1.card + N3.card + N1.card = 8 := by
    have hu : P2 ∪ Qm1 ∪ N3 ∪ N1 = anom := by
      ext T; simp only [P2, Qm1, N3, N1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hT; rcases hanom_class T hT with ⟨h5, h2 | hm1⟩ | h3 | h1
        · exact Or.inl (Or.inl (Or.inl ⟨hT, h5, h2⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hT, h5, hm1⟩))
        · exact Or.inl (Or.inr ⟨hT, h3⟩)
        · exact Or.inr ⟨hT, h1⟩
    have hd1 : Disjoint P2 Qm1 := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [P2, Qm1, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (P2 ∪ Qm1) N3 := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [P2, Qm1, N3, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h5, _⟩ | ⟨_, h5, _⟩ <;> omega
    have hd3 : Disjoint (P2 ∪ Qm1 ∪ N3) N1 := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [P2, Qm1, N3, N1, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with (⟨_, h5, _⟩ | ⟨_, h5, _⟩) | ⟨_, h3⟩ <;> omega
    rw [← hcard8, ← hu, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
  -- Isolated pairs `IP := powersetCard 2 I` (`|IP| = 66`), and clean isolated pairs `CP` form a matching (`|CP| ≤ 6`),
  -- so covered isolated pairs `CovIP := IP \ CP` satisfy `CovIP.card ≥ 60`!
  let IP : Finset (Finset (Fin 14)) := Finset.powersetCard 2 I
  let CovIP : Finset (Finset (Fin 14)) := IP.filter (fun e => ∃ T ∈ anom, e ⊆ T)
  have hCov60 : 60 ≤ CovIP.card := by
    let CP := IP.filter (fun e => ¬ ∃ T ∈ anom, e ⊆ T)
    have hCP_le6 : CP.card ≤ 6 := by
      -- Every vertex `v ∈ I` lies in at most `1` clean pair of `CP` (otherwise intersecting clean pairs contradict `hnoA`!)
      have hdeg1 : ∀ v ∈ I, (CP.filter (fun e => v ∈ e)).card ≤ 1 := by
        intro v hvI
        by_contra hgt; push Not at hgt
        obtain ⟨e₁, he1, e₂, he2, he12⟩ := Finset.one_lt_card.mp hgt
        rcases Finset.mem_filter.mp he1 with ⟨he1CP, hve1⟩
        rcases Finset.mem_filter.mp he2 with ⟨he2CP, hve2⟩
        rcases Finset.mem_filter.mp he1CP with ⟨he1IP, hnc1⟩
        rcases Finset.mem_filter.mp he2CP with ⟨he2IP, hnc2⟩
        obtain ⟨w₁, hw1Eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hve1, (Finset.mem_powersetCard.mp he1IP).2])
        obtain ⟨w₂, hw2Eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hve2, (Finset.mem_powersetCard.mp he2IP).2])
        have hw1_er : w₁ ∈ e₁.erase v := hw1Eq ▸ Finset.mem_singleton_self w₁
        have hw2_er : w₂ ∈ e₂.erase v := hw2Eq ▸ Finset.mem_singleton_self w₂
        have he1_eq : e₁ = {v, w₁} := by rw [← Finset.insert_erase hve1, hw1Eq]
        have he2_eq : e₂ = {v, w₂} := by rw [← Finset.insert_erase hve2, hw2Eq]
        have hw12 : w₁ ≠ w₂ := fun h => he12 (by rw [he1_eq, he2_eq, h])
        have hw1I : w₁ ∈ I := (Finset.mem_powersetCard.mp he1IP).1 (Finset.mem_of_mem_erase hw1_er)
        have hw2I : w₂ ∈ I := (Finset.mem_powersetCard.mp he2IP).1 (Finset.mem_of_mem_erase hw2_er)
        have hps0 : ∀ w : Fin 14, (¬ ∃ T ∈ anom, ({v, w} : Finset (Fin 14)) ⊆ T) → pairSlack f v w = 0 := by
          intro w hnc; unfold pairSlack
          apply Finset.sum_eq_zero; intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hT5, hvT, hwT⟩
          by_contra hcs; apply hnc
          exact ⟨T, Finset.mem_filter.mpr ⟨hT5, hcs⟩, by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
        exact hnoA ⟨v, w₁, w₂, (Finset.ne_of_mem_erase hw1_er).symm, (Finset.ne_of_mem_erase hw2_er).symm, hw12,
          (Finset.mem_filter.mp hvI).2, (Finset.mem_filter.mp hw1I).2, (Finset.mem_filter.mp hw2I).2,
          hps0 w₁ (he1_eq ▸ hnc1), hps0 w₂ (he2_eq ▸ hnc2)⟩
      have h2CP : 2 * CP.card ≤ I.card := by
        have hsum : ∑ v ∈ I, (CP.filter (fun e => v ∈ e)).card = 2 * CP.card := by
          have ha : ∀ v ∈ I, (CP.filter (fun e => v ∈ e)).card = ∑ e ∈ CP, if v ∈ e then 1 else 0 := fun _ _ => by rw [Finset.card_filter]
          rw [Finset.sum_congr rfl ha, Finset.sum_comm]
          have h2e : ∀ e ∈ CP, (∑ v ∈ I, if v ∈ e then 1 else 0) = 2 := by
            intro e he; rw [← Finset.card_filter]
            have heIP := (Finset.mem_filter.mp he).1
            rw [show I.filter (fun v => v ∈ e) = e by
              ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hve => ⟨(Finset.mem_powersetCard.mp heIP).1 hve, hve⟩⟩]
            exact (Finset.mem_powersetCard.mp heIP).2
          rw [Finset.sum_congr rfl h2e, Finset.sum_const, smul_eq_mul]; ring
        rw [← hsum]
        calc _ ≤ ∑ _v ∈ I, 1 := Finset.sum_le_sum hdeg1
          _ = I.card := by simp
      omega
    have h66 : IP.card = 66 := by rw [Finset.card_powersetCard, hI12]; decide
    have hsplit : CovIP.card + CP.card = IP.card := by
      have hdisj : Disjoint CovIP CP := by
        rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hun : CovIP ∪ CP = IP := by
        ext e; simp only [CovIP, CP, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun he => (em _).imp (And.intro he) (And.intro he)⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    omega
  -- Key consequence of `isolated_r2_pair_no_deg5_pos2_anomaly_proof`:
  -- Every `e ∈ CovIP` is EITHER covered by `Qm1 ∪ N3` OR covered by AT LEAST TWO distinct blocks of `P2`!
  have hcov_dich : ∀ e ∈ CovIP,
      (∃ T ∈ Qm1 ∪ N3, e ⊆ T) ∨ 2 ≤ (P2.filter (fun T => e ⊆ T)).card := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heIP, T₀, hT₀, heT₀⟩
    by_cases hnon : ∃ T ∈ Qm1 ∪ N3, e ⊆ T
    · exact Or.inl hnon
    · right
      push Not at hnon
      -- Every `T ∈ anom` with `e ⊆ T` must lie in `P2` (since `e.card = 2` excludes `N1`)!
      have hall_P2 : anom.filter (fun T => e ⊆ T) = P2.filter (fun T => e ⊆ T) := by
        ext T; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hT, heT⟩
          rcases hanom_class T hT with ⟨h5, h2 | hm1⟩ | h3 | h1
          · exact ⟨Finset.mem_filter.mpr ⟨hT, h5, h2⟩, heT⟩
          · exact absurd heT (hnon T (Finset.mem_union_left N3 (Finset.mem_filter.mpr ⟨hT, h5, hm1⟩)))
          · exact absurd heT (hnon T (Finset.mem_union_right Qm1 (Finset.mem_filter.mpr ⟨hT, h3⟩)))
          · have := Finset.card_le_card heT; rw [(Finset.mem_powersetCard.mp heIP).2, h1] at this; omega
        · rintro ⟨hTP2, heT⟩; exact ⟨(Finset.mem_filter.mp hTP2).1, heT⟩
      have hpos : 1 ≤ (P2.filter (fun T => e ⊆ T)).card := by
        rw [← hall_P2]; exact Finset.card_pos.mpr ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, heT₀⟩⟩
      by_contra hlt; push Not at hlt
      have h1c : (P2.filter (fun T => e ⊆ T)).card = 1 := by omega
      obtain ⟨Tstar, hTsEq⟩ := Finset.card_eq_one.mp h1c
      have hTsP2 : Tstar ∈ P2 := (Finset.mem_filter.mp (hTsEq ▸ Finset.mem_singleton_self Tstar)).1
      have heTs : e ⊆ Tstar := (Finset.mem_filter.mp (hTsEq ▸ Finset.mem_singleton_self Tstar)).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp heIP).2
      have haI : a ∈ I := (Finset.mem_powersetCard.mp heIP).1 (Finset.mem_insert_self a {b})
      have hbI : b ∈ I := (Finset.mem_powersetCard.mp heIP).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      -- Compute `pairSlack f a b = 2`: ONLY `Tstar` has nonzero `coeffSlack` containing `{a, b}`!
      have hps2 : pairSlack f a b = 2 := by
        unfold pairSlack
        rw [Finset.sum_eq_single Tstar]
        · exact hall_r2 Tstar (Finset.mem_filter.mp hTsP2).1
        · intro T hT hTne
          rcases Finset.mem_filter.mp hT with ⟨hT5, haT, hbT⟩
          by_contra hcs
          have hTm : T ∈ P2.filter (fun U => ({a, b} : Finset (Fin 14)) ⊆ U) := by
            rw [← hall_P2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT5, hcs⟩,
              by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
          rw [hTsEq, Finset.mem_singleton] at hTm; exact hTne hTm
        · intro hnot; exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hTsP2).1).1,
            heTs (Finset.mem_insert_self a {b}), heTs (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
      exact isolated_r2_pair_no_deg5_pos2_anomaly_proof f hdeg h0 h1 hsd hab
        (Finset.mem_filter.mp haI).2 (Finset.mem_filter.mp hbI).2 hps2
        Tstar (Finset.mem_filter.mp hTsP2).2.1 (heTs (Finset.mem_insert_self a {b}))
        (heTs (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) (Finset.mem_filter.mp hTsP2).2.2
  -- Helper: weighted double-counting proves `5*p + 7*n3 + 10*n1 ≤ 20`!
  have h5p7n3 : 5 * P2.card + 7 * N3.card + 10 * N1.card ≤ 20 := by
    -- Assign weight `2` to `Qm1 ∪ N3` and weight `1` to `P2`: every `e ∈ CovIP` gets weight `≥ 2`!
    have h2cov : 2 * CovIP.card ≤
        2 * (∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card) +
        2 * (∑ T ∈ N3, (Finset.powersetCard 2 (T ∩ I)).card) +
        ∑ T ∈ P2, (Finset.powersetCard 2 (T ∩ I)).card := by
      have hlhs : 2 * CovIP.card ≤ ∑ e ∈ CovIP,
          (2 * ((Qm1 ∪ N3).filter (fun T => e ⊆ T)).card + (P2.filter (fun T => e ⊆ T)).card) := by
        calc 2 * CovIP.card = ∑ _e ∈ CovIP, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum (fun e he => by
            rcases hcov_dich e he with ⟨T, hT, heT⟩ | hge2
            · have : 1 ≤ ((Qm1 ∪ N3).filter (fun U => e ⊆ U)).card :=
                Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, heT⟩⟩
              omega
            · omega)
      have hswap : ∀ S : Finset (Finset (Fin 14)),
          ∑ e ∈ CovIP, (S.filter (fun T => e ⊆ T)).card ≤ ∑ T ∈ S, (Finset.powersetCard 2 (T ∩ I)).card := by
        intro S
        have h1 : ∀ e ∈ CovIP, (S.filter (fun T => e ⊆ T)).card = ∑ T ∈ S, if e ⊆ T then 1 else 0 :=
          fun _ _ => by rw [Finset.card_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_le_sum; intro T _
        rw [← Finset.card_filter]
        apply Finset.card_le_card; intro e he
        rcases Finset.mem_filter.mp he with ⟨heCov, heT⟩
        have heIP := (Finset.mem_filter.mp heCov).1
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_inter heT (Finset.mem_powersetCard.mp heIP).1,
          (Finset.mem_powersetCard.mp heIP).2⟩
      have hdQN : Disjoint Qm1 N3 := by
        rw [Finset.disjoint_left]; intro T h1 h2; simp [Qm1, N3] at h1 h2; omega
      have hQN_split : ∀ e ∈ CovIP, ((Qm1 ∪ N3).filter (fun T => e ⊆ T)).card =
          (Qm1.filter (fun T => e ⊆ T)).card + (N3.filter (fun T => e ⊆ T)).card := by
        intro e _; rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdQN)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_congr rfl hQN_split, Finset.sum_add_distrib] at hlhs
      have hQ := hswap Qm1; have hN := hswap N3; have hP := hswap P2; omega
    have hQ10 : ∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card ≤ 10 * Qm1.card := by
      have h52 : Nat.choose 5 2 = 10 := by decide
      calc _ ≤ ∑ _T ∈ Qm1, 10 := Finset.sum_le_sum (fun T hT => by
            rw [Finset.card_powersetCard]
            have hle : (T ∩ I).card ≤ 5 := le_trans (Finset.card_le_card Finset.inter_subset_left)
              (le_of_eq (Finset.mem_filter.mp hT).2.1)
            have := Nat.choose_le_choose 2 hle; rwa [h52] at this)
        _ = 10 * Qm1.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    have hN3 : ∑ T ∈ N3, (Finset.powersetCard 2 (T ∩ I)).card ≤ 3 * N3.card := by
      have h32 : Nat.choose 3 2 = 3 := by decide
      calc _ ≤ ∑ _T ∈ N3, 3 := Finset.sum_le_sum (fun T hT => by
            rw [Finset.card_powersetCard]
            have hle : (T ∩ I).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left)
              (le_of_eq (Finset.mem_filter.mp hT).2)
            have := Nat.choose_le_choose 2 hle; rwa [h32] at this)
        _ = 3 * N3.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    have hP10 : ∑ T ∈ P2, (Finset.powersetCard 2 (T ∩ I)).card ≤ 10 * P2.card := by
      have h52 : Nat.choose 5 2 = 10 := by decide
      calc _ ≤ ∑ _T ∈ P2, 10 := Finset.sum_le_sum (fun T hT => by
            rw [Finset.card_powersetCard]
            have hle : (T ∩ I).card ≤ 5 := le_trans (Finset.card_le_card Finset.inter_subset_left)
              (le_of_eq (Finset.mem_filter.mp hT).2.1)
            have := Nat.choose_le_choose 2 hle; rwa [h52] at this)
        _ = 10 * P2.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    omega
  -- Helper: Split `CovIP` into `CovNon` (covered by `Qm1 ∪ N3`) and `CovOnlyP2` (covered by ≥ 2 blocks of `P2`)!
  let CovNon := CovIP.filter (fun e => ∃ T ∈ Qm1 ∪ N3, e ⊆ T)
  let CovOnlyP2 := CovIP.filter (fun e => ¬ ∃ T ∈ Qm1 ∪ N3, e ⊆ T)
  have hCov_split : CovNon.card + CovOnlyP2.card = CovIP.card := by
    have hd : Disjoint CovNon CovOnlyP2 := by
      rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : CovNon ∪ CovOnlyP2 = CovIP := by
      ext e; simp only [CovNon, CovOnlyP2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun he => (em _).imp (And.intro he) (And.intro he)⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hCovNon_le : CovNon.card ≤
      (∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card) +
      (∑ T ∈ N3, (Finset.powersetCard 2 (T ∩ I)).card) := by
    have hsub : CovNon ⊆ (Qm1 ∪ N3).biUnion (fun T => Finset.powersetCard 2 (T ∩ I)) := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨heCov, T, hT, heT⟩
      have heIP := (Finset.mem_filter.mp heCov).1
      exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_inter heT (Finset.mem_powersetCard.mp heIP).1, (Finset.mem_powersetCard.mp heIP).2⟩⟩
    have hdQN : Disjoint Qm1 N3 := by rw [Finset.disjoint_left]; intro T h1 h2; simp [Qm1, N3] at h1 h2; omega
    calc CovNon.card ≤ ((Qm1 ∪ N3).biUnion (fun T => Finset.powersetCard 2 (T ∩ I))).card := Finset.card_le_card hsub
      _ ≤ ∑ T ∈ Qm1 ∪ N3, (Finset.powersetCard 2 (T ∩ I)).card := Finset.card_biUnion_le
      _ = _ := Finset.sum_union hdQN
  -- Unconditional sharpening when `n1 = 0 ∧ n3 = 1`: `p ≤ 1 ∧ 6 ≤ q`!
  have hn3_sharp : N1.card = 0 → N3.card = 1 → P2.card ≤ 1 ∧ 6 ≤ Qm1.card := by
    intro hn10 hn31
    have hp_le2 : P2.card ≤ 2 := by omega
    by_contra hbad
    have hp2 : P2.card = 2 := by omega
    have hq5 : Qm1.card = 5 := by omega
    obtain ⟨A, B, hAB, hP2eq⟩ := Finset.card_eq_two.mp hp2
    have hAP2 : A ∈ P2 := hP2eq ▸ Finset.mem_insert_self A {B}
    have hBP2 : B ∈ P2 := hP2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    -- Every `e ∈ CovOnlyP2` lies in `≥ 2` blocks of `P2 = {A, B}`, hence `e ⊆ A ∩ B`!
    have hsubAB : CovOnlyP2 ⊆ Finset.powersetCard 2 (A ∩ B) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heCov, hnc⟩
      have hge2 : 2 ≤ (P2.filter (fun T => e ⊆ T)).card := (hcov_dich e heCov).resolve_left hnc
      have hsub : P2.filter (fun T => e ⊆ T) ⊆ {A, B} := by rw [← hP2eq]; exact Finset.filter_subset _ _
      have hEq : P2.filter (fun T => e ⊆ T) = {A, B} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hAB]; exact hge2)
      have heA : e ⊆ A := (Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_insert_self A {B})).2
      have heB : e ⊆ B := (Finset.mem_filter.mp (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_inter heA heB, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heCov).1).2⟩
    have hOnly6 : CovOnlyP2.card ≤ 6 :=
      le_trans (Finset.card_le_card hsubAB)
        (two_distinct_le5_common_pairs_le_6 A B (le_of_eq (Finset.mem_filter.mp hAP2).2.1)
          (le_of_eq (Finset.mem_filter.mp hBP2).2.1) hAB)
    have hQ50 : ∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card ≤ 50 := by
      have h52 : Nat.choose 5 2 = 10 := by decide
      calc ∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card
          ≤ ∑ _T ∈ Qm1, 10 := Finset.sum_le_sum (fun T hT => by
            rw [Finset.card_powersetCard]
            have hle : (T ∩ I).card ≤ 5 := le_trans (Finset.card_le_card Finset.inter_subset_left)
              (le_of_eq (Finset.mem_filter.mp hT).2.1)
            have := Nat.choose_le_choose 2 hle; rwa [h52] at this)
        _ = 10 * Qm1.card := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ = 50 := by rw [hq5]
    have hN3_3 : ∑ T ∈ N3, (Finset.powersetCard 2 (T ∩ I)).card ≤ 3 := by
      have h32 : Nat.choose 3 2 = 3 := by decide
      calc ∑ T ∈ N3, (Finset.powersetCard 2 (T ∩ I)).card
          ≤ ∑ _T ∈ N3, 3 := Finset.sum_le_sum (fun T hT => by
            rw [Finset.card_powersetCard]
            have hle : (T ∩ I).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left)
              (le_of_eq (Finset.mem_filter.mp hT).2)
            have := Nat.choose_le_choose 2 hle; rwa [h32] at this)
        _ = 3 * N3.card := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ = 3 := by rw [hn31]
    omega
  refine ⟨⟨hpart_card, h5p7n3, hn3_sharp⟩, ?_⟩
  -- Part 2: Under explicit Full Anomaly Coverage (`∀ v, ∃ T ∈ anom, v ∈ T`):
  intro hFAC
  have hF1 := hFAC_impl hFAC
  -- `hF1` gives `N1.card = 0 ∧ N3.card ≤ 1 ∧ ...`!
  have hn10 : N1.card = 0 := by
    have : (anom.filter (fun T => T.card = 1)).card = 0 := hF1.1
    exact this
  have hn3_le1 : N3.card ≤ 1 := hF1.2.1
  -- Show `P2.card + N3.card ≤ 2` (and hence `6 ≤ Qm1.card`):
  have hp_add_n3_le2 : P2.card + N3.card ≤ 2 := by
    by_cases hn31 : N3.card = 1
    · have := hn3_sharp hn10 hn31; omega
    · have hn30 : N3.card = 0 := by omega
      -- Need `P2.card ≤ 2`! From `h5p7n3`, `P2.card ≤ 4`; check `P2.card = 3` (`Qm1.card = 5`) and `P2.card = 4` (`Qm1.card = 4`)!
      by_contra hgt2
      -- Note `P2.card ∈ {3, 4}`!
      -- If `P2.card = 4`: `Qm1.card = 4`. Wait: `5*4 = 20`, so `Qm1` contributes ≤ 40, `P2` has 4 blocks → max `floor(4*10/2) = 20`,
      -- total `40 + 20 = 60` ONLY IF ZERO defect vertices lie in `Qm1` or `P2`, contradicting `hFAC` on `D`!
      -- Specifically, by `hFAC`, the 2 defect vertices `d₁ ≠ d₂ ∈ D` MUST be covered by `Qm1 ∪ P2`!
      have hD_cov : 2 ≤ (∑ T ∈ Qm1, (T ∩ D).card) + (∑ T ∈ P2, (T ∩ D).card) := by
        obtain ⟨d₁, d₂, hd12, hDeq⟩ := Finset.card_eq_two.mp hD2
        obtain ⟨T₁, hT1a, hd1T1⟩ := hFAC d₁
        obtain ⟨T₂, hT2a, hd2T2⟩ := hFAC d₂
        have hQP_eq : Qm1 ∪ P2 = anom := by
          ext T; simp only [Finset.mem_union]
          constructor
          · rintro (h | h) <;> exact (Finset.mem_filter.mp h).1
          · intro hT; rcases hanom_class T hT with ⟨h5, h2 | hm1⟩ | h3 | h1
            · exact Or.inr (Finset.mem_filter.mpr ⟨hT, h5, h2⟩)
            · exact Or.inl (Finset.mem_filter.mpr ⟨hT, h5, hm1⟩)
            · exfalso; have : 1 ≤ N3.card := Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, h3⟩⟩; omega
            · exfalso; have : 1 ≤ N1.card := Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, h1⟩⟩; omega
        have hdQP : Disjoint Qm1 P2 := by
          rw [Finset.disjoint_left]; intro T h1 h2; simp only [Qm1, P2, Finset.mem_filter] at h1 h2; omega
        rw [← Finset.sum_union hdQP, hQP_eq]
        have hswap : ∑ T ∈ anom, (T ∩ D).card = ∑ d ∈ D, (anom.filter (fun T => d ∈ T)).card := by
          have ha : ∀ T ∈ anom, (T ∩ D).card = ∑ d ∈ D, if d ∈ T then 1 else 0 := fun T _ => by
            rw [← Finset.card_filter (s := D) (p := fun d => d ∈ T)]
            exact congrArg Finset.card (Finset.ext fun d =>
              ⟨fun h => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h).2, (Finset.mem_inter.mp h).1⟩,
               fun h => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp h).1⟩⟩)
          rw [Finset.sum_congr rfl ha, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _; rw [Finset.card_filter]
        rw [hswap]
        calc 2 = D.card := hD2.symm
          _ = ∑ _d ∈ D, 1 := by simp
          _ ≤ ∑ d ∈ D, (anom.filter (fun T => d ∈ T)).card := Finset.sum_le_sum (fun d _ => by
                obtain ⟨T, hTa, hdT⟩ := hFAC d; exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTa, hdT⟩⟩)
      -- First kill `P2.card = 4` (`Qm1.card = 4`) directly via the 2x weighted inequality WITH defect loss!
      have hT_split : ∀ T : Finset (Fin 14), (T ∩ I).card + (T ∩ D).card = T.card := by
        intro T
        have hdisj : Disjoint (T ∩ I) (T ∩ D) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have hun : (T ∩ I) ∪ (T ∩ D) = T := by
          ext v; simp only [I, D, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.elim And.left And.left, fun hv => (em (defectDeg f v = 0)).imp (And.intro hv) (And.intro hv)⟩
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hloss5 : ∀ T : Finset (Fin 14), T.card = 5 →
          (Finset.powersetCard 2 (T ∩ I)).card + 3 * (T ∩ D).card ≤ 10 := by
        intro T hT5
        have hs := hT_split T; rw [hT5] at hs
        rw [Finset.card_powersetCard]
        have hDle5 : (T ∩ D).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hD2)
        have hIeq : (T ∩ I).card = 5 - (T ∩ D).card := by omega
        rw [hIeq]; interval_cases (T ∩ D).card <;> decide
      by_cases hp4 : P2.card = 4
      · have hq4 : Qm1.card = 4 := by omega
        -- Re-use `2 * CovIP.card ≤ 2 * ∑_{Qm1} C(|T∩I|, 2) + ∑_{P2} C(|T∩I|, 2)`:
        have h2cov' : 120 ≤ 2 * (∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card) +
            ∑ T ∈ P2, (Finset.powersetCard 2 (T ∩ I)).card := by
          have hlhs : 2 * CovIP.card ≤ ∑ e ∈ CovIP,
              (2 * (Qm1.filter (fun T => e ⊆ T)).card + (P2.filter (fun T => e ⊆ T)).card) := by
            calc 2 * CovIP.card = ∑ _e ∈ CovIP, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
              _ ≤ _ := Finset.sum_le_sum (fun e he => by
                rcases hcov_dich e he with ⟨T, hT, heT⟩ | hge2
                · have hTm : T ∈ Qm1 := by
                    rcases Finset.mem_union.mp hT with h | h
                    · exact h
                    · exfalso; have : 1 ≤ N3.card := Finset.card_pos.mpr ⟨T, h⟩; omega
                  have : 1 ≤ (Qm1.filter (fun U => e ⊆ U)).card := Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTm, heT⟩⟩
                  omega
                · omega)
          have hswap : ∀ S : Finset (Finset (Fin 14)),
              ∑ e ∈ CovIP, (S.filter (fun T => e ⊆ T)).card ≤ ∑ T ∈ S, (Finset.powersetCard 2 (T ∩ I)).card := by
            intro S; have ha : ∀ e ∈ CovIP, (S.filter (fun T => e ⊆ T)).card = ∑ T ∈ S, if e ⊆ T then 1 else 0 :=
              fun _ _ => by rw [Finset.card_filter]
            rw [Finset.sum_congr rfl ha, Finset.sum_comm]
            apply Finset.sum_le_sum; intro T _; rw [← Finset.card_filter]
            apply Finset.card_le_card; intro e he; rcases Finset.mem_filter.mp he with ⟨heCov, heT⟩
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_inter heT
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heCov).1).1,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heCov).1).2⟩
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlhs
          have := hswap Qm1; have := hswap P2; omega
        have hQsum : (∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card) + 3 * (∑ T ∈ Qm1, (T ∩ D).card) ≤ 40 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc _ ≤ ∑ _T ∈ Qm1, 10 := Finset.sum_le_sum (fun T hT => hloss5 T (Finset.mem_filter.mp hT).2.1)
            _ = 10 * Qm1.card := by rw [Finset.sum_const, smul_eq_mul]; ring
            _ = 40 := by rw [hq4]
        have hPsum : (∑ T ∈ P2, (Finset.powersetCard 2 (T ∩ I)).card) + 3 * (∑ T ∈ P2, (T ∩ D).card) ≤ 40 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc _ ≤ ∑ _T ∈ P2, 10 := Finset.sum_le_sum (fun T hT => hloss5 T (Finset.mem_filter.mp hT).2.1)
            _ = 10 * P2.card := by rw [Finset.sum_const, smul_eq_mul]; ring
            _ = 40 := by rw [hp4]
        omega
      -- Remaining case: `P2.card = 3`, `Qm1.card = 5`, `N3.card = 0`!
      have hp3 : P2.card = 3 := by omega
      have hq5 : Qm1.card = 5 := by omega
      have hN3_0 : ∑ T ∈ N3, (Finset.powersetCard 2 (T ∩ I)).card = 0 := by
        rw [Finset.card_eq_zero.mp hn30, Finset.sum_empty]
      -- Subcase A: At least one defect vertex lies in `Qm1` (`∑_{Qm1} |T ∩ D| ≥ 1`) ⇒ `CovNon ≤ 46`, `CovOnlyP2 ≤ 12`, total `≤ 58 < 60`!
      by_cases hQD : 1 ≤ ∑ T ∈ Qm1, (T ∩ D).card
      · have hQ46 : ∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card ≤ 46 := by
          have hex : ∃ T₀ ∈ Qm1, 1 ≤ (T₀ ∩ D).card := by
            by_contra hall; push Not at hall
            have : ∑ T ∈ Qm1, (T ∩ D).card = 0 := Finset.sum_eq_zero (fun T hT => by have := hall T hT; omega)
            omega
          obtain ⟨T₀, hT₀, hT0D⟩ := hex
          have hT0I : (Finset.powersetCard 2 (T₀ ∩ I)).card ≤ 6 := by
            have h42 : Nat.choose 4 2 = 6 := by decide
            rw [Finset.card_powersetCard]
            have hs := hT_split T₀; rw [(Finset.mem_filter.mp hT₀).2.1] at hs
            have := Nat.choose_le_choose 2 (show (T₀ ∩ I).card ≤ 4 by omega); rwa [h42] at this
          have hrest : ∑ T ∈ Qm1.erase T₀, (Finset.powersetCard 2 (T ∩ I)).card ≤ 40 := by
            have h52 : Nat.choose 5 2 = 10 := by decide
            calc ∑ T ∈ Qm1.erase T₀, (Finset.powersetCard 2 (T ∩ I)).card
                ≤ ∑ _T ∈ Qm1.erase T₀, 10 := Finset.sum_le_sum (fun T hT => by
                  rw [Finset.card_powersetCard]
                  have hle : (T ∩ I).card ≤ 5 := le_trans (Finset.card_le_card Finset.inter_subset_left)
                    (le_of_eq (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT)).2.1)
                  have := Nat.choose_le_choose 2 hle; rwa [h52] at this)
              _ = 10 * (Qm1.erase T₀).card := by rw [Finset.sum_const, smul_eq_mul]; ring
              _ = 40 := by rw [Finset.card_erase_of_mem hT₀, hq5]
          have htot := Finset.add_sum_erase Qm1 (fun T => (Finset.powersetCard 2 (T ∩ I)).card) hT₀
          omega
        obtain ⟨A, B, C, hAB, hAC, hBC, hP2eq⟩ := Finset.card_eq_three.mp hp3
        have hAP2 : A ∈ P2 := hP2eq ▸ by simp
        have hBP2 : B ∈ P2 := hP2eq ▸ by simp
        have hCP2 : C ∈ P2 := hP2eq ▸ by simp
        have hsub3 : CovOnlyP2 ⊆
            (Finset.powersetCard 2 (A ∩ B)) ∪ (Finset.powersetCard 2 (A ∩ C)) ∪ (Finset.powersetCard 2 (B ∩ C)) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heCov, hnc⟩
          have hge2 : 2 ≤ (P2.filter (fun T => e ⊆ T)).card := (hcov_dich e heCov).resolve_left hnc
          obtain ⟨T₁, hT1, T₂, hT2, hT12⟩ := Finset.one_lt_card.mp (by omega : 1 < (P2.filter (fun T => e ⊆ T)).card)
          have he1 : e ⊆ T₁ := (Finset.mem_filter.mp hT1).2
          have he2 : e ⊆ T₂ := (Finset.mem_filter.mp hT2).2
          have h1m : T₁ ∈ ({A, B, C} : Finset (Finset (Fin 14))) := hP2eq ▸ (Finset.mem_filter.mp hT1).1
          have h2m : T₂ ∈ ({A, B, C} : Finset (Finset (Fin 14))) := hP2eq ▸ (Finset.mem_filter.mp hT2).1
          have he2c : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heCov).1).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
          simp only [Finset.mem_union, Finset.mem_powersetCard]
          rcases h1m with rfl | rfl | rfl <;> rcases h2m with rfl | rfl | rfl
          · exact absurd rfl hT12
          · exact Or.inl (Or.inl ⟨Finset.subset_inter he1 he2, he2c⟩)
          · exact Or.inl (Or.inr ⟨Finset.subset_inter he1 he2, he2c⟩)
          · exact Or.inl (Or.inl ⟨Finset.subset_inter he2 he1, he2c⟩)
          · exact absurd rfl hT12
          · exact Or.inr ⟨Finset.subset_inter he1 he2, he2c⟩
          · exact Or.inl (Or.inr ⟨Finset.subset_inter he2 he1, he2c⟩)
          · exact Or.inr ⟨Finset.subset_inter he2 he1, he2c⟩
          · exact absurd rfl hT12
        have hOnly12 : CovOnlyP2.card ≤ 12 :=
          le_trans (Finset.card_le_card hsub3)
            (three_distinct_5_double_pairs_le_12 A B C
              (Finset.mem_filter.mp hAP2).2.1 (Finset.mem_filter.mp hBP2).2.1 (Finset.mem_filter.mp hCP2).2.1
              hAB hAC hBC)
        omega
      -- Subcase B: ZERO defect vertices lie in `Qm1`, so `∑_{P2} |T ∩ D| ≥ 2` ⇒ `∑_{P2} |T ∩ I| ≤ 13` ⇒ `CovOnlyP2 ≤ 9` ⇒ total `≤ 50 + 9 = 59 < 60`!!
      · push Not at hQD
        have hQD0 : ∑ T ∈ Qm1, (T ∩ D).card = 0 := by omega
        have hPD2 : 2 ≤ ∑ T ∈ P2, (T ∩ D).card := by omega
        obtain ⟨A, B, C, hAB, hAC, hBC, hP2eq⟩ := Finset.card_eq_three.mp hp3
        have hAP2 : A ∈ P2 := hP2eq ▸ by simp
        have hBP2 : B ∈ P2 := hP2eq ▸ by simp
        have hCP2 : C ∈ P2 := hP2eq ▸ by simp
        have hA5 := (Finset.mem_filter.mp hAP2).2.1
        have hB5 := (Finset.mem_filter.mp hBP2).2.1
        have hC5 := (Finset.mem_filter.mp hCP2).2.1
        have hsumI13 : (A ∩ I).card + (B ∩ I).card + (C ∩ I).card ≤ 13 := by
          have hsumD : (A ∩ D).card + (B ∩ D).card + (C ∩ D).card = ∑ T ∈ P2, (T ∩ D).card := by
            rw [hP2eq, Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_pair hBC]; ring
          have := hT_split A; have := hT_split B; have := hT_split C; omega
        have hdistI : ∀ X Y : Finset (Fin 14), X.card = 5 → Y.card = 5 → X ≠ Y →
            (X ∩ I).card = 5 → (Y ∩ I).card = 5 → X ∩ I ≠ Y ∩ I := by
          intro X Y hX5 hY5 hXY hXI hYI
          have h1 : X ∩ I = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : Y ∩ I = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          rw [h1, h2]; exact hXY
        have hsubI3 : CovOnlyP2 ⊆
            (Finset.powersetCard 2 ((A ∩ I) ∩ (B ∩ I))) ∪
            (Finset.powersetCard 2 ((A ∩ I) ∩ (C ∩ I))) ∪
            (Finset.powersetCard 2 ((B ∩ I) ∩ (C ∩ I))) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heCov, hnc⟩
          have hge2 : 2 ≤ (P2.filter (fun T => e ⊆ T)).card := (hcov_dich e heCov).resolve_left hnc
          obtain ⟨T₁, hT1, T₂, hT2, hT12⟩ := Finset.one_lt_card.mp (by omega : 1 < (P2.filter (fun T => e ⊆ T)).card)
          have heI : e ⊆ I := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heCov).1).1
          have he2c : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heCov).1).2
          have he1 : e ⊆ T₁ ∩ I := Finset.subset_inter (Finset.mem_filter.mp hT1).2 heI
          have he2 : e ⊆ T₂ ∩ I := Finset.subset_inter (Finset.mem_filter.mp hT2).2 heI
          have h1m : T₁ ∈ ({A, B, C} : Finset (Finset (Fin 14))) := hP2eq ▸ (Finset.mem_filter.mp hT1).1
          have h2m : T₂ ∈ ({A, B, C} : Finset (Finset (Fin 14))) := hP2eq ▸ (Finset.mem_filter.mp hT2).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
          simp only [Finset.mem_union, Finset.mem_powersetCard]
          rcases h1m with rfl | rfl | rfl <;> rcases h2m with rfl | rfl | rfl
          · exact absurd rfl hT12
          · exact Or.inl (Or.inl ⟨Finset.subset_inter he1 he2, he2c⟩)
          · exact Or.inl (Or.inr ⟨Finset.subset_inter he1 he2, he2c⟩)
          · exact Or.inl (Or.inl ⟨Finset.subset_inter he2 he1, he2c⟩)
          · exact absurd rfl hT12
          · exact Or.inr ⟨Finset.subset_inter he1 he2, he2c⟩
          · exact Or.inl (Or.inr ⟨Finset.subset_inter he2 he1, he2c⟩)
          · exact Or.inr ⟨Finset.subset_inter he2 he1, he2c⟩
          · exact absurd rfl hT12
        have hOnly9 : CovOnlyP2.card ≤ 9 :=
          le_trans (Finset.card_le_card hsubI3)
            (three_le5_sum_le13_double_pairs_le_9 (A ∩ I) (B ∩ I) (C ∩ I)
              (le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hA5))
              (le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hB5))
              (le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hC5))
              hsumI13 (hdistI A B hA5 hB5 hAB) (hdistI A C hA5 hC5 hAC) (hdistI B C hB5 hC5 hBC))
        have hQ50 : ∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card ≤ 50 := by
          have h52 : Nat.choose 5 2 = 10 := by decide
          calc ∑ T ∈ Qm1, (Finset.powersetCard 2 (T ∩ I)).card
              ≤ ∑ _T ∈ Qm1, 10 := Finset.sum_le_sum (fun T hT => by
                rw [Finset.card_powersetCard]
                have hle : (T ∩ I).card ≤ 5 := le_trans (Finset.card_le_card Finset.inter_subset_left)
                  (le_of_eq (Finset.mem_filter.mp hT).2.1)
                have := Nat.choose_le_choose 2 hle; rwa [h52] at this)
            _ = 10 * Qm1.card := by rw [Finset.sum_const, smul_eq_mul]; ring
            _ = 50 := by rw [hq5]
        omega
  have hq_ge6 : 6 ≤ Qm1.card := by omega
  -- Compute `c5odd = 106 + 2 * q - 2 * p = 90 + 4 * q + 2 * n3 ≥ 114`!
  have hc5odd_ge114 : 114 ≤ ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => Odd (zCoeff f T))).card := by
    let P5 := Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))
    let C1 := P5.filter (fun T => zCoeff f T = 1)
    let Cm1 := P5.filter (fun T => zCoeff f T = -1)
    let C2 := P5.filter (fun T => zCoeff f T = 2)
    have hP5_vals : ∀ T ∈ P5, zCoeff f T = 0 ∨ zCoeff f T = 1 ∨ zCoeff f T = -1 ∨ zCoeff f T = 2 := by
      intro T hT
      have hT5 : T.card = 5 := (Finset.mem_powersetCard.mp hT).2
      have hTm : T ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩
      by_cases hcs : coeffSlack f T = 0
      · unfold coeffSlack at hcs; simp only [hT5] at hcs
        rcases mul_eq_zero.mp hcs with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by omega))
      · have hr2 := hall_r2 T (Finset.mem_filter.mpr ⟨hTm, hcs⟩)
        unfold coeffSlack at hr2; simp only [hT5] at hr2
        change zCoeff f T * (zCoeff f T - 1) = 2 at hr2
        have hfac : (zCoeff f T - 2) * (zCoeff f T + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
    have hCm1_eq : Cm1 = Qm1 := by
      ext T; simp only [Cm1, Qm1, P5, anom, subsetsLe5, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h5, hm1⟩; refine ⟨⟨by omega, ?_⟩, h5, hm1⟩
        unfold coeffSlack; simp [h5, hm1]
      · rintro ⟨⟨_, _⟩, h5, hm1⟩; exact ⟨h5, hm1⟩
    have hC2_eq : C2 = P2 := by
      ext T; simp only [C2, P2, P5, anom, subsetsLe5, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h5, h2⟩; refine ⟨⟨by omega, ?_⟩, h5, h2⟩
        unfold coeffSlack; simp [h5, h2]
      · rintro ⟨⟨_, _⟩, h5, h2⟩; exact ⟨h5, h2⟩
    have hodd_eq : P5.filter (fun T => Odd (zCoeff f T)) = C1 ∪ Cm1 := by
      ext T; simp only [C1, Cm1, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hT, hodd⟩
        rcases hP5_vals T hT with h | h | h | h
        · rw [h] at hodd; exact absurd hodd (by decide)
        · exact Or.inl ⟨hT, h⟩
        · exact Or.inr ⟨hT, h⟩
        · rw [h] at hodd; exact absurd hodd (by decide)
      · rintro (⟨hT, h1'⟩ | ⟨hT, hm1'⟩)
        · exact ⟨hT, h1' ▸ ⟨0, by norm_num⟩⟩
        · exact ⟨hT, hm1' ▸ ⟨-1, by norm_num⟩⟩
    have hd1m1 : Disjoint C1 Cm1 := by rw [Finset.disjoint_left]; intro T h1 h2; simp [C1, Cm1] at h1 h2; omega
    -- Global `A_5 = ∑_{T ∈ P5} zCoeff f T = 104 + 2 * (91 - 90) = 106`!
    have hA5_eq : ∑ T ∈ P5, zCoeff f T = 106 := by
      have hm := moment_identities_deg5_dim14 f hdeg h0 h1
      have ha0 : layerA f 0 = 0 := by
        unfold layerA
        have hsing : Finset.powersetCard 0 (Finset.univ : Finset (Fin 14)) = {∅} := by ext S; simp
        rw [hsing, Finset.sum_singleton]
        exact zCoeff_eq_zero_of_self_dual_even f hdeg hsd (by simp) ⟨0, rfl⟩
      have ht0 : layerTrueCard f 13 = 0 := by
        unfold layerTrueCard
        have hemp : Finset.univ.filter (fun x : Fin 14 → Bool =>
            (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x _ ⟨hx13, hfx⟩
          have hc1 : (Finset.univ.filter (fun i : Fin 14 => (!x i) = true)).card = 1 := by
            have hadd : (Finset.univ.filter (fun i : Fin 14 => x i = true)).card +
                (Finset.univ.filter (fun i : Fin 14 => (!x i) = true)).card = 14 := by
              have hd : Disjoint (Finset.univ.filter (fun i : Fin 14 => x i = true))
                  (Finset.univ.filter (fun i : Fin 14 => (!x i) = true)) := by
                rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; rw [h1] at h2; simp at h2
              have hu : (Finset.univ.filter (fun i : Fin 14 => x i = true)) ∪
                  (Finset.univ.filter (fun i : Fin 14 => (!x i) = true)) = Finset.univ := by
                ext i; simp
              rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
          have hnx : (fun j => !x j) = fun j => decide (j = i₀) := by
            funext j; have hm : j ∈ Finset.univ.filter (fun i : Fin 14 => (!x i) = true) ↔ j = i₀ := by
              rw [hi₀, Finset.mem_singleton]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            cases hxj : x j <;> simp_all
          have := hsd x; rw [hnx, h1 i₀, hfx] at this; exact Bool.false_ne_true this.symm
        rw [hemp, Finset.card_empty]
      have hA5 := hm.2.2.2.2
      rw [ha0, hs2, ht0] at hA5
      unfold layerA at hA5
      norm_num at hA5
      exact hA5
    have hsum_P5 : ∑ T ∈ P5, zCoeff f T = (C1.card : ℤ) - (Cm1.card : ℤ) + 2 * (C2.card : ℤ) := by
      have hterm : ∀ T ∈ P5, zCoeff f T =
          (if zCoeff f T = 1 then (1 : ℤ) else 0) -
          (if zCoeff f T = -1 then (1 : ℤ) else 0) +
          2 * (if zCoeff f T = 2 then (1 : ℤ) else 0) := by
        intro T hT; rcases hP5_vals T hT with h | h | h | h <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, C1, Cm1, C2]
    rw [hodd_eq, Finset.card_union_of_disjoint hd1m1, hCm1_eq]
    rw [hCm1_eq, hC2_eq] at hsum_P5
    have h1z : (C1.card : ℤ) + (Qm1.card : ℤ) = 106 + 2 * (Qm1.card : ℤ) - 2 * (P2.card : ℤ) := by linarith
    omega
  exact ⟨hp_add_n3_le2, hq_ge6, hc5odd_ge114⟩

/-! ### Part 4: Unconditional `S_2 = 91` (`N_0 = 0`) Bound (`p ≤ 9`) -/

/-- **Unconditional `S_2 = 91` (`N_0 = 0`) `(+2)`-Anomaly Cap (`p ≤ 9`)**:
For any normalized, origin-sensitive, pointwise self-dual Boolean function `f : {0,1}^14 → {0,1}`
of degree `≤ 5` with `S_2(f) = 91` (empty defect graph, `R = 28`), if NO unordered pair is clean
(`∀ i ≠ j, pairSlack f i j ≠ 0`), then the number `p` of degree-5 `z_T = +2` anomalies satisfies
`p ≤ 9` — unconditionally on the distribution of `r_T` slacks!
*3-line proof*: weight `(+2)` 5-anomalies by `1` and all other anomalies by `2`; by
`isolated_r2_pair_no_deg5_pos2_anomaly_proof`, every one of the `91` pairs receives total weight `≥ 2`,
yielding `182 = 2 * 91 ≤ 10 * (∑_T r_T) - 10 * p = 280 - 10 * p`, hence `p ≤ 9`. -/
theorem s2_eq_91_no_clean_pair_pos2_le_nine_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      layerTrueCard f 2 = 91 →
      (∀ i j : Fin 14, i ≠ j → pairSlack f i j ≠ 0) →
      (subsetsLe5.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card ≤ 9 := by
  classical
  intro f hdeg h0 h1 hsd hs2 hN0
  -- All 14 vertices are isolated (`defectDeg f v = 0`) when `layerTrueCard f 2 = 91`!
  have hall_iso : ∀ v : Fin 14, defectDeg f v = 0 := by
    -- If some `defectDeg f a ≠ 0`, there exists a weight-2 `false` vector, contradicting `S_2 = 91 = C(14, 2)`!
    intro a; by_contra hne
    have hex_b : ∃ b ∈ Finset.univ.erase a, f (fun r => decide (r = a ∨ r = b)) = false := by
      by_contra hnb; push Not at hnb
      apply hne; unfold defectDeg
      apply Finset.sum_eq_zero; intro b hb; rw [if_neg (hnb b hb)]
    obtain ⟨b, hb_er, hfab⟩ := hex_b
    have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
    let x₀ : Fin 14 → Bool := fun r => decide (r = a ∨ r = b)
    let L2all := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2)
    let L2true := Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)
    have hcard91 : L2all.card = 91 := by
      have hbij : L2all.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))).card := by
        refine Finset.card_bij (fun x _ => supportOf x) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ hEq; rw [← indicator_supportOf x₁, ← indicator_supportOf x₂, hEq]
        · intro S hS; refine ⟨indicator S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, supportOf_indicator S⟩
          change (supportOf (indicator S)).card = 2
          rw [supportOf_indicator]; exact (Finset.mem_powersetCard.mp hS).2
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    have hx₀_all : x₀ ∈ L2all := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hs : Finset.univ.filter (fun i : Fin 14 => x₀ i = true) = {a, b} := by ext i; simp [x₀]
      rw [hs, Finset.card_pair hba.symm]
    have hx₀_not : x₀ ∉ L2true := by
      intro hm; have ht := (Finset.mem_filter.mp hm).2.2; rw [hfab] at ht; exact Bool.false_ne_true ht
    have hsub : L2true ⊆ L2all.erase x₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hx₀_not (h ▸ hx), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx₀_all, hcard91] at hle
    change L2true.card = 91 at hs2
    omega
  -- Total spectral slack `∑ T ∈ subsetsLe5, coeffSlack f T = 28`!
  have hR28 : ∑ T ∈ subsetsLe5, coeffSlack f T = 28 := by
    rw [sum_coeffSlack_eq_spectralSlack f]
    have hR := self_dual_slack_eq f hdeg h0 h1 hsd
    rw [hs2] at hR; norm_num at hR; exact hR
  -- Weight function on `subsetsLe5`: `w T = 0` if `coeffSlack = 0`, `1` if `|T|=5 ∧ z=2`, `2` otherwise!
  let w : Finset (Fin 14) → ℤ := fun T =>
    if coeffSlack f T = 0 then 0
    else if T.card = 5 ∧ zCoeff f T = 2 then 1
    else 2
  let Pairs := Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))
  -- Every pair `e = {a, b} ∈ Pairs` receives total weight `≥ 2`!
  have hpair_ge2 : ∀ e ∈ Pairs, (2 : ℤ) ≤ ∑ T ∈ subsetsLe5.filter (fun T => e ⊆ T), w T := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    have hps_ne0 : pairSlack f a b ≠ 0 := hN0 a b hab
    have hflt_eq : subsetsLe5.filter (fun T => ({a, b} : Finset (Fin 14)) ⊆ T) =
        subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T) := by
      ext T; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hT, hsub⟩; exact ⟨hT, hsub (Finset.mem_insert_self a {b}), hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
      · rintro ⟨hT, ha, hb⟩; exact ⟨hT, by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
    rw [hflt_eq]
    let Aab := (subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T)).filter (fun T => coeffSlack f T ≠ 0)
    have hAab_ne : Aab.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hps_ne0; unfold pairSlack
      apply Finset.sum_eq_zero; intro T hT
      by_contra hcs; exact Finset.notMem_empty T (hemp ▸ Finset.mem_filter.mpr ⟨hT, hcs⟩)
    have hsum_Aab : ∑ T ∈ subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T), w T = ∑ T ∈ Aab, w T := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro T hT hnot
      simp only [Aab, Finset.mem_filter, not_and, not_not] at hnot
      have h0' : coeffSlack f T = 0 := hnot (Finset.mem_filter.mp hT)
      simp [w, h0']
    rw [hsum_Aab]
    by_cases hge2 : 2 ≤ Aab.card
    · calc (2 : ℤ) ≤ (Aab.card : ℤ) := by exact_mod_cast hge2
        _ = ∑ _T ∈ Aab, (1 : ℤ) := by simp
        _ ≤ ∑ T ∈ Aab, w T := Finset.sum_le_sum (fun T hT => by
              have hcs := (Finset.mem_filter.mp hT).2
              dsimp only [w]; rw [if_neg hcs]; split_ifs <;> omega)
    · have h1c : Aab.card = 1 := by have := Finset.card_pos.mpr hAab_ne; omega
      obtain ⟨Tstar, hTsEq⟩ := Finset.card_eq_one.mp h1c
      rw [hTsEq, Finset.sum_singleton]
      have hTsA : Tstar ∈ Aab := hTsEq ▸ Finset.mem_singleton_self Tstar
      have hTscs : coeffSlack f Tstar ≠ 0 := (Finset.mem_filter.mp hTsA).2
      have hTsm : Tstar ∈ subsetsLe5.filter (fun T => a ∈ T ∧ b ∈ T) := (Finset.mem_filter.mp hTsA).1
      dsimp only [w]; rw [if_neg hTscs]
      by_cases hpos2 : Tstar.card = 5 ∧ zCoeff f Tstar = 2
      · exfalso
        have hps2 : pairSlack f a b = 2 := by
          unfold pairSlack
          rw [Finset.sum_eq_single Tstar]
          · unfold coeffSlack; simp only [hpos2.1, hpos2.2]; norm_num
          · intro T hT hne; by_contra hcs
            have : T ∈ Aab := Finset.mem_filter.mpr ⟨hT, hcs⟩
            rw [hTsEq, Finset.mem_singleton] at this; exact hne this
          · intro hn; exact absurd hTsm hn
        exact isolated_r2_pair_no_deg5_pos2_anomaly_proof f hdeg h0 h1 hsd hab
          (hall_iso a) (hall_iso b) hps2 Tstar hpos2.1
          (Finset.mem_filter.mp hTsm).2.1 (Finset.mem_filter.mp hTsm).2.2 hpos2.2
      · rw [if_neg hpos2]
  -- Double-count `182 = ∑_{e ∈ Pairs} 2 ≤ ∑_{T ∈ subsetsLe5} w(T) * C(|T|, 2) ≤ 10 * ∑ r_T - 10 * p = 280 - 10 * p`!
  have h182 : (182 : ℤ) ≤ ∑ T ∈ subsetsLe5, w T * ((Nat.choose T.card 2 : ℕ) : ℤ) := by
    have hPairs91 : (Pairs.card : ℤ) = 91 := by
      have : Pairs.card = 91 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
      exact_mod_cast this
    calc (182 : ℤ) = ∑ _e ∈ Pairs, (2 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, hPairs91]; norm_num
      _ ≤ ∑ e ∈ Pairs, ∑ T ∈ subsetsLe5.filter (fun T => e ⊆ T), w T := Finset.sum_le_sum hpair_ge2
      _ = ∑ T ∈ subsetsLe5, ∑ e ∈ Pairs, if e ⊆ T then w T else 0 := by
            simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      _ = ∑ T ∈ subsetsLe5, w T * ((Nat.choose T.card 2 : ℕ) : ℤ) := by
            apply Finset.sum_congr rfl; intro T _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hflt : Pairs.filter (fun e => e ⊆ T) = Finset.powersetCard 2 T := by
              ext e; simp [Pairs, Finset.mem_powersetCard, and_comm]
            rw [hflt, Finset.card_powersetCard]; ring
  have hterm_ub : ∀ T ∈ subsetsLe5,
      w T * ((Nat.choose T.card 2 : ℕ) : ℤ) ≤
        10 * coeffSlack f T - (if T.card = 5 ∧ zCoeff f T = 2 then (10 : ℤ) else 0) := by
    intro T hT
    have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hT).2
    have hch10 : ((Nat.choose T.card 2 : ℕ) : ℤ) ≤ 10 := by
      have h52 : Nat.choose 5 2 = 10 := by decide
      have := Nat.choose_le_choose 2 hT5; rw [h52] at this; exact_mod_cast this
    dsimp only [w]
    by_cases hcs : coeffSlack f T = 0
    · rw [if_pos hcs, zero_mul, hcs, mul_zero]
      by_cases hp : T.card = 5 ∧ zCoeff f T = 2
      · exfalso; unfold coeffSlack at hcs; simp only [hp.1, hp.2] at hcs; norm_num at hcs
      · rw [if_neg hp]; norm_num
    · rw [if_neg hcs]
      have hge2 : 2 ≤ coeffSlack f T := coeffSlack_ge_two_of_ne_zero f T hcs
      by_cases hp : T.card = 5 ∧ zCoeff f T = 2
      · rw [if_pos hp, if_pos hp, hp.1]
        have hcs2 : coeffSlack f T = 2 := by unfold coeffSlack; simp only [hp.1, hp.2]; norm_num
        have h52 : ((Nat.choose 5 2 : ℕ) : ℤ) = 10 := by decide
        rw [hcs2, h52]; norm_num
      · rw [if_neg hp, if_neg hp]; linarith
  have hub := Finset.sum_le_sum hterm_ub
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hR28] at hub
  have hpcnt : (∑ T ∈ subsetsLe5, if T.card = 5 ∧ zCoeff f T = 2 then (10 : ℤ) else 0) =
      10 * ((subsetsLe5.filter (fun T => T.card = 5 ∧ zCoeff f T = 2)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hpcnt] at hub
  omega

/-- Clean self-contained wrapper for `Challenge.lean` (`isolated_r2_pair_no_deg5_pos2_anomaly`). -/
theorem isolated_r2_pair_no_deg5_pos2_anomaly_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      ∀ i j : Fin 14, i ≠ j →
        defectDeg f i = 0 → defectDeg f j = 0 →
        pairSlack f i j = 2 →
        ¬ ∃ T : Finset (Fin 14), T.card = 5 ∧ i ∈ T ∧ j ∈ T ∧ zCoeff f T = 2 := by
  intro f hdeg h0 h1 hsd i j hij hi0 hj0 hr2 ⟨T, hT5, hiT, hjT, hz2⟩
  exact isolated_r2_pair_no_deg5_pos2_anomaly_proof f hdeg h0 h1 hsd hij hi0 hj0 hr2 T hT5 hiT hjT hz2

end DegreeSensitivity
