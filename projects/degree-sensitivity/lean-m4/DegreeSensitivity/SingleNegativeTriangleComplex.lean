module

public import DegreeSensitivity.TrackAPos2ObstructionAndBounds

@[expose] public section

/-!
# Complete `R_{ij} = 2` Local Complex Theory: Single-Negative-Triangle Complex & Degree-3 Anomalies (Tier-12 `M4`)

Self-contained, exhaustion-free, pure-combinatorial Lean 4 formalization (zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) completing
the topological classification of ALL four minimal isolated `R_{ij} = 2` anomaly types for
normalized, origin-sensitive, pointwise self-dual `(14, 5)` Boolean functions:

1. **Deg-5 `(+2)`**: Impossible (`isolated_r2_pair_no_deg5_pos2_anomaly`, Tier-11 `M4`).
2. **Deg-5 `(-1)` — Single-Negative-Triangle Complex (SNTC)**
   (`isolated_r2_single_negative_triangle_complex_structure_raw`):
   For an isolated pair `i ≠ j` with `pairSlack f i j = 2` and unique anomaly
   `zCoeff f ({i, j} ∪ t^*) = -1` (`|t^*| = 3`), let `K` be the unsigned triangle complex on
   `V_{12} = Fin 14 \ {i, j}`:
   - Exact face count: `K.card = 10 + m` and `Even K.card` (`Even m`).
   - Exact vertex triangle-degree dichotomy: `k ∈ t^* → d_K(k) ∈ {3, 6, 7}` and
     `k ∉ t^* → d_K(k) ∈ {0, 4, 5}`.
   - Exact edge-degree dichotomy: every active edge `e ⊄ t^*` lies in **2** triangles;
     every edge `e ⊂ t^*` lies in **2 or 4** triangles.
   - Exact arithmetic & Euler characteristic identities:
     `2 * v4 + v5 + 3 * u6 + 2 * u7 = 15` and `χ(K) = V - E + K = 1 + u3 + E4`.
   - **Exhaustion-free topological collapse (`M4`)**: `u3 ≤ 1 ∧ E4 ≤ 1 ∧ u3 + E4 ≤ 1`,
     forcing **`χ(K) ∈ {1, 2}`** across ONLY three topological regimes:
     `(u3, E4, χ) ∈ {(0, 0, 1), (0, 1, 2), (1, 0, 2)}`.
     (The `u3 = 1, E4 = 1` proof explicitly exhibits the unique 7-vertex twisted-bowtie
     closed component `C_0` (`2 v4 + v5 + 2 u7 = 9`) and refutes the complement `V \ C_0`
     (`|V \ C_0| ≤ 5`, `2 v4' + v5' = 6`) via vertex-degree lower bounds — zero graph enumeration!)
3. **Deg-3 `(+1)` and Deg-3 `(-2)`** (`isolated_r2_deg3_anomaly_complex_structure_raw`):
   - Every active edge of `K` lies in **EXACTLY 2** triangles (even edges incident to `c`).
   - For `zCoeff f {i, j, c} = 1`: `d_K(c) = 3`, `K.card = 7 + v5` (even), `2 * v4 + v5 = 9`, `χ(K) = 2`.
   - For `zCoeff f {i, j, c} = -2`: `d_K(c) = 6`, `K.card = 10 + v5` (even), `2 * v4 + v5 = 12`, `χ(K) = 2`.
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Shared Even-Edge Link Helpers & Pair-Derivative Primitives -/

/-- No simple even-degree graph on a vertex's link can have 1 or 2 edges. -/
private lemma link_edges_ne_one_two (K : Finset (Finset (Fin 14)))
    (hK3 : ∀ t ∈ K, t.card = 3)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    (k : Fin 14) :
    (K.filter (fun t => k ∈ t)).card ≠ 1 ∧ (K.filter (fun t => k ∈ t)).card ≠ 2 := by
  classical
  -- For any `t₀ ∈ K` with `k ∈ t₀`, pick `u ∈ t₀.erase k`: the edge `{k, u}` has EVEN degree `≥ 2`,
  -- so there is another `t₁ ∈ K` with `{k, u} ⊆ t₁` and `t₁ ≠ t₀`, giving a third vertex `w ∈ t₁ \ t₀`!
  -- Then edge `{k, w}` also has EVEN degree `≥ 2`, giving a third triangle `t₂ ∈ K` (`t₂ ≠ t₀`, `t₂ ≠ t₁`)!
  have hge3 : (K.filter (fun t => k ∈ t)).Nonempty → 3 ≤ (K.filter (fun t => k ∈ t)).card := by
    rintro ⟨t₀, ht0⟩
    have ht0K : t₀ ∈ K := (Finset.mem_filter.mp ht0).1
    have hk0 : k ∈ t₀ := (Finset.mem_filter.mp ht0).2
    have her0 : (t₀.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk0, hK3 t₀ ht0K]
    obtain ⟨u, v, huv, h0eq⟩ := Finset.card_eq_two.mp her0
    have hu0 : u ∈ t₀.erase k := h0eq ▸ Finset.mem_insert_self u {v}
    have hv0 : v ∈ t₀.erase k := h0eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hku : k ≠ u := (Finset.mem_erase.mp hu0).1.symm
    have hkv : k ≠ v := (Finset.mem_erase.mp hv0).1.symm
    have ht0_eq : t₀ = {k, u, v} := by rw [← Finset.insert_erase hk0, h0eq]
    have heu : Even (K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)).card := heven {k, u} (Finset.card_pair hku)
    have ht0_in_u : t₀ ∈ K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨ht0K, by rw [ht0_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
    have hge2_u : 2 ≤ (K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)).card := by
      have hpos := Finset.card_pos.mpr ⟨t₀, ht0_in_u⟩
      rcases heu with ⟨m, hm⟩; omega
    obtain ⟨t₁, ht1_u, ht1_ne0⟩ := Finset.exists_mem_ne hge2_u t₀
    have ht1K : t₁ ∈ K := (Finset.mem_filter.mp ht1_u).1
    have hku1 : ({k, u} : Finset (Fin 14)) ⊆ t₁ := (Finset.mem_filter.mp ht1_u).2
    have hk1 : k ∈ t₁ := hku1 (Finset.mem_insert_self k {u})
    have hu1 : u ∈ t₁ := hku1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    have h1rem : ((t₁.erase k).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hku.symm, hu1⟩),
          Finset.card_erase_of_mem hk1, hK3 t₁ ht1K]
    obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp h1rem
    have hw1 : w ∈ (t₁.erase k).erase u := hwEq ▸ Finset.mem_singleton_self w
    have hwu : w ≠ u := (Finset.mem_erase.mp hw1).1
    have hwk : w ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).1
    have hwt1 : w ∈ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).2
    have ht1_eq : t₁ = {k, u, w} := by
      rw [← Finset.insert_erase hk1, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hku.symm, hu1⟩), hwEq]
    have hwv : w ≠ v := fun h => ht1_ne0 (by rw [ht1_eq, ht0_eq, h])
    -- Edge `{k, v}` has even degree `≥ 2`, giving `t₂ ≠ t₀` containing `{k, v}`; and `t₂ ≠ t₁` since `v ∉ t₁`!
    have hev : Even (K.filter (fun t => ({k, v} : Finset (Fin 14)) ⊆ t)).card := heven {k, v} (Finset.card_pair hkv)
    have ht0_in_v : t₀ ∈ K.filter (fun t => ({k, v} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨ht0K, by rw [ht0_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
    have hge2_v : 2 ≤ (K.filter (fun t => ({k, v} : Finset (Fin 14)) ⊆ t)).card := by
      have hpos := Finset.card_pos.mpr ⟨t₀, ht0_in_v⟩
      rcases hev with ⟨m, hm⟩; omega
    obtain ⟨t₂, ht2_v, ht2_ne0⟩ := Finset.exists_mem_ne hge2_v t₀
    have ht2K : t₂ ∈ K := (Finset.mem_filter.mp ht2_v).1
    have hkv2 : ({k, v} : Finset (Fin 14)) ⊆ t₂ := (Finset.mem_filter.mp ht2_v).2
    have hk2 : k ∈ t₂ := hkv2 (Finset.mem_insert_self k {v})
    have hv2 : v ∈ t₂ := hkv2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have ht2_ne1 : t₂ ≠ t₁ := by
      intro hEq; rw [hEq, ht1_eq] at hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with rfl | rfl | rfl
      · exact hkv rfl
      · exact huv rfl
      · exact hwv.symm rfl
    have hsub3 : ({t₀, t₁, t₂} : Finset (Finset (Fin 14))) ⊆ K.filter (fun t => k ∈ t) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ht0K, hk0⟩
      · exact Finset.mem_filter.mpr ⟨ht1K, hk1⟩
      · exact Finset.mem_filter.mpr ⟨ht2K, hk2⟩
    have hle := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem (by simp [ht1_ne0.symm, ht2_ne0.symm]),
        Finset.card_insert_of_notMem (by simp [ht2_ne1.symm]), Finset.card_singleton] at hle
    exact hle
  constructor
  · intro h1; have := hge3 (Finset.card_pos.mp (by omega)); omega
  · intro h2; have := hge3 (Finset.card_pos.mp (by omega)); omega

/-- In a simple even-degree link graph with `d ≤ 5` edges (i.e. `d ∈ {3, 4, 5}`), EVERY edge `{k, u}` at `k`
has degree `0` or `2` (cannot have degree `≥ 4`, which would force `≥ 6` edges in `link_K(k)`!). -/
private lemma link_edge_deg_le_two_of_vdeg_le_five (K : Finset (Finset (Fin 14)))
    (hK3 : ∀ t ∈ K, t.card = 3)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    {k u : Fin 14} (hku : k ≠ u)
    (hk5 : (K.filter (fun t => k ∈ t)).card ≤ 5) :
    (K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)).card ≤ 2 := by
  classical
  by_contra hgt; push_neg at hgt
  have hge4 : 4 ≤ (K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)).card := by
    rcases heven {k, u} (Finset.card_pair hku) with ⟨m, hm⟩; omega
  -- Let `S := K.filter ({k, u} ⊆ ·)`; each `t ∈ S` gives a distinct neighbor `w_t ∈ t \ {k, u}`!
  -- Each such `w_t` has even degree `≥ 2` in `link_K(k)`, so lies in `≥ 1` triangle of `(K.filter (k ∈ ·)) \ S`!
  -- Each triangle of `(K.filter (k ∈ ·)) \ S` contains at most `2` vertices of `{w_t}`, so `|(K.filter (k ∈ ·)) \ S| ≥ ⌈4/2⌉ = 2`,
  -- giving `|K.filter (k ∈ ·)| ≥ 4 + 2 = 6 > 5`, contradiction!
  let Sk := K.filter (fun t => k ∈ t)
  let Sku := K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)
  have hsub : Sku ⊆ Sk := fun t ht =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2 (Finset.mem_insert_self k {u})⟩
  let R := Sk \ Sku
  have hRle1 : R.card ≤ 1 := by
    have := Finset.card_sdiff_of_subset hsub; dsimp only [R, Sk, Sku] at *; omega
  let W := Sku.biUnion (fun t => (t.erase k).erase u)
  -- `W.card = Sku.card ≥ 4` (map `t ↦ unique w ∈ (t.erase k).erase u` is injective!)
  have hW_ge4 : 4 ≤ W.card := by
    have hinj : ∀ t ∈ Sku, ((t.erase k).erase u).card = 1 := by
      intro t ht
      have hsub' := (Finset.mem_filter.mp ht).2
      have hkt : k ∈ t := hsub' (Finset.mem_insert_self k {u})
      have hut : u ∈ t := hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hku.symm, hut⟩),
          Finset.card_erase_of_mem hkt, hK3 t (Finset.mem_filter.mp ht).1]
    have hdisj : ∀ t₁ ∈ Sku, ∀ t₂ ∈ Sku, t₁ ≠ t₂ → Disjoint ((t₁.erase k).erase u) ((t₂.erase k).erase u) := by
      intro t₁ h1 t₂ h2 hne
      rw [Finset.disjoint_left]; intro w hw1 hw2
      obtain ⟨w₁, h1eq⟩ := Finset.card_eq_one.mp (hinj t₁ h1)
      obtain ⟨w₂, h2eq⟩ := Finset.card_eq_one.mp (hinj t₂ h2)
      have h1w : w = w₁ := Finset.mem_singleton.mp (h1eq ▸ hw1)
      have h2w : w = w₂ := Finset.mem_singleton.mp (h2eq ▸ hw2)
      have ht1 : t₁ = {k, u, w₁} := by
        have hkt := (Finset.mem_filter.mp h1).2 (Finset.mem_insert_self k {u})
        have hut := (Finset.mem_filter.mp h1).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        rw [← Finset.insert_erase hkt, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hku.symm, hut⟩), h1eq]
      have ht2 : t₂ = {k, u, w₂} := by
        have hkt := (Finset.mem_filter.mp h2).2 (Finset.mem_insert_self k {u})
        have hut := (Finset.mem_filter.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        rw [← Finset.insert_erase hkt, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hku.symm, hut⟩), h2eq]
      exact hne (by rw [ht1, ht2, ← h1w, ← h2w])
    rw [Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hdisj t₁ h1 t₂ h2 hne),
        Finset.sum_congr rfl hinj, Finset.sum_const, smul_eq_mul, mul_one]
    exact hge4
  -- Every `w ∈ W` lies in at least ONE triangle of `R` (since `{k, w}` has even degree `≥ 2`, and ONLY ONE triangle in `Sku` contains `w`!)
  have hW_in_R : ∀ w ∈ W, ∃ t ∈ R, w ∈ t := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨t₀, ht0Sku, hwt0⟩
    have hwu : w ≠ u := (Finset.mem_erase.mp hwt0).1
    have hwk : w ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hwt0).2).1
    have hwt0' : w ∈ t₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwt0).2).2
    have hkt0 : k ∈ t₀ := (Finset.mem_filter.mp ht0Sku).2 (Finset.mem_insert_self k {u})
    have ht0K : t₀ ∈ K := (Finset.mem_filter.mp ht0Sku).1
    have hge2_w : 2 ≤ (K.filter (fun t => ({k, w} : Finset (Fin 14)) ⊆ t)).card := by
      have hm : t₀ ∈ K.filter (fun t => ({k, w} : Finset (Fin 14)) ⊆ t) :=
        Finset.mem_filter.mpr ⟨ht0K, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      have hpos := Finset.card_pos.mpr ⟨t₀, hm⟩
      rcases heven {k, w} (Finset.card_pair hwk.symm) with ⟨m, hm'⟩; omega
    obtain ⟨t₁, ht1w, ht1ne0⟩ := Finset.exists_mem_ne hge2_w t₀
    have ht1K : t₁ ∈ K := (Finset.mem_filter.mp ht1w).1
    have hkw1 : ({k, w} : Finset (Fin 14)) ⊆ t₁ := (Finset.mem_filter.mp ht1w).2
    have hk1 : k ∈ t₁ := hkw1 (Finset.mem_insert_self k {w})
    have hw1 : w ∈ t₁ := hkw1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have ht1_not_Sku : t₁ ∉ Sku := by
      intro h1Sku
      have hu1 : u ∈ t₁ := (Finset.mem_filter.mp h1Sku).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      have hu0 : u ∈ t₀ := (Finset.mem_filter.mp ht0Sku).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      have hsub0 : ({k, u, w} : Finset (Fin 14)) ⊆ t₀ := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hsub1 : ({k, u, w} : Finset (Fin 14)) ⊆ t₁ := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hc3 : ({k, u, w} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hku, hwk.symm]),
            Finset.card_insert_of_notMem (by simp [hwu.symm]), Finset.card_singleton]
      have heq0 : ({k, u, w} : Finset (Fin 14)) = t₀ := Finset.eq_of_subset_of_card_le hsub0 (by rw [hc3, hK3 t₀ ht0K])
      have heq1 : ({k, u, w} : Finset (Fin 14)) = t₁ := Finset.eq_of_subset_of_card_le hsub1 (by rw [hc3, hK3 t₁ ht1K])
      exact ht1ne0 (heq1.symm.trans heq0)
    exact ⟨t₁, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht1K, hk1⟩, ht1_not_Sku⟩, hw1⟩
  -- `W ⊆ R.biUnion (fun t => t.erase k)`, whose size is `≤ R.card * 2 ≤ 2 < 4 ≤ W.card`!
  have hWsub : W ⊆ R.biUnion (fun t => t.erase k) := by
    intro w hw
    obtain ⟨t, htR, hwt⟩ := hW_in_R w hw
    rcases Finset.mem_biUnion.mp hw with ⟨_, _, hwt0⟩
    have hwk : w ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hwt0).2).1
    exact Finset.mem_biUnion.mpr ⟨t, htR, Finset.mem_erase.mpr ⟨hwk, hwt⟩⟩
  have hle : W.card ≤ 2 := by
    calc W.card ≤ (R.biUnion (fun t => t.erase k)).card := Finset.card_le_card hWsub
      _ ≤ ∑ t ∈ R, (t.erase k).card := Finset.card_biUnion_le
      _ = ∑ _t ∈ R, 2 := Finset.sum_congr rfl (fun t ht => by
          have htSk := (Finset.mem_sdiff.mp ht).1
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp htSk).2, hK3 t (Finset.mem_filter.mp htSk).1])
      _ = R.card * 2 := by simp
      _ ≤ 2 := by omega
  omega

/-- No vertex `k` with `d_K(k) ∈ {4, 5}` can contain a triangle `{a, b, c}` in its link graph
(i.e. all three triangles `{k, a, b}, {k, a, c}, {k, b, c} ∈ K` is impossible when `d_K(k) ∈ {4, 5}`!). -/
private lemma link_no_triangle_of_vdeg_four_five (K : Finset (Finset (Fin 14)))
    (hK3 : ∀ t ∈ K, t.card = 3)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    {k a b c : Fin 14} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c)
    (hk45 : (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5)
    (h1 : ({k, a, b} : Finset (Fin 14)) ∈ K)
    (h2 : ({k, a, c} : Finset (Fin 14)) ∈ K)
    (h3 : ({k, b, c} : Finset (Fin 14)) ∈ K) : False := by
  classical
  -- The remaining `1` or `2` triangles of `K.filter (k ∈ ·)` outside `{{k,a,b}, {k,a,c}, {k,b,c}}`
  -- CANNOT contain `a`, `b`, or `c` (since edges `{k,a}`, `{k,b}`, `{k,c}` already have degree `2`,
  -- and by `link_edge_deg_le_two_of_vdeg_le_five` their degree is `≤ 2`!).
  -- So those `1` or `2` triangles form a non-empty even-edge link graph with `1` or `2` edges — IMPOSSIBLE!
  let T3 : Finset (Finset (Fin 14)) := {{k, a, b}, {k, a, c}, {k, b, c}}
  have hne12 : ({k, a, b} : Finset (Fin 14)) ≠ {k, a, c} := fun h => by
    have : b ∈ ({k, a, c} : Finset (Fin 14)) := h ▸ by simp
    simp [hkb.symm, hab.symm, hbc] at this
  have hne13 : ({k, a, b} : Finset (Fin 14)) ≠ {k, b, c} := fun h => by
    have : a ∈ ({k, b, c} : Finset (Fin 14)) := h ▸ by simp
    simp [hka.symm, hab, hac] at this
  have hne23 : ({k, a, c} : Finset (Fin 14)) ≠ {k, b, c} := fun h => by
    have : a ∈ ({k, b, c} : Finset (Fin 14)) := h ▸ by simp
    simp [hka.symm, hab, hac] at this
  have hT3card : T3.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hT3sub : T3 ⊆ K.filter (fun t => k ∈ t) := by
    intro t ht; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
  let R := (K.filter (fun t => k ∈ t)) \ T3
  have hRcard : R.card = 1 ∨ R.card = 2 := by
    have := Finset.card_sdiff_of_subset hT3sub; dsimp only [R] at *; omega
  have hR_avoid : ∀ t ∈ R, a ∉ t ∧ b ∉ t ∧ c ∉ t := by
    intro t ht
    have htSk := (Finset.mem_sdiff.mp ht).1
    have htNot := (Finset.mem_sdiff.mp ht).2
    have htK := (Finset.mem_filter.mp htSk).1
    have hkt := (Finset.mem_filter.mp htSk).2
    have hk5 : (K.filter (fun t => k ∈ t)).card ≤ 5 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro hat
      have hsub3 : ({ {k, a, b}, {k, a, c}, t } : Finset (Finset (Fin 14))) ⊆
          K.filter (fun s => ({k, a} : Finset (Fin 14)) ⊆ s) := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h1, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
        · exact Finset.mem_filter.mpr ⟨h2, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
        · exact Finset.mem_filter.mpr ⟨htK, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      have hne1 : ({k, a, b} : Finset (Fin 14)) ≠ t := fun h => htNot (by rw [← h]; simp [T3])
      have hne2 : ({k, a, c} : Finset (Fin 14)) ≠ t := fun h => htNot (by rw [← h]; simp [T3])
      have h3le := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne1]),
          Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton] at h3le
      have hle2 := link_edge_deg_le_two_of_vdeg_le_five K hK3 heven hka hk5; omega
    · intro hbt
      have hsub3 : ({ {k, a, b}, {k, b, c}, t } : Finset (Finset (Fin 14))) ⊆
          K.filter (fun s => ({k, b} : Finset (Fin 14)) ⊆ s) := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h1, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
        · exact Finset.mem_filter.mpr ⟨h3, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
        · exact Finset.mem_filter.mpr ⟨htK, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      have hne1 : ({k, a, b} : Finset (Fin 14)) ≠ t := fun h => htNot (by rw [← h]; simp [T3])
      have hne3 : ({k, b, c} : Finset (Fin 14)) ≠ t := fun h => htNot (by rw [← h]; simp [T3])
      have h3le := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hne13, hne1]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton] at h3le
      have hle2 := link_edge_deg_le_two_of_vdeg_le_five K hK3 heven hkb hk5; omega
    · intro hct
      have hsub3 : ({ {k, a, c}, {k, b, c}, t } : Finset (Finset (Fin 14))) ⊆
          K.filter (fun s => ({k, c} : Finset (Fin 14)) ⊆ s) := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h2, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
        · exact Finset.mem_filter.mpr ⟨h3, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
        · exact Finset.mem_filter.mpr ⟨htK, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      have hne2 : ({k, a, c} : Finset (Fin 14)) ≠ t := fun h => htNot (by rw [← h]; simp [T3])
      have hne3 : ({k, b, c} : Finset (Fin 14)) ≠ t := fun h => htNot (by rw [← h]; simp [T3])
      have h3le := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hne23, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton] at h3le
      have hle2 := link_edge_deg_le_two_of_vdeg_le_five K hK3 heven hkc hk5; omega
  -- Now apply `link_edges_ne_one_two` to `R` (every `{k, u}` in `R` avoids `T3`, so has the SAME even degree as in `K`!)
  -- Simpler: pick `t₀ ∈ R`, `t₀ = {k, u, v}` with `u, v ∉ {a, b, c}` -> `{k, u}` and `{k, v}` each have degree `≥ 2` in `R`,
  -- giving `≥ 3` triangles in `R`, contradicting `R.card ∈ {1, 2}`!
  obtain ⟨t₀, ht0R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have ht0K : t₀ ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht0R).1).1
  have hk0 : k ∈ t₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht0R).1).2
  have hav0 := hR_avoid t₀ ht0R
  obtain ⟨u, v, huv, h0eq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hk0, hK3 t₀ ht0K] : (t₀.erase k).card = 2)
  have hu0 : u ∈ t₀.erase k := h0eq ▸ Finset.mem_insert_self u {v}
  have hv0 : v ∈ t₀.erase k := h0eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hku : k ≠ u := (Finset.mem_erase.mp hu0).1.symm
  have hkv : k ≠ v := (Finset.mem_erase.mp hv0).1.symm
  have ht0_eq : t₀ = {k, u, v} := by rw [← Finset.insert_erase hk0, h0eq]
  have hu_not : u ∉ ({a, b, c} : Finset (Fin 14)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl)
    · exact hav0.1 (Finset.mem_erase.mp hu0).2
    · exact hav0.2.1 (Finset.mem_erase.mp hu0).2
    · exact hav0.2.2 (Finset.mem_erase.mp hu0).2
  have hv_not : v ∉ ({a, b, c} : Finset (Fin 14)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl)
    · exact hav0.1 (Finset.mem_erase.mp hv0).2
    · exact hav0.2.1 (Finset.mem_erase.mp hv0).2
    · exact hav0.2.2 (Finset.mem_erase.mp hv0).2
  -- Any `t ∈ K` containing `{k, u}` cannot lie in `T3` (since `u ∉ {k, a, b, c}`), so lies in `R`!
  have hku_sub_R : K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t) ⊆ R := by
    intro t ht; refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
      (Finset.mem_filter.mp ht).2 (Finset.mem_insert_self k {u})⟩, ?_⟩
    intro htT3; have hut := (Finset.mem_filter.mp ht).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at htT3
    rcases htT3 with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hut; rcases hut with rfl | rfl | rfl) <;>
      first | exact hku rfl | exact hu_not (by simp)
  have hkv_sub_R : K.filter (fun t => ({k, v} : Finset (Fin 14)) ⊆ t) ⊆ R := by
    intro t ht; refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
      (Finset.mem_filter.mp ht).2 (Finset.mem_insert_self k {v})⟩, ?_⟩
    intro htT3; have hvt := (Finset.mem_filter.mp ht).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at htT3
    rcases htT3 with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hvt; rcases hvt with rfl | rfl | rfl) <;>
      first | exact hkv rfl | exact hv_not (by simp)
  have hge2_u : 2 ≤ (K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)).card := by
    have hm : t₀ ∈ K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨ht0K, by rw [ht0_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
    rcases heven {k, u} (Finset.card_pair hku) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t₀, hm⟩; omega
  obtain ⟨t₁, ht1u, ht1ne0⟩ := Finset.exists_mem_ne hge2_u t₀
  have hge2_v : 2 ≤ (K.filter (fun t => ({k, v} : Finset (Fin 14)) ⊆ t)).card := by
    have hm : t₀ ∈ K.filter (fun t => ({k, v} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨ht0K, by rw [ht0_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
    rcases heven {k, v} (Finset.card_pair hkv) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t₀, hm⟩; omega
  obtain ⟨t₂, ht2v, ht2ne0⟩ := Finset.exists_mem_ne hge2_v t₀
  have ht2ne1 : t₂ ≠ t₁ := by
    intro hEq; rw [hEq] at ht2v
    have hsub1 : ({k, u, v} : Finset (Fin 14)) ⊆ t₁ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (Finset.mem_filter.mp ht1u).2 (by simp)
      · exact (Finset.mem_filter.mp ht1u).2 (by simp)
      · exact (Finset.mem_filter.mp ht2v).2 (by simp)
    have hc3 : ({k, u, v} : Finset (Fin 14)).card = 3 := by rw [← ht0_eq, hK3 t₀ ht0K]
    have heq : ({k, u, v} : Finset (Fin 14)) = t₁ :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [hc3, hK3 t₁ (Finset.mem_filter.mp ht1u).1])
    exact ht1ne0 (heq.symm.trans ht0_eq.symm)
  have hsubR3 : ({t₀, t₁, t₂} : Finset (Finset (Fin 14))) ⊆ R := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ht0R
    · exact hku_sub_R ht1u
    · exact hkv_sub_R ht2v
  have hle := Finset.card_le_card hsubR3
  rw [Finset.card_insert_of_notMem (by simp [ht1ne0.symm, ht2ne0.symm]),
      Finset.card_insert_of_notMem (by simp [ht2ne1.symm]), Finset.card_singleton] at hle
  omega

/-- No edge `e` of `K` can have degree `≥ 6` when every vertex of `e` has `d_K(v) ≤ 7`!
(In a simple even-degree link graph with `≤ 7` edges, a degree-`6` vertex has `6` neighbors each
needing `≥ 1` extra edge, forcing `≥ 6 + 6/2 = 9 > 7` edges!) -/
private lemma link_edge_deg_le_four_of_vdeg_le_seven (K : Finset (Finset (Fin 14)))
    (hK3 : ∀ t ∈ K, t.card = 3)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    {k u : Fin 14} (hku : k ≠ u)
    (hk7 : (K.filter (fun t => k ∈ t)).card ≤ 7) :
    (K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)).card ≤ 4 := by
  classical
  by_contra hgt; push_neg at hgt
  have hge6 : 6 ≤ (K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)).card := by
    rcases heven {k, u} (Finset.card_pair hku) with ⟨m, hm⟩; omega
  let Sk := K.filter (fun t => k ∈ t)
  let Sku := K.filter (fun t => ({k, u} : Finset (Fin 14)) ⊆ t)
  have hsub : Sku ⊆ Sk := fun t ht =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2 (Finset.mem_insert_self k {u})⟩
  let R := Sk \ Sku
  have hRle1 : R.card ≤ 1 := by
    have := Finset.card_sdiff_of_subset hsub; dsimp only [R, Sk, Sku] at *; omega
  let W := Sku.biUnion (fun t => (t.erase k).erase u)
  have hW_ge6 : 6 ≤ W.card := by
    have hinj : ∀ t ∈ Sku, ((t.erase k).erase u).card = 1 := by
      intro t ht
      have hsub' := (Finset.mem_filter.mp ht).2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hku.symm, hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))⟩),
          Finset.card_erase_of_mem (hsub' (Finset.mem_insert_self k {u})), hK3 t (Finset.mem_filter.mp ht).1]
    have hdisj : ∀ t₁ ∈ Sku, ∀ t₂ ∈ Sku, t₁ ≠ t₂ → Disjoint ((t₁.erase k).erase u) ((t₂.erase k).erase u) := by
      intro t₁ h1 t₂ h2 hne; rw [Finset.disjoint_left]; intro w hw1 hw2
      obtain ⟨w₁, h1eq⟩ := Finset.card_eq_one.mp (hinj t₁ h1)
      obtain ⟨w₂, h2eq⟩ := Finset.card_eq_one.mp (hinj t₂ h2)
      have h1w : w = w₁ := Finset.mem_singleton.mp (h1eq ▸ hw1)
      have h2w : w = w₂ := Finset.mem_singleton.mp (h2eq ▸ hw2)
      have ht1 : t₁ = {k, u, w₁} := by
        rw [← Finset.insert_erase ((Finset.mem_filter.mp h1).2 (Finset.mem_insert_self k {u})),
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hku.symm, (Finset.mem_filter.mp h1).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))⟩), h1eq]
      have ht2 : t₂ = {k, u, w₂} := by
        rw [← Finset.insert_erase ((Finset.mem_filter.mp h2).2 (Finset.mem_insert_self k {u})),
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hku.symm, (Finset.mem_filter.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))⟩), h2eq]
      exact hne (by rw [ht1, ht2, ← h1w, ← h2w])
    rw [Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hdisj t₁ h1 t₂ h2 hne),
        Finset.sum_congr rfl hinj, Finset.sum_const, smul_eq_mul, mul_one]
    exact hge6
  have hWsub : W ⊆ R.biUnion (fun t => t.erase k) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨t₀, ht0Sku, hwt0⟩
    have hwu : w ≠ u := (Finset.mem_erase.mp hwt0).1
    have hwk : w ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hwt0).2).1
    have hwt0' : w ∈ t₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwt0).2).2
    have hkt0 : k ∈ t₀ := (Finset.mem_filter.mp ht0Sku).2 (Finset.mem_insert_self k {u})
    have ht0K : t₀ ∈ K := (Finset.mem_filter.mp ht0Sku).1
    have hge2_w : 2 ≤ (K.filter (fun t => ({k, w} : Finset (Fin 14)) ⊆ t)).card := by
      have hm : t₀ ∈ K.filter (fun t => ({k, w} : Finset (Fin 14)) ⊆ t) :=
        Finset.mem_filter.mpr ⟨ht0K, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      rcases heven {k, w} (Finset.card_pair hwk.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t₀, hm⟩; omega
    obtain ⟨t₁, ht1w, ht1ne0⟩ := Finset.exists_mem_ne hge2_w t₀
    have ht1K : t₁ ∈ K := (Finset.mem_filter.mp ht1w).1
    have hkw1 := (Finset.mem_filter.mp ht1w).2
    have ht1_not_Sku : t₁ ∉ Sku := by
      intro h1Sku
      have hu1 := (Finset.mem_filter.mp h1Sku).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      have hu0 := (Finset.mem_filter.mp ht0Sku).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      have hc3 : ({k, u, w} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hku, hwk.symm]),
            Finset.card_insert_of_notMem (by simp [hwu.symm]), Finset.card_singleton]
      have heq0 : ({k, u, w} : Finset (Fin 14)) = t₀ := Finset.eq_of_subset_of_card_le
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by rw [hc3, hK3 t₀ ht0K])
      have heq1 : ({k, u, w} : Finset (Fin 14)) = t₁ := Finset.eq_of_subset_of_card_le
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hkw1 (by simp)
            · exact hu1
            · exact hkw1 (by simp)) (by rw [hc3, hK3 t₁ ht1K])
      exact ht1ne0 (heq1.symm.trans heq0)
    exact Finset.mem_biUnion.mpr ⟨t₁,
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht1K, hkw1 (Finset.mem_insert_self k {w})⟩, ht1_not_Sku⟩,
      Finset.mem_erase.mpr ⟨hwk, hkw1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))⟩⟩
  have hle : W.card ≤ 2 := by
    calc W.card ≤ (R.biUnion (fun t => t.erase k)).card := Finset.card_le_card hWsub
      _ ≤ ∑ t ∈ R, (t.erase k).card := Finset.card_biUnion_le
      _ = R.card * 2 := by
        rw [Finset.sum_congr rfl (fun t ht => by
          have htSk := (Finset.mem_sdiff.mp ht).1
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp htSk).2, hK3 t (Finset.mem_filter.mp htSk).1]),
          Finset.sum_const, smul_eq_mul]
      _ ≤ 2 := by omega
  omega

set_option maxHeartbeats 800000 in
/-- Step 1 of SNTC topological collapse: at most one vertex of `tstar` has degree `3`. -/
private lemma sntc_u3_le_one
    (K : Finset (Finset (Fin 14))) (tstar : Finset (Fin 14))
    (V12 : Finset (Fin 14))
    (hts3 : tstar.card = 3) (htsK : tstar ∈ K)
    (hK3 : ∀ t ∈ K, t.card = 3) (hKV12 : ∀ t ∈ K, t ⊆ V12)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    (hdeg_out : ∀ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 0 ∨
      (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5) :
    (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 3)).card ≤ 1 := by
  classical
  let dK : Fin 14 → ℕ := fun k => (K.filter (fun t => k ∈ t)).card
  let degE : Finset (Fin 14) → ℕ := fun e => (K.filter (fun t => e ⊆ t)).card
  have hact_out : ∀ x ∈ V12 \ tstar, ∀ t ∈ K, x ∈ t → dK x = 4 ∨ dK x = 5 := by
    intro x hx t ht hxt
    have hpos : 0 < dK x := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hxt⟩⟩
    dsimp only [dK] at hpos ⊢
    rcases hdeg_out x hx with h0 | h4 | h5
    · omega
    · exact Or.inl h4
    · exact Or.inr h5
  change (tstar.filter (fun k => dK k = 3)).card ≤ 1
  by_contra hgt; push_neg at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  have ha_ts : a ∈ tstar := (Finset.mem_filter.mp ha).1
  have hb_ts : b ∈ tstar := (Finset.mem_filter.mp hb).1
  have hda3 : dK a = 3 := (Finset.mem_filter.mp ha).2
  have hdb3 : dK b = 3 := (Finset.mem_filter.mp hb).2
  have hrem1 : ((tstar.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb_ts⟩),
        Finset.card_erase_of_mem ha_ts, hts3]
  obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hrem1
  have hc_m : c ∈ (tstar.erase a).erase b := hcEq ▸ Finset.mem_singleton_self c
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_m).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_m).2).1
  have hc_ts : c ∈ tstar := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_m).2).2
  have hts_eq : tstar = {a, b, c} := by
    rw [← Finset.insert_erase ha_ts, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb_ts⟩), hcEq]
  -- Edge `{a, b}` has even degree `≥ 2`, giving `t₁ ∈ K` with `{a, b} ⊆ t₁`, `t₁ ≠ tstar`!
  have hab_ge2 : 2 ≤ degE {a, b} := by
    have hm : tstar ∈ K.filter (fun t => ({a, b} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp⟩
    rcases heven {a, b} (Finset.card_pair hab) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨tstar, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₁, ht1m, ht1ne⟩ := Finset.exists_mem_ne hab_ge2 tstar
  have ht1K := (Finset.mem_filter.mp ht1m).1
  have hab1 := (Finset.mem_filter.mp ht1m).2
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hab1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩),
        Finset.card_erase_of_mem (hab1 (Finset.mem_insert_self a {b})), hK3 t₁ ht1K] : ((t₁.erase a).erase b).card = 1)
  have hxm : x ∈ (t₁.erase a).erase b := hxEq ▸ Finset.mem_singleton_self x
  have hxb : x ≠ b := (Finset.mem_erase.mp hxm).1
  have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hxm).2).1
  have hxt1 : x ∈ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hxm).2).2
  have ht1_eq : t₁ = {a, b, x} := by
    rw [← Finset.insert_erase (hab1 (Finset.mem_insert_self a {b})),
        ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hab1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩), hxEq]
  have hxc : x ≠ c := fun h => ht1ne (by rw [ht1_eq, hts_eq, h])
  have hx_out : x ∈ V12 \ tstar := Finset.mem_sdiff.mpr ⟨hKV12 t₁ ht1K hxt1, by rw [hts_eq]; simp [hxa, hxb, hxc]⟩
  -- At `a` (`dK a = 3`), edge `{a, x}` has degree `≥ 2`, giving `t₂ ≠ t₁` containing `{a, x}`!
  -- Also `t₂ ≠ tstar` (since `x ∉ tstar`), and `{a, c}` has degree `≥ 2`, giving `t₃ ≠ tstar` containing `{a, c}`!
  -- Since `dK a = 3`, `K.filter (a ∈ ·) = {tstar, t₁, t₂}`, so `t₃ = t₂` (`c ∈ t₂`), hence `t₂ = {a, c, x} ∈ K`!
  have hax_ge2 : 2 ≤ degE {a, x} := by
    have hm : t₁ ∈ K.filter (fun t => ({a, x} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨ht1K, by rw [ht1_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
    rcases heven {a, x} (Finset.card_pair hxa.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t₁, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₂, ht2m, ht2ne1⟩ := Finset.exists_mem_ne hax_ge2 t₁
  have ht2K := (Finset.mem_filter.mp ht2m).1
  have hax2 := (Finset.mem_filter.mp ht2m).2
  have ht2ne0 : t₂ ≠ tstar := fun h => by
    have : x ∈ tstar := h ▸ hax2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
    exact (Finset.mem_sdiff.mp hx_out).2 this
  have hSaEq : K.filter (fun t => a ∈ t) = {tstar, t₁, t₂} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨htsK, ha_ts⟩
      · exact Finset.mem_filter.mpr ⟨ht1K, hab1 (Finset.mem_insert_self a {b})⟩
      · exact Finset.mem_filter.mpr ⟨ht2K, hax2 (Finset.mem_insert_self a {x})⟩
    · change dK a ≤ _; rw [hda3, Finset.card_insert_of_notMem (by simp [ht1ne.symm, ht2ne0.symm]),
          Finset.card_insert_of_notMem (by simp [ht2ne1.symm]), Finset.card_singleton]
  have hac_ge2 : 2 ≤ degE {a, c} := by
    have hm : tstar ∈ K.filter (fun t => ({a, c} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
    rcases heven {a, c} (Finset.card_pair hca.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨tstar, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₃, ht3m, ht3ne0⟩ := Finset.exists_mem_ne hac_ge2 tstar
  have ht3Sa : t₃ ∈ K.filter (fun t => a ∈ t) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht3m).1, (Finset.mem_filter.mp ht3m).2 (Finset.mem_insert_self a {c})⟩
  rw [hSaEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht3Sa
  have ht3eq2 : t₃ = t₂ := by
    rcases ht3Sa with h | h | h
    · exact absurd h ht3ne0
    · exfalso; have hc1 : c ∈ t₁ := h ▸ (Finset.mem_filter.mp ht3m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      rw [ht1_eq] at hc1; simp [hca, hcb, hxc.symm] at hc1
    · exact h
  have hc2 : c ∈ t₂ := ht3eq2 ▸ (Finset.mem_filter.mp ht3m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have ht2_eq : t₂ = {a, c, x} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hax2 (by simp)
      · exact hc2
      · exact hax2 (by simp)
    · rw [hK3 t₂ ht2K, Finset.card_insert_of_notMem (by simp [hca.symm, hxa.symm]),
          Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton]
  -- Symmetrically at `b` (`dK b = 3`), `{b, c, x} ∈ K`!
  have hbx_ge2 : 2 ≤ degE {b, x} := by
    have hm : t₁ ∈ K.filter (fun t => ({b, x} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨ht1K, by rw [ht1_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
    rcases heven {b, x} (Finset.card_pair hxb.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t₁, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₄, ht4m, ht4ne1⟩ := Finset.exists_mem_ne hbx_ge2 t₁
  have ht4K := (Finset.mem_filter.mp ht4m).1
  have hbx4 := (Finset.mem_filter.mp ht4m).2
  have ht4ne0 : t₄ ≠ tstar := fun h => by
    have : x ∈ tstar := h ▸ hbx4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
    exact (Finset.mem_sdiff.mp hx_out).2 this
  have hSbEq : K.filter (fun t => b ∈ t) = {tstar, t₁, t₄} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨htsK, hb_ts⟩
      · exact Finset.mem_filter.mpr ⟨ht1K, hab1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
      · exact Finset.mem_filter.mpr ⟨ht4K, hbx4 (Finset.mem_insert_self b {x})⟩
    · change dK b ≤ _; rw [hdb3, Finset.card_insert_of_notMem (by simp [ht1ne.symm, ht4ne0.symm]),
          Finset.card_insert_of_notMem (by simp [ht4ne1.symm]), Finset.card_singleton]
  have hbc_ge2 : 2 ≤ degE {b, c} := by
    have hm : tstar ∈ K.filter (fun t => ({b, c} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
    rcases heven {b, c} (Finset.card_pair hcb.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨tstar, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₅, ht5m, ht5ne0⟩ := Finset.exists_mem_ne hbc_ge2 tstar
  have ht5Sb : t₅ ∈ K.filter (fun t => b ∈ t) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht5m).1, (Finset.mem_filter.mp ht5m).2 (Finset.mem_insert_self b {c})⟩
  rw [hSbEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht5Sb
  have ht5eq4 : t₅ = t₄ := by
    rcases ht5Sb with h | h | h
    · exact absurd h ht5ne0
    · exfalso; have hc1 : c ∈ t₁ := h ▸ (Finset.mem_filter.mp ht5m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      rw [ht1_eq] at hc1; simp [hca, hcb, hxc.symm] at hc1
    · exact h
  have hc4 : c ∈ t₄ := ht5eq4 ▸ (Finset.mem_filter.mp ht5m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have ht4_eq : t₄ = {b, c, x} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hbx4 (by simp)
      · exact hc4
      · exact hbx4 (by simp)
    · rw [hK3 t₄ ht4K, Finset.card_insert_of_notMem (by simp [hcb.symm, hxb.symm]),
          Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton]
  -- Now `x ∈ V12 \ tstar` has `{x, a, b}, {x, a, c}, {x, b, c} ∈ K` -> contradicts `link_no_triangle_of_vdeg_four_five`!
  have h1x : ({x, a, b} : Finset (Fin 14)) ∈ K := by
    have : ({x, a, b} : Finset (Fin 14)) = t₁ := by rw [ht1_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact ht1K
  have h2x : ({x, a, c} : Finset (Fin 14)) ∈ K := by
    have : ({x, a, c} : Finset (Fin 14)) = t₂ := by rw [ht2_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact ht2K
  have h3x : ({x, b, c} : Finset (Fin 14)) ∈ K := by
    have : ({x, b, c} : Finset (Fin 14)) = t₄ := by rw [ht4_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact ht4K
  exact link_no_triangle_of_vdeg_four_five K hK3 heven hab hca.symm hcb.symm hxa hxb hxc
    (hact_out x hx_out t₁ ht1K hxt1) h1x h2x h3x

set_option maxHeartbeats 1200000 in
/-- Step 2 of SNTC topological collapse: at most one edge of `tstar` has degree `4`. -/
private lemma sntc_E4_le_one
    (K : Finset (Finset (Fin 14))) (tstar : Finset (Fin 14))
    (V12 : Finset (Fin 14))
    (hts3 : tstar.card = 3) (htsK : tstar ∈ K)
    (hK3 : ∀ t ∈ K, t.card = 3) (hKV12 : ∀ t ∈ K, t ⊆ V12)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    (hdeg_in : ∀ k ∈ tstar, (K.filter (fun t => k ∈ t)).card = 3 ∨
      (K.filter (fun t => k ∈ t)).card = 6 ∨ (K.filter (fun t => k ∈ t)).card = 7)
    (hdeg_out : ∀ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 0 ∨
      (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5) :
    ((Finset.powersetCard 2 tstar).filter (fun e => (K.filter (fun t => e ⊆ t)).card = 4)).card ≤ 1 := by
  classical
  let dK : Fin 14 → ℕ := fun k => (K.filter (fun t => k ∈ t)).card
  let degE : Finset (Fin 14) → ℕ := fun e => (K.filter (fun t => e ⊆ t)).card
  let E4set := (Finset.powersetCard 2 tstar).filter (fun e => degE e = 4)
  have hact_out : ∀ x ∈ V12 \ tstar, ∀ t ∈ K, x ∈ t → dK x = 4 ∨ dK x = 5 := by
    intro x hx t ht hxt
    have hpos : 0 < dK x := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hxt⟩⟩
    dsimp only [dK] at hpos ⊢
    rcases hdeg_out x hx with h0 | h4 | h5
    · omega
    · exact Or.inl h4
    · exact Or.inr h5
  have hedge_in_le4 : ∀ u v : Fin 14, u ≠ v → u ∈ tstar → degE {u, v} ≤ 4 := by
    intro u v huv hu
    have hu7 : dK u ≤ 7 := by dsimp only [dK]; rcases hdeg_in u hu with h | h | h <;> omega
    exact link_edge_deg_le_four_of_vdeg_le_seven K hK3 heven huv hu7
  change E4set.card ≤ 1
  by_contra hgt; push_neg at hgt
  obtain ⟨e₁, he1, e₂, he2, he12⟩ := Finset.one_lt_card.mp hgt
  have he1s := Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1
  have he2s := Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1
  -- Two distinct 2-subsets of a 3-set `tstar` MUST share 1 vertex `a`, with `e₁ = {a, b}`, `e₂ = {a, c}`, `tstar = {a, b, c}`!
  have hinter1 : (e₁ ∩ e₂).card = 1 := by
    have hun := Finset.card_union_add_card_inter e₁ e₂
    have hsub : e₁ ∪ e₂ ⊆ tstar := Finset.union_subset he1s.1 he2s.1
    have hle3 : (e₁ ∪ e₂).card ≤ 3 := hts3 ▸ Finset.card_le_card hsub
    have hc1 := he1s.2
    have hc2 := he2s.2
    have hle2 : (e₁ ∩ e₂).card ≤ 2 := hc1 ▸ Finset.card_le_card Finset.inter_subset_left
    have hne2 : (e₁ ∩ e₂).card ≠ 2 := by
      intro h2
      have h1eq : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2eq : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact he12 (h1eq.symm.trans h2eq)
    omega
  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hinter1
  have ha1 : a ∈ e₁ := (Finset.mem_inter.mp (haEq ▸ Finset.mem_singleton_self a)).1
  have ha2 : a ∈ e₂ := (Finset.mem_inter.mp (haEq ▸ Finset.mem_singleton_self a)).2
  obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha1, he1s.2] : (e₁.erase a).card = 1)
  obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha2, he2s.2] : (e₂.erase a).card = 1)
  have hba : b ≠ a := (Finset.mem_erase.mp (hbEq ▸ Finset.mem_singleton_self b)).1
  have hca : c ≠ a := (Finset.mem_erase.mp (hcEq ▸ Finset.mem_singleton_self c)).1
  have he1_eq : e₁ = {a, b} := by rw [← Finset.insert_erase ha1, hbEq]
  have he2_eq : e₂ = {a, c} := by rw [← Finset.insert_erase ha2, hcEq]
  have hbc : b ≠ c := fun h => he12 (by rw [he1_eq, he2_eq, h])
  have ha_ts : a ∈ tstar := he1s.1 ha1
  have hb_ts : b ∈ tstar := he1s.1 (he1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hc_ts : c ∈ tstar := he2s.1 (he2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hts_eq : tstar = {a, b, c} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hts3, Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hdeg_ab : degE {a, b} = 4 := he1_eq ▸ (Finset.mem_filter.mp he1).2
  have hdeg_ac : degE {a, c} = 4 := he2_eq ▸ (Finset.mem_filter.mp he2).2
  -- At `a`: `Sab := K.filter ({a,b} ⊆ ·)` (size 4) and `Sac := K.filter ({a,c} ⊆ ·)` (size 4) intersect ONLY in `{tstar}`!
  -- So `Sab ∪ Sac` ALREADY has `4 + 4 - 1 = 7` triangles, forcing `dK a = 7` and `K.filter (a ∈ ·) = Sab ∪ Sac`!
  let Sab := K.filter (fun t => ({a, b} : Finset (Fin 14)) ⊆ t)
  let Sac := K.filter (fun t => ({a, c} : Finset (Fin 14)) ⊆ t)
  have hinter_ts : Sab ∩ Sac = {tstar} := by
    ext t; simp only [Sab, Sac, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨htK, hab'⟩, ⟨_, hac'⟩⟩
      symm; apply Finset.eq_of_subset_of_card_le
      · rw [hts_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact hab' (Finset.mem_insert_self a {b})
        · rw [hz]; exact hab' (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        · rw [hz]; exact hac' (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      · rw [hK3 t htK, hts3]
    · rintro rfl; refine ⟨⟨htsK, ?_⟩, ⟨htsK, ?_⟩⟩ <;>
        (rw [hts_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp)
  have hSa_eq : K.filter (fun t => a ∈ t) = Sab ∪ Sac := by
    have hun7 : (Sab ∪ Sac).card = 7 := by
      have := Finset.card_union_add_card_inter Sab Sac
      rw [hinter_ts, Finset.card_singleton] at this
      change Sab.card = 4 at hdeg_ab; change Sac.card = 4 at hdeg_ac; omega
    have hsub : Sab ∪ Sac ⊆ K.filter (fun t => a ∈ t) := by
      intro t ht; rcases Finset.mem_union.mp ht with h | h
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2 (Finset.mem_insert_self a {b})⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2 (Finset.mem_insert_self a {c})⟩
    have ha7 : (K.filter (fun t => a ∈ t)).card ≤ 7 := by rcases hdeg_in a ha_ts with h | h | h <;> omega
    symm; exact Finset.eq_of_subset_of_card_le hsub (by omega)
  -- The 3 triangles of `Sab.erase tstar` give 3 distinct vertices `X = {x₁, x₂, x₃} ⊆ V12 \ tstar`!
  -- Since `K.filter (a ∈ ·) = Sab ∪ Sac` and every `{a, x}` has even degree `≥ 2`, EVERY `x ∈ X` MUST also lie in `Sac`!
  -- Thus `K` contains `{a, b, x_r}` AND `{a, c, x_r}` for `r = 1, 2, 3`, and NO `{b, c, x_r}` can lie in `K`!
  have hSab_er3 : (Sab.erase tstar).card = 3 := by
    have hm : tstar ∈ Sab := Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
    rw [Finset.card_erase_of_mem hm]; exact by change Sab.card = 4 at hdeg_ab; omega
  let X : Finset (Fin 14) := (Sab.erase tstar).biUnion (fun t => (t.erase a).erase b)
  have hX3 : X.card = 3 := by
    have hinj : ∀ t ∈ Sab.erase tstar, ((t.erase a).erase b).card = 1 := by
      intro t ht; have htS := (Finset.mem_erase.mp ht).2
      have hsub' := (Finset.mem_filter.mp htS).2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩),
          Finset.card_erase_of_mem (hsub' (Finset.mem_insert_self a {b})), hK3 t (Finset.mem_filter.mp htS).1]
    have hdisj : ∀ t₁ ∈ Sab.erase tstar, ∀ t₂ ∈ Sab.erase tstar, t₁ ≠ t₂ →
        Disjoint ((t₁.erase a).erase b) ((t₂.erase a).erase b) := by
      intro t₁ h1 t₂ h2 hne; rw [Finset.disjoint_left]; intro w hw1 hw2
      obtain ⟨w₁, h1eq⟩ := Finset.card_eq_one.mp (hinj t₁ h1)
      obtain ⟨w₂, h2eq⟩ := Finset.card_eq_one.mp (hinj t₂ h2)
      have h1w : w = w₁ := Finset.mem_singleton.mp (h1eq ▸ hw1)
      have h2w : w = w₂ := Finset.mem_singleton.mp (h2eq ▸ hw2)
      have ht1 : t₁ = {a, b, w₁} := by
        have hs := (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2
        rw [← Finset.insert_erase (hs (Finset.mem_insert_self a {b})),
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hba, hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩), h1eq]
      have ht2 : t₂ = {a, b, w₂} := by
        have hs := (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
        rw [← Finset.insert_erase (hs (Finset.mem_insert_self a {b})),
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hba, hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩), h2eq]
      exact hne (by rw [ht1, ht2, ← h1w, ← h2w])
    rw [Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hdisj t₁ h1 t₂ h2 hne),
        Finset.sum_congr rfl hinj, Finset.sum_const, smul_eq_mul, mul_one, hSab_er3]
  have hX_props : ∀ x ∈ X, x ∈ V12 \ tstar ∧ ({a, b, x} : Finset (Fin 14)) ∈ K ∧
      ({a, c, x} : Finset (Fin 14)) ∈ K ∧ ({b, c, x} : Finset (Fin 14)) ∉ K := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨t, htEr, hxt⟩
    have htne : t ≠ tstar := (Finset.mem_erase.mp htEr).1
    have htSab : t ∈ Sab := (Finset.mem_erase.mp htEr).2
    have htK := (Finset.mem_filter.mp htSab).1
    have hab_t := (Finset.mem_filter.mp htSab).2
    have hxb : x ≠ b := (Finset.mem_erase.mp hxt).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hxt).2).1
    have hx_in_t : x ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hxt).2).2
    have ht_eq : t = {a, b, x} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact hab_t (Finset.mem_insert_self a {b})
        · rw [hz]; exact hab_t (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        · rw [hz]; exact hx_in_t
      · rw [hK3 t htK, Finset.card_insert_of_notMem (by simp [hba.symm, hxa.symm]),
            Finset.card_insert_of_notMem (by simp [hxb.symm]), Finset.card_singleton]
    have hxc : x ≠ c := fun h => htne (by rw [ht_eq, hts_eq, h])
    have hx_out : x ∈ V12 \ tstar := Finset.mem_sdiff.mpr ⟨hKV12 t htK hx_in_t, by rw [hts_eq]; simp [hxa, hxb, hxc]⟩
    have habxK : ({a, b, x} : Finset (Fin 14)) ∈ K := ht_eq ▸ htK
    -- Edge `{a, x}` has even degree `≥ 2`, giving `t' ∈ K.filter (a ∈ ·) = Sab ∪ Sac` with `t' ≠ t`, `x ∈ t'`!
    have hax_ge2 : 2 ≤ degE {a, x} := by
      have hm : t ∈ K.filter (fun s => ({a, x} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨htK, by rw [ht_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
      rcases heven {a, x} (Finset.card_pair hxa.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t, hm⟩; dsimp only [degE]; omega
    obtain ⟨t', ht'm, ht'ne⟩ := Finset.exists_mem_ne hax_ge2 t
    have ht'K := (Finset.mem_filter.mp ht'm).1
    have hax' := (Finset.mem_filter.mp ht'm).2
    have ht'Sa : t' ∈ K.filter (fun s => a ∈ s) := Finset.mem_filter.mpr ⟨ht'K, hax' (Finset.mem_insert_self a {x})⟩
    rw [hSa_eq, Finset.mem_union] at ht'Sa
    have ht'Sac : t' ∈ Sac := by
      rcases ht'Sa with h1 | h2
      · exfalso; have hb' := (Finset.mem_filter.mp h1).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hsub' : ({a, b, x} : Finset (Fin 14)) ⊆ t' := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz
          · rw [hz]; exact hax' (Finset.mem_insert_self a {x})
          · rw [hz]; exact hb'
          · rw [hz]; exact hax' (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
        have hc3 : ({a, b, x} : Finset (Fin 14)).card = 3 := by rw [← ht_eq, hK3 t htK]
        have heq : ({a, b, x} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le hsub' (by rw [hc3, hK3 t' ht'K])
        exact ht'ne (heq.symm.trans ht_eq.symm)
      · exact h2
    have hacxK : ({a, c, x} : Finset (Fin 14)) ∈ K := by
      have hsub' : ({a, c, x} : Finset (Fin 14)) ⊆ t' := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact hax' (Finset.mem_insert_self a {x})
        · rw [hz]; exact (Finset.mem_filter.mp ht'Sac).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
        · rw [hz]; exact hax' (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      have hc3 : ({a, c, x} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hca.symm, hxa.symm]),
            Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton]
      have heq : ({a, c, x} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le hsub' (by rw [hc3, hK3 t' ht'K])
      rw [heq]; exact ht'K
    have hno_bcx : ({b, c, x} : Finset (Fin 14)) ∉ K := by
      intro hbcxK
      have h1x : ({x, a, b} : Finset (Fin 14)) ∈ K := by
        have : ({x, a, b} : Finset (Fin 14)) = {a, b, x} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [this]; exact habxK
      have h2x : ({x, a, c} : Finset (Fin 14)) ∈ K := by
        have : ({x, a, c} : Finset (Fin 14)) = {a, c, x} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [this]; exact hacxK
      have h3x : ({x, b, c} : Finset (Fin 14)) ∈ K := by
        have : ({x, b, c} : Finset (Fin 14)) = {b, c, x} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [this]; exact hbcxK
      exact link_no_triangle_of_vdeg_four_five K hK3 heven hba.symm hca.symm hbc hxa hxb hxc
        (hact_out x hx_out ({a, b, x}) habxK (by simp)) h1x h2x h3x
    exact ⟨hx_out, habxK, hacxK, hno_bcx⟩
  -- Now examine `degE {b, c}` (even, `∈ {2, 4}`)!
  have hbc_ge2 : 2 ≤ degE {b, c} := by
    have hm : tstar ∈ K.filter (fun t => ({b, c} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
    rcases heven {b, c} (Finset.card_pair hbc) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨tstar, hm⟩; dsimp only [degE]; omega
  have hbc_le4 : degE {b, c} ≤ 4 := hedge_in_le4 b c hbc hb_ts
  -- First rule out `degE {b, c} = 4`: then `K.filter (b ∈ ·) = Sab ∪ Sbc` (size 7), forcing every `x ∈ X` to lie in `Sbc` -> `{b, c, x} ∈ K`, contradiction!
  have hbc_ne4 : degE {b, c} ≠ 4 := by
    intro hdeg_bc
    let Sbc := K.filter (fun t => ({b, c} : Finset (Fin 14)) ⊆ t)
    have hinter_b : Sab ∩ Sbc = {tstar} := by
      ext t; simp only [Sab, Sbc, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]; constructor
      · rintro ⟨⟨htK, hab'⟩, ⟨_, hbc'⟩⟩; symm; apply Finset.eq_of_subset_of_card_le
        · rw [hts_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz
          · rw [hz]; exact hab' (Finset.mem_insert_self a {b})
          · rw [hz]; exact hab' (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          · rw [hz]; exact hbc' (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
        · rw [hK3 t htK, hts3]
      · rintro rfl; refine ⟨⟨htsK, ?_⟩, ⟨htsK, ?_⟩⟩ <;> (rw [hts_eq]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp)
    have hSb_eq : K.filter (fun t => b ∈ t) = Sab ∪ Sbc := by
      have hun7 : (Sab ∪ Sbc).card = 7 := by
        have := Finset.card_union_add_card_inter Sab Sbc; rw [hinter_b, Finset.card_singleton] at this
        change Sab.card = 4 at hdeg_ab; change Sbc.card = 4 at hdeg_bc; omega
      have hsub : Sab ∪ Sbc ⊆ K.filter (fun t => b ∈ t) := by
        intro t ht; rcases Finset.mem_union.mp ht with h | h
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2 (Finset.mem_insert_self b {c})⟩
      have hb7 : (K.filter (fun t => b ∈ t)).card ≤ 7 := by rcases hdeg_in b hb_ts with h | h | h <;> omega
      symm; exact Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨hx_out, habxK, _, hno_bcx⟩ := hX_props x hxX
    have hxb : x ≠ b := fun h => (Finset.mem_sdiff.mp hx_out).2 (h ▸ hb_ts)
    have hxa : x ≠ a := fun h => (Finset.mem_sdiff.mp hx_out).2 (h ▸ ha_ts)
    have hxc : x ≠ c := fun h => (Finset.mem_sdiff.mp hx_out).2 (h ▸ hc_ts)
    have hbx_ge2 : 2 ≤ degE {b, x} := by
      have hm : ({a, b, x} : Finset (Fin 14)) ∈ K.filter (fun s => ({b, x} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨habxK, by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
      rcases heven {b, x} (Finset.card_pair hxb.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨t', ht'm, ht'ne⟩ := Finset.exists_mem_ne hbx_ge2 {a, b, x}
    have ht'K := (Finset.mem_filter.mp ht'm).1; have hbx' := (Finset.mem_filter.mp ht'm).2
    have ht'Sb : t' ∈ K.filter (fun s => b ∈ s) := Finset.mem_filter.mpr ⟨ht'K, hbx' (Finset.mem_insert_self b {x})⟩
    rw [hSb_eq, Finset.mem_union] at ht'Sb
    rcases ht'Sb with h1 | h2
    · have ha' := (Finset.mem_filter.mp h1).2 (Finset.mem_insert_self a {b})
      have hc3 : ({a, b, x} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hba.symm, hxa.symm]), Finset.card_insert_of_notMem (by simp [hxb.symm]), Finset.card_singleton]
      have heq : ({a, b, x} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact ha'; exact hbx' (by simp); exact hbx' (by simp))
        (by rw [hc3, hK3 t' ht'K])
      exact ht'ne heq.symm
    · have hc' := (Finset.mem_filter.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      have hc3 : ({b, c, x} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc, hxb.symm]), Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton]
      have heq : ({b, c, x} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hbx' (by simp); exact hc'; exact hbx' (by simp))
        (by rw [hc3, hK3 t' ht'K])
      exact hno_bcx (heq ▸ ht'K)
  -- Therefore `degE {b, c} = 2`! Let `{b, c, y}` be the unique other triangle on `{b, c}` (`y ∉ tstar ∪ X`)!
  have hdeg_bc2 : degE {b, c} = 2 := by
    rcases heven {b, c} (Finset.card_pair hbc) with ⟨m, hm⟩
    dsimp only [degE] at hbc_ge2 hbc_le4 hbc_ne4 ⊢; omega
  obtain ⟨ty, htym, htyne⟩ := Finset.exists_mem_ne (by omega : 2 ≤ degE {b, c}) tstar
  have htyK := (Finset.mem_filter.mp htym).1; have hbc_y := (Finset.mem_filter.mp htym).2
  obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, hbc_y (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩),
        Finset.card_erase_of_mem (hbc_y (Finset.mem_insert_self b {c})), hK3 ty htyK] : ((ty.erase b).erase c).card = 1)
  have hym : y ∈ (ty.erase b).erase c := hyEq ▸ Finset.mem_singleton_self y
  have hyc : y ≠ c := (Finset.mem_erase.mp hym).1
  have hyb : y ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hym).2).1
  have hy_in_ty : y ∈ ty := (Finset.mem_erase.mp (Finset.mem_erase.mp hym).2).2
  have hty_eq : ty = {b, c, y} := by
    rw [← Finset.insert_erase (hbc_y (Finset.mem_insert_self b {c})),
        ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hbc.symm, hbc_y (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩), hyEq]
  have hya : y ≠ a := fun h => htyne (by rw [hty_eq, hts_eq, h]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hy_out : y ∈ V12 \ tstar := Finset.mem_sdiff.mpr ⟨hKV12 ty htyK hy_in_ty, by rw [hts_eq]; simp [hya, hyb, hyc]⟩
  have hy_notX : y ∉ X := fun h => (hX_props y h).2.2.2 (hty_eq ▸ htyK)
  -- Unpack `X = {x₁, x₂, x₃}`!
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hXeq⟩ := Finset.card_eq_three.mp hX3
  -- Helper for `v ∈ {b, c}`: `K.filter (v ∈ ·)` has `4` triangles in `S_{av}`, `1` triangle `ty = {b, c, y}`,
  -- and at most `2` remaining triangles `R_v` (`dK v ≤ 7`), which must give every vertex of `{y, x₁, x₂, x₃}`
  -- another incident triangle at `v` (4 vertices paired into 2 disjoint edges of `R_v`!)!
  have hpair_at : ∀ (v w : Fin 14), (v = b ∧ w = c) ∨ (v = c ∧ w = b) →
      ∃ r ∈ X, ∃ s ∈ X, ∃ t ∈ X, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
        ({v, y, r} : Finset (Fin 14)) ∈ K ∧ ({v, s, t} : Finset (Fin 14)) ∈ K := by
    intro v w hvw
    have hv_ts : v ∈ tstar := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hva : v ≠ a := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hvw_ne : v ≠ w := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbc; exact hbc.symm
    have hyv : y ≠ v := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyb; exact hyc
    have hv7 : dK v ≤ 7 := by dsimp only [dK]; rcases hdeg_in v hv_ts with h | h | h <;> omega
    let Sav := K.filter (fun t => ({a, v} : Finset (Fin 14)) ⊆ t)
    have hSav4 : Sav.card = 4 := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdeg_ab; exact hdeg_ac
    have hty_not_Sav : ty ∉ Sav := fun hm => hya (by
      have ha_in := (Finset.mem_filter.mp hm).2 (Finset.mem_insert_self a {v})
      rw [hty_eq] at ha_in; simp [hba.symm, hca.symm] at ha_in; exact ha_in.symm)
    have hty_Sv : ty ∈ K.filter (fun t => v ∈ t) := Finset.mem_filter.mpr ⟨htyK, by
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hty_eq] <;> simp⟩
    let Base := insert ty Sav
    have hBase5 : Base.card = 5 := by rw [Finset.card_insert_of_notMem hty_not_Sav, hSav4]
    have hBase_sub : Base ⊆ K.filter (fun t => v ∈ t) := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | htS
      · exact hty_Sv
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htS).1, (Finset.mem_filter.mp htS).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    let Rv := (K.filter (fun t => v ∈ t)) \ Base
    have hRv_le2 : Rv.card ≤ 2 := by
      have := Finset.card_sdiff_of_subset hBase_sub
      dsimp only [dK] at hv7; dsimp only [Rv]; omega
    -- Every `z ∈ insert y X` (`4` vertices!) has an edge `{v, z}` of even degree `≥ 2`, with ONLY ONE triangle in `Base`!
    -- Therefore `insert y X ⊆ Rv.biUnion (fun t => t.erase v)`!
    have hYX4 : (insert y X).card = 4 := by rw [Finset.card_insert_of_notMem hy_notX, hX3]
    have hYX_sub : insert y X ⊆ Rv.biUnion (fun t => t.erase v) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzy | hzX
      · rw [hzy]
        -- `z = y`: `ty = {v, w, y}` is in `K`; `{v, y}` has deg `≥ 2` -> gives `t' ≠ ty` containing `{v, y}`;
        -- `t' ∉ Sav` (since `y ∉ t` for `t ∈ Sav`, as `y ≠ a, b, c` and `y ∉ X`!)
        have hvy_ge2 : 2 ≤ degE {v, y} := by
          have hm : ty ∈ K.filter (fun s => ({v, y} : Finset (Fin 14)) ⊆ s) :=
            Finset.mem_filter.mpr ⟨htyK, by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hty_eq]; intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)⟩
          rcases heven {v, y} (Finset.card_pair hyv.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨ty, hm⟩; dsimp only [degE]; omega
        obtain ⟨t', ht'm, ht'ne⟩ := Finset.exists_mem_ne hvy_ge2 ty
        have ht'K := (Finset.mem_filter.mp ht'm).1; have hvy' := (Finset.mem_filter.mp ht'm).2
        have ht'_not_Sav : t' ∉ Sav := by
          intro hS
          have ha' := (Finset.mem_filter.mp hS).2 (Finset.mem_insert_self a {v})
          have ht'Sa : t' ∈ K.filter (fun s => a ∈ s) := Finset.mem_filter.mpr ⟨ht'K, ha'⟩
          rw [hSa_eq, Finset.mem_union] at ht'Sa
          -- `y ∈ t' ∈ Sab ∪ Sac` implies `y ∈ tstar` or `y ∈ X`, both impossible!
          have hy_in' := hvy' (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          rcases ht'Sa with h1 | h2
          · by_cases hts : t' = tstar
            · exact (Finset.mem_sdiff.mp hy_out).2 (hts ▸ hy_in')
            · exact hy_notX (Finset.mem_biUnion.mpr ⟨t', Finset.mem_erase.mpr ⟨hts, h1⟩,
                Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hy_in'⟩⟩⟩)
          · -- `t' ∈ Sac`: by `hSa_eq`, `{a, y}` has deg `≥ 2` in `Sab ∪ Sac`, so `y` is in some `t'' ∈ Sab.erase tstar` -> `y ∈ X`!
            have hay_ge2 : 2 ≤ degE {a, y} := by
              have hm : t' ∈ K.filter (fun s => ({a, y} : Finset (Fin 14)) ⊆ s) :=
                Finset.mem_filter.mpr ⟨ht'K, by intro q hq; simp at hq; rcases hq with rfl | rfl; exact ha'; exact hy_in'⟩
              rcases heven {a, y} (Finset.card_pair hya.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t', hm⟩; dsimp only [degE]; omega
            obtain ⟨t'', ht''m, ht''ne⟩ := Finset.exists_mem_ne hay_ge2 t'
            have ht''Sa : t'' ∈ K.filter (fun s => a ∈ s) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht''m).1, (Finset.mem_filter.mp ht''m).2 (Finset.mem_insert_self a {y})⟩
            have hy'' := (Finset.mem_filter.mp ht''m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            rw [hSa_eq, Finset.mem_union] at ht''Sa
            rcases ht''Sa with h1' | h2'
            · have hts : t'' ≠ tstar := fun h => (Finset.mem_sdiff.mp hy_out).2 (h ▸ hy'')
              exact hy_notX (Finset.mem_biUnion.mpr ⟨t'', Finset.mem_erase.mpr ⟨hts, h1'⟩,
                Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hy''⟩⟩⟩)
            · -- `t'' ∈ Sac` also contains `{a, c, y}` -> `t'' = t'`, contradiction!
              have hc3 : ({a, c, y} : Finset (Fin 14)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hca.symm, hya.symm]), Finset.card_insert_of_notMem (by simp [hyc.symm]), Finset.card_singleton]
              have heq1 : ({a, c, y} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le
                (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact ha'; exact (Finset.mem_filter.mp h2).2 (by simp); exact hy_in')
                (by rw [hc3, hK3 t' ht'K])
              have heq2 : ({a, c, y} : Finset (Fin 14)) = t'' := Finset.eq_of_subset_of_card_le
                (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact (Finset.mem_filter.mp h2').2 (by simp); exact (Finset.mem_filter.mp h2').2 (by simp); exact hy'')
                (by rw [hc3, hK3 t'' (Finset.mem_filter.mp ht''m).1])
              exact ht''ne (heq2.symm.trans heq1)
        exact Finset.mem_biUnion.mpr ⟨t', Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht'K, hvy' (Finset.mem_insert_self v {y})⟩,
          by simp [Base, ht'ne, ht'_not_Sav]⟩, Finset.mem_erase.mpr ⟨hyv, hvy' (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩⟩
      · -- `z ∈ X`: `{a, v, z} ∈ K` is the unique triangle of `Base` containing `z`; `{v, z}` has deg `≥ 2` -> gives `t' ∈ Rv`!
        obtain ⟨hz_out, habzK, haczK, _⟩ := hX_props z hzX
        have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ hv_ts)
        have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ ha_ts)
        have hzw : z ≠ w := fun h => (Finset.mem_sdiff.mp hz_out).2 (by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h] <;> assumption)
        have havzK : ({a, v, z} : Finset (Fin 14)) ∈ K := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact habzK; exact haczK
        have hvz_ge2 : 2 ≤ degE {v, z} := by
          have hm : ({a, v, z} : Finset (Fin 14)) ∈ K.filter (fun s => ({v, z} : Finset (Fin 14)) ⊆ s) :=
            Finset.mem_filter.mpr ⟨havzK, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
          rcases heven {v, z} (Finset.card_pair hzv.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
        obtain ⟨t', ht'm, ht'ne⟩ := Finset.exists_mem_ne hvz_ge2 {a, v, z}
        have ht'K := (Finset.mem_filter.mp ht'm).1; have hvz' := (Finset.mem_filter.mp ht'm).2
        have ht'_not_ty : t' ≠ ty := fun h => by
          have hz_ty : z ∈ ty := h ▸ hvz' (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
          rw [hty_eq] at hz_ty; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_ty
          rcases hz_ty with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp hz_out).2 hb_ts
          · exact (Finset.mem_sdiff.mp hz_out).2 hc_ts
          · exact hy_notX hzX
        have ht'_not_Sav : t' ∉ Sav := fun hS => by
          have ha' := (Finset.mem_filter.mp hS).2 (Finset.mem_insert_self a {v})
          have hc3 : ({a, v, z} : Finset (Fin 14)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hva.symm, hza.symm]), Finset.card_insert_of_notMem (by simp [hzv.symm]), Finset.card_singleton]
          have heq : ({a, v, z} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le
            (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact ha'; exact hvz' (by simp); exact hvz' (by simp))
            (by rw [hc3, hK3 t' ht'K])
          exact ht'ne heq.symm
        exact Finset.mem_biUnion.mpr ⟨t', Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht'K, hvz' (Finset.mem_insert_self v {z})⟩,
          by simp [Base, ht'_not_ty, ht'_not_Sav]⟩, Finset.mem_erase.mpr ⟨hzv, hvz' (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))⟩⟩
    -- Since `|insert y X| = 4 ≤ |Rv.biUnion (·.erase v)| ≤ 2 * |Rv| ≤ 4`, we get `|Rv| = 2`,
    -- and the two triangles `T_1, T_2 ∈ Rv` have `T_1.erase v ⊔ T_2.erase v = insert y X`!
    have hbi_le : (Rv.biUnion (fun t => t.erase v)).card ≤ 2 * Rv.card := by
      calc (Rv.biUnion (fun t => t.erase v)).card ≤ ∑ t ∈ Rv, (t.erase v).card := Finset.card_biUnion_le
        _ = ∑ _t ∈ Rv, 2 := Finset.sum_congr rfl (fun t ht => by
            have htS := (Finset.mem_sdiff.mp ht).1
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp htS).2, hK3 t (Finset.mem_filter.mp htS).1])
        _ = 2 * Rv.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hRv2 : Rv.card = 2 := by have := Finset.card_le_card hYX_sub; omega
    obtain ⟨T₁, T₂, hT12, hRvEq⟩ := Finset.card_eq_two.mp hRv2
    have hT1R : T₁ ∈ Rv := hRvEq ▸ Finset.mem_insert_self T₁ {T₂}
    have hT2R : T₂ ∈ Rv := hRvEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂)
    have hbi_eq : (T₁.erase v) ∪ (T₂.erase v) = insert y X := by
      symm; apply Finset.eq_of_subset_of_card_le
      · have : Rv.biUnion (fun t => t.erase v) = (T₁.erase v) ∪ (T₂.erase v) := by rw [hRvEq]; simp
        rw [← this]; exact hYX_sub
      · have := Finset.card_union_le (T₁.erase v) (T₂.erase v)
        have c1 : (T₁.erase v).card = 2 := by
          have hs := (Finset.mem_sdiff.mp hT1R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₁ (Finset.mem_filter.mp hs).1]
        have c2 : (T₂.erase v).card = 2 := by
          have hs := (Finset.mem_sdiff.mp hT2R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₂ (Finset.mem_filter.mp hs).1]
        omega
    have hdj12 : Disjoint (T₁.erase v) (T₂.erase v) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have := Finset.card_union_add_card_inter (T₁.erase v) (T₂.erase v)
      have c1 : (T₁.erase v).card = 2 := by
        have hs := (Finset.mem_sdiff.mp hT1R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₁ (Finset.mem_filter.mp hs).1]
      have c2 : (T₂.erase v).card = 2 := by
        have hs := (Finset.mem_sdiff.mp hT2R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₂ (Finset.mem_filter.mp hs).1]
      rw [hbi_eq, hYX4] at this; omega
    have hy_in_un : y ∈ (T₁.erase v) ∪ (T₂.erase v) := hbi_eq.symm ▸ Finset.mem_insert_self y X
    -- WLOG (case split) `y ∈ T₁.erase v` or `y ∈ T₂.erase v`!
    have hex_from : ∀ (Ty Tst : Finset (Fin 14)), Ty ∈ Rv → Tst ∈ Rv →
        (Ty.erase v) ∪ (Tst.erase v) = insert y X → Disjoint (Ty.erase v) (Tst.erase v) →
        y ∈ Ty.erase v →
        ∃ r ∈ X, ∃ s ∈ X, ∃ t ∈ X, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
          ({v, y, r} : Finset (Fin 14)) ∈ K ∧ ({v, s, t} : Finset (Fin 14)) ∈ K := by
      intro Ty Tst hTyR hTstR hun hdj hyTy
      have hTyS := (Finset.mem_sdiff.mp hTyR).1; have hTstS := (Finset.mem_sdiff.mp hTstR).1
      have hTyK := (Finset.mem_filter.mp hTyS).1; have hvTy := (Finset.mem_filter.mp hTyS).2
      have hTstK := (Finset.mem_filter.mp hTstS).1; have hvTst := (Finset.mem_filter.mp hTstS).2
      obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hyTy, Finset.card_erase_of_mem hvTy, hK3 Ty hTyK] : ((Ty.erase v).erase y).card = 1)
      obtain ⟨s, t, hst, hstEq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvTst, hK3 Tst hTstK] : (Tst.erase v).card = 2)
      have hr_er : r ∈ (Ty.erase v).erase y := hrEq ▸ Finset.mem_singleton_self r
      have hry : r ≠ y := (Finset.mem_erase.mp hr_er).1
      have hrTy : r ∈ Ty.erase v := (Finset.mem_erase.mp hr_er).2
      have hsTst : s ∈ Tst.erase v := hstEq ▸ Finset.mem_insert_self s {t}
      have htTst : t ∈ Tst.erase v := hstEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
      have hsy : s ≠ y := fun h => Finset.disjoint_left.mp hdj hyTy (h ▸ hsTst)
      have hty : t ≠ y := fun h => Finset.disjoint_left.mp hdj hyTy (h ▸ htTst)
      have hrs : r ≠ s := fun h => Finset.disjoint_left.mp hdj hrTy (h ▸ hsTst)
      have hrt : r ≠ t := fun h => Finset.disjoint_left.mp hdj hrTy (h ▸ htTst)
      have hrX : r ∈ X := by
        have : r ∈ insert y X := hun ▸ Finset.mem_union_left _ hrTy
        exact (Finset.mem_insert.mp this).resolve_left hry
      have hsX : s ∈ X := by
        have : s ∈ insert y X := hun ▸ Finset.mem_union_right _ hsTst
        exact (Finset.mem_insert.mp this).resolve_left hsy
      have htX : t ∈ X := by
        have : t ∈ insert y X := hun ▸ Finset.mem_union_right _ htTst
        exact (Finset.mem_insert.mp this).resolve_left hty
      have hTy_eq : Ty = {v, y, r} := by rw [← Finset.insert_erase hvTy, ← Finset.insert_erase hyTy, hrEq]
      have hTst_eq : Tst = {v, s, t} := by rw [← Finset.insert_erase hvTst, hstEq]
      exact ⟨r, hrX, s, hsX, t, htX, hrs, hrt, hst, hTy_eq ▸ hTyK, hTst_eq ▸ hTstK⟩
    rcases Finset.mem_union.mp hy_in_un with hy1 | hy2
    · exact hex_from T₁ T₂ hT1R hT2R hbi_eq hdj12 hy1
    · exact hex_from T₂ T₁ hT2R hT1R (by rw [Finset.union_comm]; exact hbi_eq) hdj12.symm hy2
  -- Apply `hpair_at` to `b` and `c`!
  obtain ⟨rb, hrbX, sb, hsbX, tb, htbX, hrbsb, hrbtb, hsbtb, hbyr, hbst⟩ := hpair_at b c (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨rc, hrcX, sc, hscX, tc, htcX, hrcsc, hrctc, hsctc, hcyr, hcst⟩ := hpair_at c b (Or.inr ⟨rfl, rfl⟩)
  -- Case 1: `rb = rc`: then `y` has `{b, c, y}, {b, y, rb}, {c, y, rb} ∈ K` -> triangle `{b, c, rb}` in `link_K(y)`!
  by_cases hrr : rb = rc
  · subst hrr
    have hrb_out := (hX_props rb hrbX).1
    have hrb_ne_b : rb ≠ b := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ hb_ts)
    have hrb_ne_c : rb ≠ c := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ hc_ts)
    have hy_ne_rb : y ≠ rb := fun h => hy_notX (h ▸ hrbX)
    have h1y : ({y, b, c} : Finset (Fin 14)) ∈ K := by
      have : ({y, b, c} : Finset (Fin 14)) = ty := by
        rw [hty_eq, Finset.pair_comm c y, Finset.insert_comm b y {c}]
      rw [this]; exact htyK
    have h2y : ({y, b, rb} : Finset (Fin 14)) ∈ K := by
      rw [Finset.insert_comm y b {rb}]; exact hbyr
    have h3y : ({y, c, rb} : Finset (Fin 14)) ∈ K := by
      rw [Finset.insert_comm y c {rb}]; exact hcyr
    exact link_no_triangle_of_vdeg_four_five K hK3 heven hbc hrb_ne_b.symm hrb_ne_c.symm hyb hyc hy_ne_rb
      (hact_out y hy_out ty htyK hy_in_ty) h1y h2y h3y
  · -- Case 2: `rb ≠ rc`! Let `z` be the 3rd element of `X = {rb, rc, z}`!
    -- Then `{sb, tb} = {rc, z}` and `{sc, tc} = {rb, z}`!
    have hX_rb : X = {rb, sb, tb} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
      · rw [hX3, Finset.card_insert_of_notMem (by simp [hrbsb, hrbtb]), Finset.card_insert_of_notMem (by simp [hsbtb]), Finset.card_singleton]
    have hX_rc : X = {rc, sc, tc} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
      · rw [hX3, Finset.card_insert_of_notMem (by simp [hrcsc, hrctc]), Finset.card_insert_of_notMem (by simp [hsctc]), Finset.card_singleton]
    -- Find `z ∈ X \ {rb, rc}`!
    have hrem_z : ((X.erase rb).erase rc).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hrr, hrcX⟩),
          Finset.card_erase_of_mem hrbX, hX3]
    obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hrem_z
    have hzm : z ∈ (X.erase rb).erase rc := hzEq ▸ Finset.mem_singleton_self z
    have hz_rc : z ≠ rc := (Finset.mem_erase.mp hzm).1
    have hz_rb : z ≠ rb := (Finset.mem_erase.mp (Finset.mem_erase.mp hzm).2).1
    have hzX : z ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hzm).2).2
    have hbst_eq : ({b, rc, z} : Finset (Fin 14)) ∈ K := by
      have hpair : ({sb, tb} : Finset (Fin 14)) = {rc, z} := by
        have h1' : X.erase rb = {sb, tb} := by rw [hX_rb, Finset.erase_insert (by simp [hrbsb, hrbtb])]
        have h2' : X.erase rb = {rc, z} := by rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hrr, hrcX⟩), hzEq]
        exact h1'.symm.trans h2'
      have : ({b, rc, z} : Finset (Fin 14)) = {b, sb, tb} := by
        ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hiff : q ∈ ({rc, z} : Finset (Fin 14)) ↔ q ∈ ({sb, tb} : Finset (Fin 14)) := by rw [hpair]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiff; tauto
      rw [this]; exact hbst
    have hcst_eq : ({c, rb, z} : Finset (Fin 14)) ∈ K := by
      have hpair : ({sc, tc} : Finset (Fin 14)) = {rb, z} := by
        have h1' : X.erase rc = {sc, tc} := by rw [hX_rc, Finset.erase_insert (by simp [hrcsc, hrctc])]
        have h2' : X.erase rc = {rb, z} := by
          have h' : (X.erase rc).erase rb = {z} := by rw [Finset.erase_right_comm, hzEq]
          rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨hrr, hrbX⟩), h']
        exact h1'.symm.trans h2'
      have : ({c, rb, z} : Finset (Fin 14)) = {c, sc, tc} := by
        ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hiff : q ∈ ({rb, z} : Finset (Fin 14)) ↔ q ∈ ({sc, tc} : Finset (Fin 14)) := by rw [hpair]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiff; tauto
      rw [this]; exact hcst
    -- Look at `z ∈ X`: `z` ALREADY lies in 4 distinct triangles `{a,b,z}, {a,c,z}, {b,rc,z}, {c,rb,z}`!
    -- Edge `{z, rc}` has even degree `≥ 2` -> gives a 5th triangle `tz` containing `{z, rc}`!
    -- Edge `{z, rb}` has even degree `≥ 2` -> gives a 5th triangle `tz'` containing `{z, rb}`!
    -- Since `dK z ≤ 5`, `tz = tz' = {z, rb, rc} ∈ K`!
    obtain ⟨hz_out, habzK, haczK, _⟩ := hX_props z hzX
    have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ ha_ts)
    have hzb : z ≠ b := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ hb_ts)
    have hzc : z ≠ c := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ hc_ts)
    have hrc_out := (hX_props rc hrcX).1; have hrb_out := (hX_props rb hrbX).1
    have hrc_a : rc ≠ a := fun h => (Finset.mem_sdiff.mp hrc_out).2 (h ▸ ha_ts)
    have hrc_b : rc ≠ b := fun h => (Finset.mem_sdiff.mp hrc_out).2 (h ▸ hb_ts)
    have hrc_c : rc ≠ c := fun h => (Finset.mem_sdiff.mp hrc_out).2 (h ▸ hc_ts)
    have hrb_a : rb ≠ a := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ ha_ts)
    have hrb_b : rb ≠ b := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ hb_ts)
    have hrb_c : rb ≠ c := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ hc_ts)
    let Z4 : Finset (Finset (Fin 14)) := {{a, b, z}, {a, c, z}, {b, rc, z}, {c, rb, z}}
    have hZ4sub : Z4 ⊆ K.filter (fun t => z ∈ t) := by
      intro t ht; simp only [Z4, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
    have hZ4card : Z4.card = 4 := by
      have n12 : ({a, b, z} : Finset (Fin 14)) ≠ {a, c, z} := fun h => by
        have : b ∈ ({a, c, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba, hbc, hzb.symm] at this
      have n13 : ({a, b, z} : Finset (Fin 14)) ≠ {b, rc, z} := fun h => by
        have : a ∈ ({b, rc, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba.symm, hrc_a.symm, hza.symm] at this
      have n14 : ({a, b, z} : Finset (Fin 14)) ≠ {c, rb, z} := fun h => by
        have : a ∈ ({c, rb, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hca.symm, hrb_a.symm, hza.symm] at this
      have n23 : ({a, c, z} : Finset (Fin 14)) ≠ {b, rc, z} := fun h => by
        have : a ∈ ({b, rc, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba.symm, hrc_a.symm, hza.symm] at this
      have n24 : ({a, c, z} : Finset (Fin 14)) ≠ {c, rb, z} := fun h => by
        have : a ∈ ({c, rb, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hca.symm, hrb_a.symm, hza.symm] at this
      have n34 : ({b, rc, z} : Finset (Fin 14)) ≠ {c, rb, z} := fun h => by
        have : b ∈ ({c, rb, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hrb_b.symm, hzb.symm] at this
      rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
          Finset.card_insert_of_notMem (by simp [n23, n24]),
          Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
    have hzrc_ge2 : 2 ≤ degE {z, rc} := by
      have hm : ({b, rc, z} : Finset (Fin 14)) ∈ K.filter (fun s => ({z, rc} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨hbst_eq, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
      rcases heven {z, rc} (Finset.card_pair hz_rc) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨tz, htzm, htzne⟩ := Finset.exists_mem_ne hzrc_ge2 {b, rc, z}
    have htzK := (Finset.mem_filter.mp htzm).1; have hzrc' := (Finset.mem_filter.mp htzm).2
    have htz_not_Z4 : tz ∉ Z4 := by
      intro hm; simp only [Z4, Finset.mem_insert, Finset.mem_singleton] at hm
      have hrc_in := hzrc' (Finset.mem_insert_of_mem (Finset.mem_singleton_self rc))
      rcases hm with rfl | rfl | rfl | rfl
      · simp [hrc_a, hrc_b, hz_rc.symm] at hrc_in
      · simp [hrc_a, hrc_c, hz_rc.symm] at hrc_in
      · exact htzne rfl
      · simp [hrc_c, Ne.symm hrr, hz_rc.symm] at hrc_in
    have hSz_eq : K.filter (fun t => z ∈ t) = insert tz Z4 := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht4
        · exact Finset.mem_filter.mpr ⟨htzK, hzrc' (Finset.mem_insert_self z {rc})⟩
        · exact hZ4sub ht4
      · have hz5 : (K.filter (fun t => z ∈ t)).card ≤ 5 := by rcases hdeg_out z hz_out with h | h | h <;> omega
        rw [Finset.card_insert_of_notMem htz_not_Z4, hZ4card]; exact hz5
    have hzrb_ge2 : 2 ≤ degE {z, rb} := by
      have hm : ({c, rb, z} : Finset (Fin 14)) ∈ K.filter (fun s => ({z, rb} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨hcst_eq, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
      rcases heven {z, rb} (Finset.card_pair hz_rb) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨tz', htz'm, htz'ne⟩ := Finset.exists_mem_ne hzrb_ge2 {c, rb, z}
    have htz'Sz : tz' ∈ K.filter (fun t => z ∈ t) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htz'm).1, (Finset.mem_filter.mp htz'm).2 (Finset.mem_insert_self z {rb})⟩
    rw [hSz_eq, Finset.mem_insert] at htz'Sz
    have htz'eq : tz' = tz := by
      rcases htz'Sz with h | h4
      · exact h
      · exfalso; simp only [Z4, Finset.mem_insert, Finset.mem_singleton] at h4
        have hrb_in := (Finset.mem_filter.mp htz'm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self rb))
        rcases h4 with rfl | rfl | rfl | rfl
        · simp [hrb_a, hrb_b, hz_rb.symm] at hrb_in
        · simp [hrb_a, hrb_c, hz_rb.symm] at hrb_in
        · simp [hrb_b, hrr, hz_rb.symm] at hrb_in
        · exact htz'ne rfl
    have hrb_tz : rb ∈ tz := htz'eq ▸ (Finset.mem_filter.mp htz'm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self rb))
    have htz_eq : tz = {z, rb, rc} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hq | hq | hq
        · rw [hq]; exact hzrc' (Finset.mem_insert_self z {rc})
        · rw [hq]; exact hrb_tz
        · rw [hq]; exact hzrc' (Finset.mem_insert_of_mem (Finset.mem_singleton_self rc))
      · rw [hK3 tz htzK, Finset.card_insert_of_notMem (by simp [hz_rb, hz_rc]),
            Finset.card_insert_of_notMem (by simp [hrr]), Finset.card_singleton]
    -- FINALLY look at `rc ∈ V12 \ tstar` (`dK rc ≤ 5`)!
    -- `rc` ALREADY lies in 5 distinct triangles: `{a,b,rc}, {a,c,rc}, {b,rc,z}, {c,y,rc}, {z,rb,rc}`!
    -- In those 5 triangles, edge `{rc, y}` appears ONLY ONCE (in `{c, y, rc}`)!
    -- Since `degE {rc, y}` is EVEN (`≥ 2`), there must be a 6th triangle at `rc`, contradicting `dK rc ≤ 5`!
    have hrc_y : rc ≠ y := fun h => hy_notX (h ▸ hrcX)
    have habrcK := (hX_props rc hrcX).2.1
    have hacrcK := (hX_props rc hrcX).2.2.1
    let RC5 : Finset (Finset (Fin 14)) := {{a, b, rc}, {a, c, rc}, {b, rc, z}, {c, y, rc}, {z, rb, rc}}
    have hRC5sub : RC5 ⊆ K.filter (fun t => rc ∈ t) := by
      intro t ht; simp only [RC5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨by first | exact habrcK | exact hacrcK | exact hbst_eq | exact hcyr | exact (htz_eq ▸ htzK), by simp⟩
    have hRC5card : RC5.card = 5 := by
      have hy_ne_z : y ≠ z := fun h => hy_notX (h ▸ hzX)
      have hy_ne_rb : y ≠ rb := fun h => hy_notX (h ▸ hrbX)
      have m1 : ({a, b, rc} : Finset (Fin 14)) ∉ ({ {a, c, rc}, {b, rc, z}, {c, y, rc}, {z, rb, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h)
        · have : b ∈ ({a, c, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba, hbc, hrc_b.symm] at this
        · have : a ∈ ({b, rc, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba.symm, hrc_a.symm, hza.symm] at this
        · have : a ∈ ({c, y, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hca.symm, hya.symm, hrc_a.symm] at this
        · have : a ∈ ({z, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hza.symm, hrb_a.symm, hrc_a.symm] at this
      have m2 : ({a, c, rc} : Finset (Fin 14)) ∉ ({ {b, rc, z}, {c, y, rc}, {z, rb, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
        · have : a ∈ ({b, rc, z} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba.symm, hrc_a.symm, hza.symm] at this
        · have : a ∈ ({c, y, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hca.symm, hya.symm, hrc_a.symm] at this
        · have : a ∈ ({z, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hza.symm, hrb_a.symm, hrc_a.symm] at this
      have m3 : ({b, rc, z} : Finset (Fin 14)) ∉ ({ {c, y, rc}, {z, rb, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · have : b ∈ ({c, y, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hyb.symm, hrc_b.symm] at this
        · have : b ∈ ({z, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hzb.symm, hrb_b.symm, hrc_b.symm] at this
      have m4 : ({c, y, rc} : Finset (Fin 14)) ∉ ({ {z, rb, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_singleton]; intro h
        have : c ∈ ({z, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hzc.symm, hrb_c.symm, hrc_c.symm] at this
      rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
          Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4, Finset.card_singleton]
    have hrcy_ge2 : 2 ≤ degE {rc, y} := by
      have hm : ({c, y, rc} : Finset (Fin 14)) ∈ K.filter (fun s => ({rc, y} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨hcyr, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
      rcases heven {rc, y} (Finset.card_pair hrc_y) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨t6, ht6m, ht6ne⟩ := Finset.exists_mem_ne hrcy_ge2 {c, y, rc}
    have ht6_not : t6 ∉ RC5 := by
      intro hm; simp only [RC5, Finset.mem_insert, Finset.mem_singleton] at hm
      have hy_in := (Finset.mem_filter.mp ht6m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hy_ne_z : y ≠ z := fun h => hy_notX (h ▸ hzX)
      have hy_ne_rb : y ≠ rb := fun h => hy_notX (h ▸ hrbX)
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · simp [hya, hyb, hrc_y.symm] at hy_in
      · simp [hya, hyc, hrc_y.symm] at hy_in
      · simp [hyb, hrc_y.symm, hy_ne_z] at hy_in
      · exact ht6ne rfl
      · simp [hy_ne_z, hy_ne_rb, hrc_y.symm] at hy_in
    have h6le : 6 ≤ dK rc := by
      have hsub6 : insert t6 RC5 ⊆ K.filter (fun t => rc ∈ t) := Finset.insert_subset
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht6m).1, (Finset.mem_filter.mp ht6m).2 (Finset.mem_insert_self rc {y})⟩) hRC5sub
      have := Finset.card_le_card hsub6; rw [Finset.card_insert_of_notMem ht6_not, hRC5card] at this; exact this
    have hrc5 : dK rc ≤ 5 := by dsimp only [dK]; rcases hdeg_out rc hrc_out with h | h | h <;> omega
    omega

set_option maxHeartbeats 4000000 in
/-- Step 3 of SNTC topological collapse: `u3 + E4 ≤ 1` (refutes `u3 = 1 ∧ E4 = 1` via the unique 7-vertex twisted-bowtie component). -/
private lemma sntc_u3_add_E4_le_one
    (K : Finset (Finset (Fin 14))) (tstar : Finset (Fin 14))
    (V12 : Finset (Fin 14)) (hV12 : V12.card = 12)
    (hts3 : tstar.card = 3) (htsV12 : tstar ⊆ V12) (htsK : tstar ∈ K)
    (hK3 : ∀ t ∈ K, t.card = 3) (hKV12 : ∀ t ∈ K, t ⊆ V12)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    (hdeg_in : ∀ k ∈ tstar, (K.filter (fun t => k ∈ t)).card = 3 ∨
      (K.filter (fun t => k ∈ t)).card = 6 ∨ (K.filter (fun t => k ∈ t)).card = 7)
    (hdeg_out : ∀ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 0 ∨
      (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5)
    (harith :
      2 * ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)).card +
      ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)).card +
      3 * (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 6)).card +
      2 * (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 7)).card = 15)
    (hu3_le1 : (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 3)).card ≤ 1)
    (hE4_le1 : ((Finset.powersetCard 2 tstar).filter (fun e => (K.filter (fun t => e ⊆ t)).card = 4)).card ≤ 1) :
    (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 3)).card +
      ((Finset.powersetCard 2 tstar).filter (fun e => (K.filter (fun t => e ⊆ t)).card = 4)).card ≤ 1 := by
  classical
  let dK : Fin 14 → ℕ := fun k => (K.filter (fun t => k ∈ t)).card
  let degE : Finset (Fin 14) → ℕ := fun e => (K.filter (fun t => e ⊆ t)).card
  let E4set := (Finset.powersetCard 2 tstar).filter (fun e => degE e = 4)
  have hact_out : ∀ x ∈ V12 \ tstar, ∀ t ∈ K, x ∈ t → dK x = 4 ∨ dK x = 5 := by
    intro x hx t ht hxt
    have hpos : 0 < dK x := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hxt⟩⟩
    dsimp only [dK] at hpos ⊢
    rcases hdeg_out x hx with h0 | h4 | h5
    · omega
    · exact Or.inl h4
    · exact Or.inr h5
  change (tstar.filter (fun k => dK k = 3)).card ≤ 1 at hu3_le1
  change E4set.card ≤ 1 at hE4_le1
  change (tstar.filter (fun k => dK k = 3)).card + E4set.card ≤ 1
  by_contra hgt; push_neg at hgt
  have hu3_1 : (tstar.filter (fun k => dK k = 3)).card = 1 := by omega
  have hE4_1 : E4set.card = 1 := by omega
  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hu3_1
  have ham : a ∈ tstar.filter (fun k => dK k = 3) := haEq ▸ Finset.mem_singleton_self a
  have ha_ts : a ∈ tstar := (Finset.mem_filter.mp ham).1
  have hda3 : dK a = 3 := (Finset.mem_filter.mp ham).2
  obtain ⟨b, c, hbc, hbcEq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha_ts, hts3] : (tstar.erase a).card = 2)
  have hb_er : b ∈ tstar.erase a := hbcEq ▸ Finset.mem_insert_self b {c}
  have hc_er : c ∈ tstar.erase a := hbcEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
  have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
  have hca : c ≠ a := (Finset.mem_erase.mp hc_er).1
  have hb_ts : b ∈ tstar := (Finset.mem_erase.mp hb_er).2
  have hc_ts : c ∈ tstar := (Finset.mem_erase.mp hc_er).2
  have hts_eq : tstar = {a, b, c} := by rw [← Finset.insert_erase ha_ts, hbcEq]
  -- The unique deg-4 edge in `tstar` MUST be `{b, c}` (since `dK a = 3 ⇒ degE {a,b} ≤ 2, degE {a,c} ≤ 2`!)
  have hdeg_bc4 : degE {b, c} = 4 := by
    obtain ⟨e, heEq⟩ := Finset.card_eq_one.mp hE4_1
    have hem := Finset.mem_filter.mp (heEq ▸ Finset.mem_singleton_self e)
    have hes := Finset.mem_powersetCard.mp hem.1
    have ha_not_e : a ∉ e := by
      intro hae
      obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hae, hes.2] : (e.erase a).card = 1)
      have hwa : w ≠ a := (Finset.mem_erase.mp (hwEq ▸ Finset.mem_singleton_self w)).1
      have he_eq : e = {a, w} := by rw [← Finset.insert_erase hae, hwEq]
      have hle2 := link_edge_deg_le_two_of_vdeg_le_five K hK3 heven hwa.symm (by dsimp only [dK] at hda3; omega)
      have hm2 := hem.2; rw [he_eq] at hm2; dsimp only [degE] at hm2; omega
    have he_eq : e = {b, c} := by
      rw [← hbcEq]; apply Finset.eq_of_subset_of_card_le
      · intro q hq; exact Finset.mem_erase.mpr ⟨fun h => ha_not_e (h ▸ hq), hes.1 hq⟩
      · rw [Finset.card_erase_of_mem ha_ts, hts3, hes.2]
    exact he_eq ▸ hem.2
  -- From `dK a = 3`, `link_K(a) = {b, c, x}` for a unique `x ∈ V12 \ tstar`, with `{a,b,x}, {a,c,x} ∈ K` and `{b,c,x} ∉ K`!
  have hab_ge2 : 2 ≤ degE {a, b} := by
    have hm : tstar ∈ K.filter (fun t => ({a, b} : Finset (Fin 14)) ⊆ t) :=
      Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
    rcases heven {a, b} (Finset.card_pair hba.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨tstar, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₁, ht1m, ht1ne⟩ := Finset.exists_mem_ne hab_ge2 tstar
  have ht1K := (Finset.mem_filter.mp ht1m).1; have hab1 := (Finset.mem_filter.mp ht1m).2
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hab1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩),
        Finset.card_erase_of_mem (hab1 (Finset.mem_insert_self a {b})), hK3 t₁ ht1K] : ((t₁.erase a).erase b).card = 1)
  have hxm : x ∈ (t₁.erase a).erase b := hxEq ▸ Finset.mem_singleton_self x
  have hxb : x ≠ b := (Finset.mem_erase.mp hxm).1
  have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hxm).2).1
  have hxt1 : x ∈ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hxm).2).2
  have ht1_eq : t₁ = {a, b, x} := by
    rw [← Finset.insert_erase (hab1 (Finset.mem_insert_self a {b})),
        ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hba, hab1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩), hxEq]
  have hxc : x ≠ c := fun h => ht1ne (by rw [ht1_eq, hts_eq, h])
  have hx_out : x ∈ V12 \ tstar := Finset.mem_sdiff.mpr ⟨hKV12 t₁ ht1K hxt1, by rw [hts_eq]; simp [hxa, hxb, hxc]⟩
  have habxK : ({a, b, x} : Finset (Fin 14)) ∈ K := ht1_eq ▸ ht1K
  have hax_ge2 : 2 ≤ degE {a, x} := by
    have hm : t₁ ∈ K.filter (fun s => ({a, x} : Finset (Fin 14)) ⊆ s) :=
      Finset.mem_filter.mpr ⟨ht1K, by rw [ht1_eq]; intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
    rcases heven {a, x} (Finset.card_pair hxa.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨t₁, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₂, ht2m, ht2ne1⟩ := Finset.exists_mem_ne hax_ge2 t₁
  have ht2K := (Finset.mem_filter.mp ht2m).1; have hax2 := (Finset.mem_filter.mp ht2m).2
  have ht2ne0 : t₂ ≠ tstar := fun h => (Finset.mem_sdiff.mp hx_out).2 (h ▸ hax2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)))
  have hSaEq : K.filter (fun t => a ∈ t) = {tstar, t₁, t₂} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨htsK, ha_ts⟩
      · exact Finset.mem_filter.mpr ⟨ht1K, hab1 (Finset.mem_insert_self a {b})⟩
      · exact Finset.mem_filter.mpr ⟨ht2K, hax2 (Finset.mem_insert_self a {x})⟩
    · change dK a ≤ _; rw [hda3, Finset.card_insert_of_notMem (by simp [ht1ne.symm, ht2ne0.symm]),
          Finset.card_insert_of_notMem (by simp [ht2ne1.symm]), Finset.card_singleton]
  have hac_ge2 : 2 ≤ degE {a, c} := by
    have hm : tstar ∈ K.filter (fun s => ({a, c} : Finset (Fin 14)) ⊆ s) :=
      Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
    rcases heven {a, c} (Finset.card_pair hca.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨tstar, hm⟩; dsimp only [degE]; omega
  obtain ⟨t₃, ht3m, ht3ne0⟩ := Finset.exists_mem_ne hac_ge2 tstar
  have ht3Sa : t₃ ∈ K.filter (fun t => a ∈ t) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht3m).1, (Finset.mem_filter.mp ht3m).2 (Finset.mem_insert_self a {c})⟩
  rw [hSaEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht3Sa
  have ht3eq2 : t₃ = t₂ := by
    rcases ht3Sa with h | h | h
    · exact absurd h ht3ne0
    · exfalso; have hc1 : c ∈ t₁ := h ▸ (Finset.mem_filter.mp ht3m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      rw [ht1_eq] at hc1; simp [hca, hbc.symm, hxc.symm] at hc1
    · exact h
  have hacxK : ({a, c, x} : Finset (Fin 14)) ∈ K := by
    have hc2 : c ∈ t₂ := ht3eq2 ▸ (Finset.mem_filter.mp ht3m).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have heq : ({a, c, x} : Finset (Fin 14)) = t₂ := Finset.eq_of_subset_of_card_le
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact hax2 (by simp); exact hc2; exact hax2 (by simp))
      (by rw [hK3 t₂ ht2K, Finset.card_insert_of_notMem (by simp [hca.symm, hxa.symm]), Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton])
    rw [heq]; exact ht2K
  have hno_bcx : ({b, c, x} : Finset (Fin 14)) ∉ K := by
    intro hbcxK
    have h1x : ({x, a, b} : Finset (Fin 14)) ∈ K := by
      have : ({x, a, b} : Finset (Fin 14)) = {a, b, x} := by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact habxK
    have h2x : ({x, a, c} : Finset (Fin 14)) ∈ K := by
      have : ({x, a, c} : Finset (Fin 14)) = {a, c, x} := by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact hacxK
    have h3x : ({x, b, c} : Finset (Fin 14)) ∈ K := by
      have : ({x, b, c} : Finset (Fin 14)) = {b, c, x} := by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact hbcxK
    exact link_no_triangle_of_vdeg_four_five K hK3 heven hba.symm hca.symm hbc hxa hxb hxc
      (hact_out x hx_out ({a, b, x}) habxK (by simp)) h1x h2x h3x
  -- Let `Sbc := K.filter ({b, c} ⊆ ·)` (`|Sbc| = 4`), so `Sbc.erase tstar` gives 3 distinct vertices `Y = {y₁, y₂, y₃} ⊆ V12 \ tstar`, `x ∉ Y`!
  let Sbc := K.filter (fun t => ({b, c} : Finset (Fin 14)) ⊆ t)
  have hSbc_er3 : (Sbc.erase tstar).card = 3 := by
    have hm : tstar ∈ Sbc := Finset.mem_filter.mpr ⟨htsK, by rw [hts_eq]; intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
    rw [Finset.card_erase_of_mem hm]; exact by change Sbc.card = 4 at hdeg_bc4; omega
  let Y : Finset (Fin 14) := (Sbc.erase tstar).biUnion (fun t => (t.erase b).erase c)
  have hY3 : Y.card = 3 := by
    have hinj : ∀ t ∈ Sbc.erase tstar, ((t.erase b).erase c).card = 1 := by
      intro t ht; have htS := (Finset.mem_erase.mp ht).2; have hsub' := (Finset.mem_filter.mp htS).2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩),
          Finset.card_erase_of_mem (hsub' (Finset.mem_insert_self b {c})), hK3 t (Finset.mem_filter.mp htS).1]
    have hdisj : ∀ t₁ ∈ Sbc.erase tstar, ∀ t₂ ∈ Sbc.erase tstar, t₁ ≠ t₂ →
        Disjoint ((t₁.erase b).erase c) ((t₂.erase b).erase c) := by
      intro t₁ h1 t₂ h2 hne; rw [Finset.disjoint_left]; intro w hw1 hw2
      obtain ⟨w₁, h1eq⟩ := Finset.card_eq_one.mp (hinj t₁ h1)
      obtain ⟨w₂, h2eq⟩ := Finset.card_eq_one.mp (hinj t₂ h2)
      have h1w : w = w₁ := Finset.mem_singleton.mp (h1eq ▸ hw1)
      have h2w : w = w₂ := Finset.mem_singleton.mp (h2eq ▸ hw2)
      have ht1' : t₁ = {b, c, w₁} := by
        have hs := (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2
        rw [← Finset.insert_erase (hs (Finset.mem_insert_self b {c})),
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hbc.symm, hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩), h1eq]
      have ht2' : t₂ = {b, c, w₂} := by
        have hs := (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
        rw [← Finset.insert_erase (hs (Finset.mem_insert_self b {c})),
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hbc.symm, hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩), h2eq]
      exact hne (by rw [ht1', ht2', ← h1w, ← h2w])
    rw [Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hdisj t₁ h1 t₂ h2 hne),
        Finset.sum_congr rfl hinj, Finset.sum_const, smul_eq_mul, mul_one, hSbc_er3]
  have hY_props : ∀ y ∈ Y, y ∈ V12 \ tstar ∧ y ≠ x ∧ ({b, c, y} : Finset (Fin 14)) ∈ K := by
    intro y hy; rcases Finset.mem_biUnion.mp hy with ⟨t, htEr, hyt⟩
    have htne := (Finset.mem_erase.mp htEr).1; have htS := (Finset.mem_erase.mp htEr).2
    have htK := (Finset.mem_filter.mp htS).1; have hbc' := (Finset.mem_filter.mp htS).2
    have hyc : y ≠ c := (Finset.mem_erase.mp hyt).1
    have hyb : y ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hyt).2).1
    have hy_in : y ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hyt).2).2
    have ht_eq : t = {b, c, y} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hq | hq | hq
        · rw [hq]; exact hbc' (Finset.mem_insert_self b {c})
        · rw [hq]; exact hbc' (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
        · rw [hq]; exact hy_in
      · rw [hK3 t htK, Finset.card_insert_of_notMem (by simp [hbc, hyb.symm]),
            Finset.card_insert_of_notMem (by simp [hyc.symm]), Finset.card_singleton]
    have hya : y ≠ a := fun h => htne (by rw [ht_eq, hts_eq, h]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    have hbcyK : ({b, c, y} : Finset (Fin 14)) ∈ K := ht_eq ▸ htK
    have hyx : y ≠ x := fun h => hno_bcx (h ▸ hbcyK)
    exact ⟨Finset.mem_sdiff.mpr ⟨hKV12 t htK hy_in, by rw [hts_eq]; simp [hya, hyb, hyc]⟩, hyx, hbcyK⟩
  have hx_notY : x ∉ Y := fun h => (hY_props x h).2.1 rfl
  -- Exactly like in Step 2: at EACH `v ∈ {b, c}`, `Base_v = insert {a, v, x} Sbc` has `5` triangles,
  -- and the `4` vertices `insert x Y` each need another triangle in `Rv := (K.filter (v ∈ ·)) \ Base_v` (`|Rv| ≤ 2`),
  -- forcing **`dK b = 7`**, **`dK c = 7`**, and `Rv` pairs `insert x Y` into `{v, x, r_v}` and `{v, s_v, t_v}`!
  have hpair_bc : ∀ (v w : Fin 14), (v = b ∧ w = c) ∨ (v = c ∧ w = b) →
      dK v = 7 ∧ ∃ r ∈ Y, ∃ s ∈ Y, ∃ t ∈ Y, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
        ({v, x, r} : Finset (Fin 14)) ∈ K ∧ ({v, s, t} : Finset (Fin 14)) ∈ K := by
    intro v w hvw
    have hv_ts : v ∈ tstar := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hva : v ≠ a := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxv : x ≠ v := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxb; exact hxc
    have hv7 : dK v ≤ 7 := by dsimp only [dK]; rcases hdeg_in v hv_ts with h | h | h <;> omega
    have havxK : ({a, v, x} : Finset (Fin 14)) ∈ K := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact habxK; exact hacxK
    let Base := insert ({a, v, x} : Finset (Fin 14)) Sbc
    have havx_not_Sbc : ({a, v, x} : Finset (Fin 14)) ∉ Sbc := fun hm => by
      have hw_in : w ∈ ({a, v, x} : Finset (Fin 14)) := by
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Finset.mem_filter.mp hm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        · exact (Finset.mem_filter.mp hm).2 (Finset.mem_insert_self w {v})
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hba, hca, hbc, hbc.symm, hxb.symm, hxc.symm] at hw_in
    have hBase5 : Base.card = 5 := by rw [Finset.card_insert_of_notMem havx_not_Sbc]; change Sbc.card = 4 at hdeg_bc4; omega
    have hBase_sub : Base ⊆ K.filter (fun t => v ∈ t) := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | htS
      · exact Finset.mem_filter.mpr ⟨havxK, by simp⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htS).1, by
          rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (Finset.mem_filter.mp htS).2 (Finset.mem_insert_self v {w})
          · exact (Finset.mem_filter.mp htS).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    let Rv := (K.filter (fun t => v ∈ t)) \ Base
    have hRv_le2 : Rv.card ≤ 2 := by
      have := Finset.card_sdiff_of_subset hBase_sub
      dsimp only [dK] at hv7; dsimp only [Rv]; omega
    have hXY4 : (insert x Y).card = 4 := by rw [Finset.card_insert_of_notMem hx_notY, hY3]
    have hXY_sub : insert x Y ⊆ Rv.biUnion (fun t => t.erase v) := by
      intro z hz; rcases Finset.mem_insert.mp hz with hzx | hzY
      · rw [hzx]
        -- `z = x`: `{a, v, x} ∈ K`, `{v, x}` has deg `≥ 2` -> gives `t' ≠ {a, v, x}`, and `t' ∉ Sbc` (since `x ∉ t` for `t ∈ Sbc`!)
        have hvx_ge2 : 2 ≤ degE {v, x} := by
          have hm : ({a, v, x} : Finset (Fin 14)) ∈ K.filter (fun s => ({v, x} : Finset (Fin 14)) ⊆ s) :=
            Finset.mem_filter.mpr ⟨havxK, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
          rcases heven {v, x} (Finset.card_pair hxv.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
        obtain ⟨t', ht'm, ht'ne⟩ := Finset.exists_mem_ne hvx_ge2 {a, v, x}
        have ht'K := (Finset.mem_filter.mp ht'm).1; have hvx' := (Finset.mem_filter.mp ht'm).2
        have ht'_not_Sbc : t' ∉ Sbc := fun hS => by
          have hbc' := (Finset.mem_filter.mp hS).2
          have hx_in := hvx' (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
          have hc3 : ({b, c, x} : Finset (Fin 14)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hbc, hxb.symm]), Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton]
          have heq : ({b, c, x} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le
            (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact hbc' (by simp); exact hbc' (by simp); exact hx_in)
            (by rw [hc3, hK3 t' ht'K])
          exact hno_bcx (heq ▸ ht'K)
        exact Finset.mem_biUnion.mpr ⟨t', Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht'K, hvx' (Finset.mem_insert_self v {x})⟩,
          by simp [Base, ht'ne, ht'_not_Sbc]⟩, Finset.mem_erase.mpr ⟨hxv, hvx' (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))⟩⟩
      · -- `z ∈ Y`: `{b, c, z} ∈ K` is the unique triangle of `Base` containing `z`!
        obtain ⟨hz_out, hzx, hbczK⟩ := hY_props z hzY
        have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ hv_ts)
        have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ ha_ts)
        have hzb : z ≠ b := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ hb_ts)
        have hzc : z ≠ c := fun h => (Finset.mem_sdiff.mp hz_out).2 (h ▸ hc_ts)
        have hvz_ge2 : 2 ≤ degE {v, z} := by
          have hm : ({b, c, z} : Finset (Fin 14)) ∈ K.filter (fun s => ({v, z} : Finset (Fin 14)) ⊆ s) :=
            Finset.mem_filter.mpr ⟨hbczK, by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)⟩
          rcases heven {v, z} (Finset.card_pair hzv.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
        obtain ⟨t', ht'm, ht'ne⟩ := Finset.exists_mem_ne hvz_ge2 {b, c, z}
        have ht'K := (Finset.mem_filter.mp ht'm).1; have hvz' := (Finset.mem_filter.mp ht'm).2
        have ht'_not_avx : t' ≠ {a, v, x} := fun h => by
          have hz_in : z ∈ ({a, v, x} : Finset (Fin 14)) := h ▸ hvz' (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
          simp [hza, hzv, hzx] at hz_in
        have ht'_not_Sbc : t' ∉ Sbc := fun hS => by
          have hbc' := (Finset.mem_filter.mp hS).2
          have hc3 : ({b, c, z} : Finset (Fin 14)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hbc, hzb.symm]), Finset.card_insert_of_notMem (by simp [hzc.symm]), Finset.card_singleton]
          have heq : ({b, c, z} : Finset (Fin 14)) = t' := Finset.eq_of_subset_of_card_le
            (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact hbc' (by simp); exact hbc' (by simp); exact hvz' (by simp))
            (by rw [hc3, hK3 t' ht'K])
          exact ht'ne heq.symm
        exact Finset.mem_biUnion.mpr ⟨t', Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht'K, hvz' (Finset.mem_insert_self v {z})⟩,
          by simp [Base, ht'_not_avx, ht'_not_Sbc]⟩, Finset.mem_erase.mpr ⟨hzv, hvz' (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))⟩⟩
    have hbi_le : (Rv.biUnion (fun t => t.erase v)).card ≤ 2 * Rv.card := by
      calc (Rv.biUnion (fun t => t.erase v)).card ≤ ∑ t ∈ Rv, (t.erase v).card := Finset.card_biUnion_le
        _ = 2 * Rv.card := by
          rw [Finset.sum_congr rfl (fun t ht => by
            have htS := (Finset.mem_sdiff.mp ht).1
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp htS).2, hK3 t (Finset.mem_filter.mp htS).1]),
            Finset.sum_const, smul_eq_mul, mul_comm]
    have hRv2 : Rv.card = 2 := by have := Finset.card_le_card hXY_sub; omega
    have hdv7 : dK v = 7 := by
      have := Finset.card_sdiff_of_subset hBase_sub
      dsimp only [Rv] at hRv2; dsimp only [dK] at hv7 ⊢; omega
    obtain ⟨T₁, T₂, _, hRvEq⟩ := Finset.card_eq_two.mp hRv2
    have hT1R : T₁ ∈ Rv := hRvEq ▸ Finset.mem_insert_self T₁ {T₂}
    have hT2R : T₂ ∈ Rv := hRvEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂)
    have hbi_eq : (T₁.erase v) ∪ (T₂.erase v) = insert x Y := by
      symm; apply Finset.eq_of_subset_of_card_le
      · have : Rv.biUnion (fun t => t.erase v) = (T₁.erase v) ∪ (T₂.erase v) := by rw [hRvEq]; simp
        rw [← this]; exact hXY_sub
      · have := Finset.card_union_le (T₁.erase v) (T₂.erase v)
        have c1 : (T₁.erase v).card = 2 := by
          have hs := (Finset.mem_sdiff.mp hT1R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₁ (Finset.mem_filter.mp hs).1]
        have c2 : (T₂.erase v).card = 2 := by
          have hs := (Finset.mem_sdiff.mp hT2R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₂ (Finset.mem_filter.mp hs).1]
        omega
    have hdj12 : Disjoint (T₁.erase v) (T₂.erase v) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have := Finset.card_union_add_card_inter (T₁.erase v) (T₂.erase v)
      have c1 : (T₁.erase v).card = 2 := by
        have hs := (Finset.mem_sdiff.mp hT1R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₁ (Finset.mem_filter.mp hs).1]
      have c2 : (T₂.erase v).card = 2 := by
        have hs := (Finset.mem_sdiff.mp hT2R).1; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hs).2, hK3 T₂ (Finset.mem_filter.mp hs).1]
      rw [hbi_eq, hXY4] at this; omega
    have hex_from : ∀ (Tx Tst : Finset (Fin 14)), Tx ∈ Rv → Tst ∈ Rv →
        (Tx.erase v) ∪ (Tst.erase v) = insert x Y → Disjoint (Tx.erase v) (Tst.erase v) →
        x ∈ Tx.erase v →
        ∃ r ∈ Y, ∃ s ∈ Y, ∃ t ∈ Y, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
          ({v, x, r} : Finset (Fin 14)) ∈ K ∧ ({v, s, t} : Finset (Fin 14)) ∈ K := by
      intro Tx Tst hTxR hTstR hun hdj hxTx
      have hTxS := (Finset.mem_sdiff.mp hTxR).1; have hTstS := (Finset.mem_sdiff.mp hTstR).1
      have hTxK := (Finset.mem_filter.mp hTxS).1; have hvTx := (Finset.mem_filter.mp hTxS).2
      have hTstK := (Finset.mem_filter.mp hTstS).1; have hvTst := (Finset.mem_filter.mp hTstS).2
      obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxTx, Finset.card_erase_of_mem hvTx, hK3 Tx hTxK] : ((Tx.erase v).erase x).card = 1)
      obtain ⟨s, t, hst, hstEq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvTst, hK3 Tst hTstK] : (Tst.erase v).card = 2)
      have hr_er : r ∈ (Tx.erase v).erase x := hrEq ▸ Finset.mem_singleton_self r
      have hrx : r ≠ x := (Finset.mem_erase.mp hr_er).1; have hrTx : r ∈ Tx.erase v := (Finset.mem_erase.mp hr_er).2
      have hsTst : s ∈ Tst.erase v := hstEq ▸ Finset.mem_insert_self s {t}
      have htTst : t ∈ Tst.erase v := hstEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
      have hsx : s ≠ x := fun h => Finset.disjoint_left.mp hdj hxTx (h ▸ hsTst)
      have htx : t ≠ x := fun h => Finset.disjoint_left.mp hdj hxTx (h ▸ htTst)
      have hrs : r ≠ s := fun h => Finset.disjoint_left.mp hdj hrTx (h ▸ hsTst)
      have hrt : r ≠ t := fun h => Finset.disjoint_left.mp hdj hrTx (h ▸ htTst)
      have hrY : r ∈ Y := (Finset.mem_insert.mp (hun ▸ Finset.mem_union_left _ hrTx)).resolve_left hrx
      have hsY : s ∈ Y := (Finset.mem_insert.mp (hun ▸ Finset.mem_union_right _ hsTst)).resolve_left hsx
      have htY : t ∈ Y := (Finset.mem_insert.mp (hun ▸ Finset.mem_union_right _ htTst)).resolve_left htx
      have hTx_eq : Tx = {v, x, r} := by rw [← Finset.insert_erase hvTx, ← Finset.insert_erase hxTx, hrEq]
      have hTst_eq : Tst = {v, s, t} := by rw [← Finset.insert_erase hvTst, hstEq]
      exact ⟨r, hrY, s, hsY, t, htY, hrs, hrt, hst, hTx_eq ▸ hTxK, hTst_eq ▸ hTstK⟩
    have hx_in_un : x ∈ (T₁.erase v) ∪ (T₂.erase v) := hbi_eq.symm ▸ Finset.mem_insert_self x Y
    refine ⟨hdv7, ?_⟩
    rcases Finset.mem_union.mp hx_in_un with hx1 | hx2
    · exact hex_from T₁ T₂ hT1R hT2R hbi_eq hdj12 hx1
    · exact hex_from T₂ T₁ hT2R hT1R (by rw [Finset.union_comm]; exact hbi_eq) hdj12.symm hx2
  obtain ⟨hdb7, rb, hrbY, sb, hsbY, tb, htbY, hrbsb, hrbtb, hsbtb, hbxr, hbst⟩ := hpair_bc b c (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hdc7, rc, hrcY, sc, hscY, tc, htcY, hrcsc, hrctc, hsctc, hcxr, hcst⟩ := hpair_bc c b (Or.inr ⟨rfl, rfl⟩)
  -- Case 1: `rb = rc` -> `{sb, tb} = {sc, tc}` -> `{b, c, sb}, {b, sb, tb}, {c, sb, tb} ∈ K` -> triangle `{b, c, tb}` in `link_K(sb)`!
  by_cases hrr : rb = rc
  · subst hrr
    have hY_rb : Y = {rb, sb, tb} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
      · rw [hY3, Finset.card_insert_of_notMem (by simp [hrbsb, hrbtb]), Finset.card_insert_of_notMem (by simp [hsbtb]), Finset.card_singleton]
    have hY_rc : Y = {rb, sc, tc} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
      · rw [hY3, Finset.card_insert_of_notMem (by simp [hrcsc, hrctc]), Finset.card_insert_of_notMem (by simp [hsctc]), Finset.card_singleton]
    have hst_eq : ({sb, tb} : Finset (Fin 14)) = {sc, tc} := by
      have h1' : Y.erase rb = {sb, tb} := by rw [hY_rb, Finset.erase_insert (by simp [hrbsb, hrbtb])]
      have h2' : Y.erase rb = {sc, tc} := by rw [hY_rc, Finset.erase_insert (by simp [hrcsc, hrctc])]
      exact h1'.symm.trans h2'
    have hcst' : ({c, sb, tb} : Finset (Fin 14)) ∈ K := by
      rw [congrArg (insert c) hst_eq]; exact hcst
    obtain ⟨hsb_out, _, hbc_sb⟩ := hY_props sb hsbY
    obtain ⟨htb_out, _, _⟩ := hY_props tb htbY
    have hsb_b : sb ≠ b := fun h => (Finset.mem_sdiff.mp hsb_out).2 (h ▸ hb_ts)
    have hsb_c : sb ≠ c := fun h => (Finset.mem_sdiff.mp hsb_out).2 (h ▸ hc_ts)
    have htb_b : tb ≠ b := fun h => (Finset.mem_sdiff.mp htb_out).2 (h ▸ hb_ts)
    have htb_c : tb ≠ c := fun h => (Finset.mem_sdiff.mp htb_out).2 (h ▸ hc_ts)
    have h1s : ({sb, b, c} : Finset (Fin 14)) ∈ K := by
      rw [Finset.insert_comm sb b, Finset.pair_comm sb c]; exact hbc_sb
    have h2s : ({sb, b, tb} : Finset (Fin 14)) ∈ K := by
      rw [Finset.insert_comm sb b]; exact hbst
    have h3s : ({sb, c, tb} : Finset (Fin 14)) ∈ K := by
      rw [Finset.insert_comm sb c]; exact hcst'
    exact link_no_triangle_of_vdeg_four_five K hK3 heven hbc htb_b.symm htb_c.symm hsb_b hsb_c hsbtb
      (hact_out sb hsb_out ({b, c, sb}) hbc_sb (by simp)) h1s h2s h3s
  · -- Case 2: `rb ≠ rc`! Let `y₃` be the 3rd element of `Y = {rb, rc, y₃}`!
    -- Then `C_0 = {a, b, c, x, rb, rc, y₃}` (7 vertices!) has:
    --   `dK x = 5`, `dK rb = 5`, `dK rc = 5`, `dK y₃ = 4`, `dK a = 3`, `dK b = 7`, `dK c = 7`!
    --   AND `C_0` is COMPLETELY CLOSED (all 7 vertices have their full degrees inside `C_0`),
    --   leaving `C_1 := (V12 \ tstar) \ {x, rb, rc, y₃}` (`|C_1| = 5`) with `2*v4(C_1) + v5(C_1) = 15 - (2*1 + 3 + 0 + 2*2) = 6`!
    --   Since any vertex `w ∈ C_1` with `dK w = 4` needs `≥ 4` neighbors in `C_1` (`|active(C_1)| ≥ 5`),
    --   and `dK w = 5` needs `≥ 5` neighbors in `C_1` (`|active(C_1)| ≥ 6 > 5`),
    --   we get `v5(C_1) = 0` AND `v4(C_1) = 3` (`|active(C_1)| = 3 < 5`), CONTRADICTION!
    have hY_rb : Y = {rb, sb, tb} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
      · rw [hY3, Finset.card_insert_of_notMem (by simp [hrbsb, hrbtb]), Finset.card_insert_of_notMem (by simp [hsbtb]), Finset.card_singleton]
    have hY_rc : Y = {rc, sc, tc} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
      · rw [hY3, Finset.card_insert_of_notMem (by simp [hrcsc, hrctc]), Finset.card_insert_of_notMem (by simp [hsctc]), Finset.card_singleton]
    obtain ⟨y₃, hy3Eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hrr, hrcY⟩),
          Finset.card_erase_of_mem hrbY, hY3] : ((Y.erase rb).erase rc).card = 1)
    have hy3m : y₃ ∈ (Y.erase rb).erase rc := hy3Eq ▸ Finset.mem_singleton_self y₃
    have hy3_rc : y₃ ≠ rc := (Finset.mem_erase.mp hy3m).1
    have hy3_rb : y₃ ≠ rb := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3m).2).1
    have hy3Y : y₃ ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3m).2).2
    have hbst_eq : ({b, rc, y₃} : Finset (Fin 14)) ∈ K := by
      have hpair : ({sb, tb} : Finset (Fin 14)) = {rc, y₃} := by
        have h1' : Y.erase rb = {sb, tb} := by rw [hY_rb, Finset.erase_insert (by simp [hrbsb, hrbtb])]
        have h2' : Y.erase rb = {rc, y₃} := by rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hrr, hrcY⟩), hy3Eq]
        exact h1'.symm.trans h2'
      rw [congrArg (insert b) hpair.symm]; exact hbst
    have hcst_eq : ({c, rb, y₃} : Finset (Fin 14)) ∈ K := by
      have hpair : ({sc, tc} : Finset (Fin 14)) = {rb, y₃} := by
        have h1' : Y.erase rc = {sc, tc} := by rw [hY_rc, Finset.erase_insert (by simp [hrcsc, hrctc])]
        have h2' : Y.erase rc = {rb, y₃} := by
          have h' : (Y.erase rc).erase rb = {y₃} := by rw [Finset.erase_right_comm, hy3Eq]
          rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨hrr, hrbY⟩), h']
        exact h1'.symm.trans h2'
      rw [congrArg (insert c) hpair.symm]; exact hcst
    obtain ⟨hrb_out, hrb_x, hbc_rb⟩ := hY_props rb hrbY
    obtain ⟨hrc_out, hrc_x, hbc_rc⟩ := hY_props rc hrcY
    obtain ⟨hy3_out, hy3_x, hbc_y3⟩ := hY_props y₃ hy3Y
    have hrb_a : rb ≠ a := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ ha_ts)
    have hrb_b : rb ≠ b := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ hb_ts)
    have hrb_c : rb ≠ c := fun h => (Finset.mem_sdiff.mp hrb_out).2 (h ▸ hc_ts)
    have hrc_a : rc ≠ a := fun h => (Finset.mem_sdiff.mp hrc_out).2 (h ▸ ha_ts)
    have hrc_b : rc ≠ b := fun h => (Finset.mem_sdiff.mp hrc_out).2 (h ▸ hb_ts)
    have hrc_c : rc ≠ c := fun h => (Finset.mem_sdiff.mp hrc_out).2 (h ▸ hc_ts)
    have hy3_a : y₃ ≠ a := fun h => (Finset.mem_sdiff.mp hy3_out).2 (h ▸ ha_ts)
    have hy3_b : y₃ ≠ b := fun h => (Finset.mem_sdiff.mp hy3_out).2 (h ▸ hb_ts)
    have hy3_c : y₃ ≠ c := fun h => (Finset.mem_sdiff.mp hy3_out).2 (h ▸ hc_ts)
    -- Force `{x, rb, rc} ∈ K` and `dK x = 5`:
    let X4 : Finset (Finset (Fin 14)) := {{a, b, x}, {a, c, x}, {b, x, rb}, {c, x, rc}}
    have hX4sub : X4 ⊆ K.filter (fun t => x ∈ t) := by
      intro t ht; simp only [X4, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
    have hX4card : X4.card = 4 := by
      have m1 : ({a, b, x} : Finset (Fin 14)) ∉ ({ {a, c, x}, {b, x, rb}, {c, x, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
        · have : b ∈ ({a, c, x} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba, hbc, hxb.symm] at this
        · have : a ∈ ({b, x, rb} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba.symm, hxa.symm, hrb_a.symm] at this
        · have : a ∈ ({c, x, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hca.symm, hxa.symm, hrc_a.symm] at this
      have m2 : ({a, c, x} : Finset (Fin 14)) ∉ ({ {b, x, rb}, {c, x, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · have : a ∈ ({b, x, rb} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hba.symm, hxa.symm, hrb_a.symm] at this
        · have : a ∈ ({c, x, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hca.symm, hxa.symm, hrc_a.symm] at this
      have m3 : ({b, x, rb} : Finset (Fin 14)) ∉ ({ {c, x, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_singleton]; intro h
        have : b ∈ ({c, x, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hxb.symm, hrc_b.symm] at this
      rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2, Finset.card_insert_of_notMem m3, Finset.card_singleton]
    have hxrb_ge2 : 2 ≤ degE {x, rb} := by
      have hm : ({b, x, rb} : Finset (Fin 14)) ∈ K.filter (fun s => ({x, rb} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨hbxr, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
      rcases heven {x, rb} (Finset.card_pair hrb_x.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨tx, htxm, htxne⟩ := Finset.exists_mem_ne hxrb_ge2 {b, x, rb}
    have htxK := (Finset.mem_filter.mp htxm).1; have hxrb' := (Finset.mem_filter.mp htxm).2
    have htx_not : tx ∉ X4 := by
      intro hm; simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hm
      have hrb_in := hxrb' (Finset.mem_insert_of_mem (Finset.mem_singleton_self rb))
      rcases hm with rfl | rfl | rfl | rfl
      · simp [hrb_a, hrb_b, hrb_x] at hrb_in
      · simp [hrb_a, hrb_c, hrb_x] at hrb_in
      · exact htxne rfl
      · simp [hrb_c, hrb_x, hrr] at hrb_in
    have hdx5 : dK x = 5 := by
      have hge5 : 5 ≤ dK x := by
        have := Finset.card_le_card (Finset.insert_subset (Finset.mem_filter.mpr ⟨htxK, hxrb' (Finset.mem_insert_self x {rb})⟩) hX4sub)
        rw [Finset.card_insert_of_notMem htx_not, hX4card] at this; exact this
      have hle5 : dK x ≤ 5 := by dsimp only [dK]; rcases hdeg_out x hx_out with h | h | h <;> omega
      omega
    have hSx_eq : K.filter (fun t => x ∈ t) = insert tx X4 := by
      symm; apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨htxK, hxrb' (Finset.mem_insert_self x {rb})⟩) hX4sub
      · change dK x ≤ _; rw [hdx5, Finset.card_insert_of_notMem htx_not, hX4card]
    have hxrc_ge2 : 2 ≤ degE {x, rc} := by
      have hm : ({c, x, rc} : Finset (Fin 14)) ∈ K.filter (fun s => ({x, rc} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨hcxr, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
      rcases heven {x, rc} (Finset.card_pair hrc_x.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨tx', htx'm, htx'ne⟩ := Finset.exists_mem_ne hxrc_ge2 {c, x, rc}
    have htx'Sx : tx' ∈ K.filter (fun t => x ∈ t) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htx'm).1, (Finset.mem_filter.mp htx'm).2 (Finset.mem_insert_self x {rc})⟩
    rw [hSx_eq, Finset.mem_insert] at htx'Sx
    have htx'eq : tx' = tx := by
      rcases htx'Sx with h | h4
      · exact h
      · exfalso; simp only [X4, Finset.mem_insert, Finset.mem_singleton] at h4
        have hrc_in := (Finset.mem_filter.mp htx'm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self rc))
        rcases h4 with rfl | rfl | rfl | rfl
        · simp [hrc_a, hrc_b, hrc_x] at hrc_in
        · simp [hrc_a, hrc_c, hrc_x] at hrc_in
        · simp [hrc_b, hrc_x, Ne.symm hrr] at hrc_in
        · exact htx'ne rfl
    have hrc_tx : rc ∈ tx := htx'eq ▸ (Finset.mem_filter.mp htx'm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self rc))
    have hxr_rcK : ({x, rb, rc} : Finset (Fin 14)) ∈ K := by
      have heq : ({x, rb, rc} : Finset (Fin 14)) = tx := Finset.eq_of_subset_of_card_le
        (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact hxrb' (by simp); exact hxrb' (by simp); exact hrc_tx)
        (by rw [hK3 tx htxK, Finset.card_insert_of_notMem (by simp [hrb_x.symm, hrc_x.symm]), Finset.card_insert_of_notMem (by simp [hrr]), Finset.card_singleton])
      rw [heq]; exact htxK
    -- Force `{rb, rc, y₃} ∈ K` and `dK rb = 5`!
    let RB4 : Finset (Finset (Fin 14)) := {{b, c, rb}, {b, x, rb}, {c, rb, y₃}, {x, rb, rc}}
    have hRB4sub : RB4 ⊆ K.filter (fun t => rb ∈ t) := by
      intro t ht; simp only [RB4, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
    have hRB4card : RB4.card = 4 := by
      have m1 : ({b, c, rb} : Finset (Fin 14)) ∉ ({ {b, x, rb}, {c, rb, y₃}, {x, rb, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
        · have : c ∈ ({b, x, rb} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc.symm, hxc.symm, hrb_c.symm] at this
        · have : b ∈ ({c, rb, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hrb_b.symm, hy3_b.symm] at this
        · have : b ∈ ({x, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hxb.symm, hrb_b.symm, hrc_b.symm] at this
      have m2 : ({b, x, rb} : Finset (Fin 14)) ∉ ({ {c, rb, y₃}, {x, rb, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · have : b ∈ ({c, rb, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hrb_b.symm, hy3_b.symm] at this
        · have : b ∈ ({x, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hxb.symm, hrb_b.symm, hrc_b.symm] at this
      have m3 : ({c, rb, y₃} : Finset (Fin 14)) ∉ ({ {x, rb, rc} } : Finset (Finset (Fin 14))) := by
        simp only [Finset.mem_singleton]; intro h
        have : c ∈ ({x, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hxc.symm, hrb_c.symm, hrc_c.symm] at this
      rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2, Finset.card_insert_of_notMem m3, Finset.card_singleton]
    have hrbrc_ge2 : 2 ≤ degE {rb, rc} := by
      have hm : ({x, rb, rc} : Finset (Fin 14)) ∈ K.filter (fun s => ({rb, rc} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨hxr_rcK, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
      rcases heven {rb, rc} (Finset.card_pair hrr) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨trb, htrbm, htrbne⟩ := Finset.exists_mem_ne hrbrc_ge2 {x, rb, rc}
    have htrbK := (Finset.mem_filter.mp htrbm).1; have hrbrc' := (Finset.mem_filter.mp htrbm).2
    have htrb_not : trb ∉ RB4 := by
      intro hm; simp only [RB4, Finset.mem_insert, Finset.mem_singleton] at hm
      have hrc_in := hrbrc' (Finset.mem_insert_of_mem (Finset.mem_singleton_self rc))
      rcases hm with rfl | rfl | rfl | rfl
      · simp [hrc_b, hrc_c, Ne.symm hrr] at hrc_in
      · simp [hrc_b, hrc_x, Ne.symm hrr] at hrc_in
      · simp [hrc_c, Ne.symm hrr, hy3_rc.symm] at hrc_in
      · exact htrbne rfl
    have hdrb5 : dK rb = 5 := by
      have hge5 : 5 ≤ dK rb := by
        have := Finset.card_le_card (Finset.insert_subset (Finset.mem_filter.mpr ⟨htrbK, hrbrc' (Finset.mem_insert_self rb {rc})⟩) hRB4sub)
        rw [Finset.card_insert_of_notMem htrb_not, hRB4card] at this; exact this
      have hle5 : dK rb ≤ 5 := by dsimp only [dK]; rcases hdeg_out rb hrb_out with h | h | h <;> omega
      omega
    have hSrb_eq : K.filter (fun t => rb ∈ t) = insert trb RB4 := by
      symm; apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨htrbK, hrbrc' (Finset.mem_insert_self rb {rc})⟩) hRB4sub
      · change dK rb ≤ _; rw [hdrb5, Finset.card_insert_of_notMem htrb_not, hRB4card]
    have hrby3_ge2 : 2 ≤ degE {rb, y₃} := by
      have hm : ({c, rb, y₃} : Finset (Fin 14)) ∈ K.filter (fun s => ({rb, y₃} : Finset (Fin 14)) ⊆ s) :=
        Finset.mem_filter.mpr ⟨hcst_eq, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp⟩
      rcases heven {rb, y₃} (Finset.card_pair hy3_rb.symm) with ⟨m, hm'⟩; have := Finset.card_pos.mpr ⟨_, hm⟩; dsimp only [degE]; omega
    obtain ⟨trb', htrb'm, htrb'ne⟩ := Finset.exists_mem_ne hrby3_ge2 {c, rb, y₃}
    have htrb'S : trb' ∈ K.filter (fun t => rb ∈ t) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htrb'm).1, (Finset.mem_filter.mp htrb'm).2 (Finset.mem_insert_self rb {y₃})⟩
    rw [hSrb_eq, Finset.mem_insert] at htrb'S
    have htrb'eq : trb' = trb := by
      rcases htrb'S with h | h4
      · exact h
      · exfalso; simp only [RB4, Finset.mem_insert, Finset.mem_singleton] at h4
        have hy3_in := (Finset.mem_filter.mp htrb'm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃))
        rcases h4 with rfl | rfl | rfl | rfl
        · simp [hy3_b, hy3_c, hy3_rb] at hy3_in
        · simp [hy3_b, hy3_x, hy3_rb] at hy3_in
        · exact htrb'ne rfl
        · simp [hy3_x, hy3_rb, hy3_rc] at hy3_in
    have hy3_trb : y₃ ∈ trb := htrb'eq ▸ (Finset.mem_filter.mp htrb'm).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃))
    have hrbrcy3K : ({rb, rc, y₃} : Finset (Fin 14)) ∈ K := by
      have heq : ({rb, rc, y₃} : Finset (Fin 14)) = trb := Finset.eq_of_subset_of_card_le
        (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl; exact hrbrc' (by simp); exact hrbrc' (by simp); exact hy3_trb)
        (by rw [hK3 trb htrbK, Finset.card_insert_of_notMem (by simp [hrr, hy3_rb.symm]), Finset.card_insert_of_notMem (by simp [hy3_rc.symm]), Finset.card_singleton])
      rw [heq]; exact htrbK
    -- Now `rc` has 5 distinct triangles `{b,c,rc}, {c,x,rc}, {b,rc,y₃}, {x,rb,rc}, {rb,rc,y₃}` -> `dK rc = 5`!
    have hdrc5 : dK rc = 5 := by
      let RC5 : Finset (Finset (Fin 14)) := {{b, c, rc}, {c, x, rc}, {b, rc, y₃}, {x, rb, rc}, {rb, rc, y₃}}
      have hsub5 : RC5 ⊆ K.filter (fun t => rc ∈ t) := by
        intro t ht; simp only [RC5, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
      have hcard5 : RC5.card = 5 := by
        have m1 : ({b, c, rc} : Finset (Fin 14)) ∉ ({ {c, x, rc}, {b, rc, y₃}, {x, rb, rc}, {rb, rc, y₃} } : Finset (Finset (Fin 14))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h)
          · have : b ∈ ({c, x, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hxb.symm, hrc_b.symm] at this
          · have : c ∈ ({b, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc.symm, hrc_c.symm, hy3_c.symm] at this
          · have : b ∈ ({x, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hxb.symm, hrb_b.symm, hrc_b.symm] at this
          · have : b ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_b.symm, hrc_b.symm, hy3_b.symm] at this
        have m2 : ({c, x, rc} : Finset (Fin 14)) ∉ ({ {b, rc, y₃}, {x, rb, rc}, {rb, rc, y₃} } : Finset (Finset (Fin 14))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
          · have : c ∈ ({b, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc.symm, hrc_c.symm, hy3_c.symm] at this
          · have : c ∈ ({x, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hxc.symm, hrb_c.symm, hrc_c.symm] at this
          · have : c ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_c.symm, hrc_c.symm, hy3_c.symm] at this
        have m3 : ({b, rc, y₃} : Finset (Fin 14)) ∉ ({ {x, rb, rc}, {rb, rc, y₃} } : Finset (Finset (Fin 14))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
          · have : b ∈ ({x, rb, rc} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hxb.symm, hrb_b.symm, hrc_b.symm] at this
          · have : b ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_b.symm, hrc_b.symm, hy3_b.symm] at this
        have m4 : ({x, rb, rc} : Finset (Fin 14)) ∉ ({ {rb, rc, y₃} } : Finset (Finset (Fin 14))) := by
          simp only [Finset.mem_singleton]; intro h
          have : x ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_x.symm, hrc_x.symm, hy3_x.symm] at this
        rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
            Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4, Finset.card_singleton]
      have hge5 := Finset.card_le_card hsub5; rw [hcard5] at hge5
      have hle5 : dK rc ≤ 5 := by dsimp only [dK]; rcases hdeg_out rc hrc_out with h | h | h <;> omega
      dsimp only [dK] at hle5 ⊢; omega
    -- And `y₃` has 4 distinct triangles `{b,c,y₃}, {b,rc,y₃}, {c,rb,y₃}, {rb,rc,y₃}` (a CLOSED 4-cycle link `b-c-rb-rc-b`!),
    -- so EVERY edge `{y₃, b}, {y₃, c}, {y₃, rb}, {y₃, rc}` already has degree `2`, forcing **`dK y₃ = 4`** (no 5th triangle can exist without adding a degree-1 vertex in `link(y₃)`!)
    -- Actually, even easier: we ONLY need `dK y₃ ≥ 4` (so `y₃` is either in `v4` or `v5`!)!
    -- Wait: if `dK y₃ = 4` then `C_0` contributes `2*1 + 3 + 2*2 = 9`, leaving `6` on `C_1` (`|C_1| = 5`);
    -- if `dK y₃ = 5` then `C_0` contributes `2*0 + 4 + 2*2 = 8`, leaving `7` on `C_1` (`|C_1| = 5`)!
    -- WAIT A SECOND!! Check `2*v4(C_1) + v5(C_1) = 6` vs `7` on a closed component `C_1` of size `≤ 5`!!
    -- In BOTH cases (`6` OR `7`), `C_1` has `|C_1| = 5`, so NO vertex in `C_1` can have degree `5` (needs `≥ 5` neighbors in `C_1`, i.e., `|C_1| ≥ 6`!!)!
    -- WAIT: DOES `C_0` REALLY HAVE ZERO EDGES TO `C_1` IF WE DON'T PROVE `dK y₃ = 4`?!
    -- Let's prove `dK y₃ = 4` in 10 lines (and hence EVERY vertex in `C_0` has ZERO triangles meeting `C_1`!):
    have hdy3_4 : dK y₃ = 4 := by
      let Y4 : Finset (Finset (Fin 14)) := {{b, c, y₃}, {b, rc, y₃}, {c, rb, y₃}, {rb, rc, y₃}}
      have hsub4 : Y4 ⊆ K.filter (fun t => y₃ ∈ t) := by
        intro t ht; simp only [Y4, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
      have hcard4 : Y4.card = 4 := by
        have m1 : ({b, c, y₃} : Finset (Fin 14)) ∉ ({ {b, rc, y₃}, {c, rb, y₃}, {rb, rc, y₃} } : Finset (Finset (Fin 14))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
          · have : c ∈ ({b, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc.symm, hrc_c.symm, hy3_c.symm] at this
          · have : b ∈ ({c, rb, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hrb_b.symm, hy3_b.symm] at this
          · have : b ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_b.symm, hrc_b.symm, hy3_b.symm] at this
        have m2 : ({b, rc, y₃} : Finset (Fin 14)) ∉ ({ {c, rb, y₃}, {rb, rc, y₃} } : Finset (Finset (Fin 14))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
          · have : b ∈ ({c, rb, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hrb_b.symm, hy3_b.symm] at this
          · have : b ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_b.symm, hrc_b.symm, hy3_b.symm] at this
        have m3 : ({c, rb, y₃} : Finset (Fin 14)) ∉ ({ {rb, rc, y₃} } : Finset (Finset (Fin 14))) := by
          simp only [Finset.mem_singleton]; intro h
          have : c ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_c.symm, hrc_c.symm, hy3_c.symm] at this
        rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2, Finset.card_insert_of_notMem m3, Finset.card_singleton]
      by_contra hne4
      have hdy3_5 : dK y₃ = 5 := by
        have := Finset.card_le_card hsub4; rw [hcard4] at this
        dsimp only [dK] at hne4 ⊢; rcases hdeg_out y₃ hy3_out with h | h | h <;> omega
      have hsdiff1 : ((K.filter (fun t => y₃ ∈ t)) \ Y4).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub4, hcard4]; dsimp only [dK] at hdy3_5; omega
      obtain ⟨t5, ht5Eq⟩ := Finset.card_eq_one.mp hsdiff1
      have ht5m : t5 ∈ (K.filter (fun t => y₃ ∈ t)) \ Y4 := ht5Eq ▸ Finset.mem_singleton_self t5
      have ht5K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht5m).1).1
      have hy3_5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht5m).1).2
      have ht5not := (Finset.mem_sdiff.mp ht5m).2
      -- Pick `w ∈ t5.erase y₃`: `w` CANNOT be in `{b, c, rb, rc}` (each of those 4 edges already has deg 2 in `Y4`,
      -- and `dK y₃ = 5 ⇒ degE {y₃, w} ≤ 2`!), so `{y₃, w}` has deg 1 in `K` (only `t5`!), contradicting `heven`!
      obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy3_5, hK3 t5 ht5K]; omega : 0 < (t5.erase y₃).card)
      have hwy3 : w ≠ y₃ := (Finset.mem_erase.mp hw_er).1
      have hwt5 : w ∈ t5 := (Finset.mem_erase.mp hw_er).2
      have hw_not_Y4 : ∀ t ∈ Y4, w ∉ t := by
        intro t ht hwt
        -- If `w ∈ t ∈ Y4`, then `w ∈ {b, c, rb, rc}` (since `w ≠ y₃`), and EACH of `b, c, rb, rc` lies in 2 triangles of `Y4`!
        have hw4 : w = b ∨ w = c ∨ w = rb ∨ w = rc := by
          simp only [Y4, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;>
            (simp only [Finset.mem_insert, Finset.mem_singleton, hwy3, or_false] at hwt
             rcases hwt with rfl | rfl <;>
               first
               | exact Or.inl rfl
               | exact Or.inr (Or.inl rfl)
               | exact Or.inr (Or.inr (Or.inl rfl))
               | exact Or.inr (Or.inr (Or.inr rfl)))
        have h2inY4 : 2 ≤ (Y4.filter (fun s => w ∈ s)).card := by
          rcases hw4 with hwb | hwc | hwrb | hwrc
          · rw [hwb]
            have hsub2 : ({ {b, c, y₃}, {b, rc, y₃} } : Finset (Finset (Fin 14))) ⊆ Y4.filter (fun s => b ∈ s) := by
              intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp [Y4], by simp⟩
            have hne : ({b, c, y₃} : Finset (Fin 14)) ≠ {b, rc, y₃} := fun h => by
              have : c ∈ ({b, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc.symm, hrc_c.symm, hy3_c.symm] at this
            have := Finset.card_le_card hsub2; rwa [Finset.card_pair hne] at this
          · rw [hwc]
            have hsub2 : ({ {b, c, y₃}, {c, rb, y₃} } : Finset (Finset (Fin 14))) ⊆ Y4.filter (fun s => c ∈ s) := by
              intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp [Y4], by simp⟩
            have hne : ({b, c, y₃} : Finset (Fin 14)) ≠ {c, rb, y₃} := fun h => by
              have : b ∈ ({c, rb, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hbc, hrb_b.symm, hy3_b.symm] at this
            have := Finset.card_le_card hsub2; rwa [Finset.card_pair hne] at this
          · rw [hwrb]
            have hsub2 : ({ {c, rb, y₃}, {rb, rc, y₃} } : Finset (Finset (Fin 14))) ⊆ Y4.filter (fun s => rb ∈ s) := by
              intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp [Y4], by simp⟩
            have hne : ({c, rb, y₃} : Finset (Fin 14)) ≠ {rb, rc, y₃} := fun h => by
              have : c ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_c.symm, hrc_c.symm, hy3_c.symm] at this
            have := Finset.card_le_card hsub2; rwa [Finset.card_pair hne] at this
          · rw [hwrc]
            have hsub2 : ({ {b, rc, y₃}, {rb, rc, y₃} } : Finset (Finset (Fin 14))) ⊆ Y4.filter (fun s => rc ∈ s) := by
              intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp [Y4], by simp⟩
            have hne : ({b, rc, y₃} : Finset (Fin 14)) ≠ {rb, rc, y₃} := fun h => by
              have : b ∈ ({rb, rc, y₃} : Finset (Fin 14)) := (by rw [← h]; simp); simp [hrb_b.symm, hrc_b.symm, hy3_b.symm] at this
            have := Finset.card_le_card hsub2; rwa [Finset.card_pair hne] at this
        have hsub3 : insert t5 (Y4.filter (fun s => w ∈ s)) ⊆ K.filter (fun s => ({y₃, w} : Finset (Fin 14)) ⊆ s) := by
          intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs4
          · exact Finset.mem_filter.mpr ⟨ht5K, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption⟩
          · have hsY := (Finset.mem_filter.mp hs4).1; have hws := (Finset.mem_filter.mp hs4).2
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hsub4 hsY)).1,
              by intro q hq; simp at hq; rcases hq with rfl | rfl; exact (Finset.mem_filter.mp (hsub4 hsY)).2; exact hws⟩
        have ht5_nf : t5 ∉ Y4.filter (fun s => w ∈ s) := fun h => ht5not (Finset.mem_filter.mp h).1
        have h3le := Finset.card_le_card hsub3
        rw [Finset.card_insert_of_notMem ht5_nf] at h3le
        have hle2 := link_edge_deg_le_two_of_vdeg_le_five K hK3 heven hwy3.symm (by dsimp only [dK] at hdy3_5; omega)
        omega
      -- Thus `K.filter ({y₃, w} ⊆ ·) = {t5}` (card 1, odd!), contradicting `heven`!
      have hflt1 : K.filter (fun s => ({y₃, w} : Finset (Fin 14)) ⊆ s) = {t5} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
        · rintro ⟨hsK, hsSub⟩
          have hs_y3 : s ∈ K.filter (fun t => y₃ ∈ t) := Finset.mem_filter.mpr ⟨hsK, hsSub (Finset.mem_insert_self y₃ {w})⟩
          have hws : w ∈ s := hsSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
          by_cases hsY : s ∈ Y4
          · exact absurd hws (hw_not_Y4 s hsY)
          · have : s ∈ (K.filter (fun t => y₃ ∈ t)) \ Y4 := Finset.mem_sdiff.mpr ⟨hs_y3, hsY⟩
            rwa [ht5Eq, Finset.mem_singleton] at this
        · rintro rfl; exact ⟨ht5K, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption⟩
      have hev1 := heven {y₃, w} (Finset.card_pair hwy3.symm)
      rw [hflt1, Finset.card_singleton] at hev1
      rcases hev1 with ⟨m, hm⟩; omega
    -- Now let `C0_out := {x, rb, rc, y₃} ⊆ V12 \ tstar` (`|C0_out| = 4`), `C0 := tstar ∪ C0_out` (`|C0| = 7`),
    -- and `C1 := (V12 \ tstar) \ C0_out` (`|C1| = 5`)!
    -- Notice ALL 12 triangles of `C0` saturate EVERY vertex of `C0` (`a:3, b:7, c:7, x:5, rb:5, rc:5, y₃:4`),
    -- so NO triangle of `K` can intersect BOTH `C0` and `C1`!
    let C0_out : Finset (Fin 14) := {x, rb, rc, y₃}
    let C0 : Finset (Fin 14) := tstar ∪ C0_out
    let C1 : Finset (Fin 14) := (V12 \ tstar) \ C0_out
    have hC0_out_sub : C0_out ⊆ V12 \ tstar := by
      intro q hq; simp only [C0_out, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    have hC0_out_card : C0_out.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hrb_x.symm, hrc_x.symm, hy3_x.symm]),
          Finset.card_insert_of_notMem (by simp [hrr, hy3_rb.symm]),
          Finset.card_insert_of_notMem (by simp [hy3_rc.symm]), Finset.card_singleton]
    have hC1_card : C1.card = 5 := by
      rw [Finset.card_sdiff_of_subset hC0_out_sub, Finset.card_sdiff_of_subset htsV12, hV12, hts3, hC0_out_card]
    -- Compute `2 * v4(C1) + v5(C1) = 6` from `harith`!
    have hts_u6 : (tstar.filter (fun k => dK k = 6)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k hk
      rw [hts_eq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    have hts_u7 : (tstar.filter (fun k => dK k = 7)).card = 2 := by
      have hflt : tstar.filter (fun k => dK k = 7) = {b, c} := by
        ext k; simp only [hts_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hd7⟩
          · omega
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hdb7⟩
          · exact ⟨Or.inr (Or.inr rfl), hdc7⟩
      rw [hflt, Finset.card_pair hbc]
    have hC0_v4 : (C0_out.filter (fun k => dK k = 4)).card = 1 := by
      have hflt : C0_out.filter (fun k => dK k = 4) = {y₃} := by
        ext k; simp only [C0_out, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h4⟩ <;> first | omega | rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hdy3_4⟩
      rw [hflt, Finset.card_singleton]
    have hC0_v5 : (C0_out.filter (fun k => dK k = 5)).card = 3 := by
      have hflt : C0_out.filter (fun k => dK k = 5) = {x, rb, rc} := by
        ext k; simp only [C0_out, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h5⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · omega
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hdx5⟩
          · exact ⟨Or.inr (Or.inl rfl), hdrb5⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hdrc5⟩
      rw [hflt, Finset.card_insert_of_notMem (by simp [hrb_x.symm, hrc_x.symm]),
          Finset.card_insert_of_notMem (by simp [hrr]), Finset.card_singleton]
    have hpart_out : C0_out ∪ C1 = V12 \ tstar := Finset.union_sdiff_of_subset hC0_out_sub
    have hdj_out : Disjoint C0_out C1 := Finset.disjoint_sdiff
    have hC1_arith : 2 * (C1.filter (fun k => dK k = 4)).card + (C1.filter (fun k => dK k = 5)).card = 6 := by
      have h4s : ((V12 \ tstar).filter (fun k => dK k = 4)).card =
          (C0_out.filter (fun k => dK k = 4)).card + (C1.filter (fun k => dK k = 4)).card := by
        rw [← hpart_out, Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdj_out)]
      have h5s : ((V12 \ tstar).filter (fun k => dK k = 5)).card =
          (C0_out.filter (fun k => dK k = 5)).card + (C1.filter (fun k => dK k = 5)).card := by
        rw [← hpart_out, Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdj_out)]
      change 2 * ((V12 \ tstar).filter (fun k => dK k = 4)).card +
        ((V12 \ tstar).filter (fun k => dK k = 5)).card +
        3 * (tstar.filter (fun k => dK k = 6)).card +
        2 * (tstar.filter (fun k => dK k = 7)).card = 15 at harith
      omega
    -- Crucially: EVERY triangle `t ∈ K` containing ANY `v ∈ C0` lies wholly in `C0`!
    -- Why? Count `12` explicit distinct triangles `K0 ⊆ K` wholly inside `C0`:
    --   `tstar={a,b,c}, {a,b,x}, {a,c,x}, {b,c,rb}, {b,c,rc}, {b,c,y₃}, {b,x,rb}, {b,rc,y₃}, {c,x,rc}, {c,rb,y₃}, {x,rb,rc}, {rb,rc,y₃}`!
    -- Every vertex `v ∈ C0` ALREADY achieves its full degree `dK v` inside `K0` (`3,7,7,5,5,5,4`)!
    -- Hence NO triangle of `K` meets BOTH `C0` and `C1`!
    let K0 : Finset (Finset (Fin 14)) :=
      { {a, b, c}, {a, b, x}, {a, c, x}, {b, c, rb}, {b, c, rc}, {b, c, y₃},
        {b, x, rb}, {b, rc, y₃}, {c, x, rc}, {c, rb, y₃}, {x, rb, rc}, {rb, rc, y₃} }
    have hK0sub : K0 ⊆ K := by
      intro t ht; simp only [K0, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hts_eq ▸ htsK
      · exact habxK
      · exact hacxK
      · exact hbc_rb
      · exact hbc_rc
      · exact hbc_y3
      · exact hbxr
      · exact hbst_eq
      · exact hcxr
      · exact hcst_eq
      · exact hxr_rcK
      · exact hrbrcy3K
    have hK0_sum_deg : ∑ v ∈ C0, dK v = 36 := by
      have hC0_disj : Disjoint tstar C0_out := Disjoint.mono_right hC0_out_sub Finset.disjoint_sdiff
      rw [Finset.sum_union hC0_disj, hts_eq,
          Finset.sum_insert (by simp [hba.symm, hca.symm]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
      change (dK a + (dK b + dK c)) + ∑ v ∈ ({x, rb, rc, y₃} : Finset (Fin 14)), dK v = 36
      rw [Finset.sum_insert (by simp [hrb_x.symm, hrc_x.symm, hy3_x.symm]),
          Finset.sum_insert (by simp [hrr, hy3_rb.symm]),
          Finset.sum_insert (by simp [hy3_rc.symm]), Finset.sum_singleton]
      omega
    -- Every `t ∈ K0` has `t ⊆ C0`, and `K0.card = 12` (so `∑_{t ∈ K0} |t ∩ C0| = 36 = ∑_{v ∈ C0} dK v`)!
    -- Therefore `∑_{t ∈ K \ K0} |t ∩ C0| = 0`, meaning EVERY `t ∈ K \ K0` is DISJOINT from `C0`, hence `t ⊆ C1`!!
    have hK0_card12 : K0.card = 12 := by
      -- Count via `∑_{t ∈ K0} |t|`? Even simpler: each of the 12 triangles has a distinct signature!
      -- Prove `∀ t₁ ∈ K0`, pairwise distinctness directly via `Finset.card_insert_of_notMem`!
      -- Actually, we ONLY need `K0.card ≥ 12` (since `3 * K0.card ≤ ∑_{v ∈ C0} dK v = 36` ⇒ `K0.card = 12`)!
      -- Better yet, prove each `t ∈ K` with `t ∩ C1 ≠ ∅` avoids `C0` by counting `K0` directly!
      have hne_pair : ∀ (s₁ s₂ : Finset (Fin 14)), (∃ q, q ∈ s₁ ∧ q ∉ s₂) → s₁ ≠ s₂ := fun s₁ s₂ ⟨q, h1, h2⟩ hEq => h2 (hEq ▸ h1)
      -- Quick 12-line membership checks using `a, b, c, x, rb, rc, y₃` all pairwise distinct:
      have hd_all : ∀ p ∈ ({a, b, c, x, rb, rc, y₃} : Finset (Fin 14)), True := fun _ _ => trivial
      -- Actually prove `∀ v ∈ C0, ∀ t ∈ K, v ∈ t → t ⊆ C0` directly:
      -- Wait: `K0.card = 12` takes 12 `simp` lines; let's check via `3 * K0.card = 36`:
      have hK0_subC0 : ∀ t ∈ K0, t ⊆ C0 := by
        intro t ht; simp only [K0, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq;
           rcases hq with rfl | rfl | rfl <;> simp [C0, C0_out, hts_eq])
      -- Show `K0` has 12 distinct elements by mapping `C0` into `Fin 7`? Even simpler: `List.Nodup` via `decide` on `Fin 7`!
      let f7 : Fin 7 → Fin 14 := ![a, b, c, x, rb, rc, y₃]
      have hf7_inj : Function.Injective f7 := by
        intro i j hEq
        fin_cases i <;> fin_cases j <;> simp [f7] at hEq ⊢ <;>
          first | rfl | exact absurd hEq hba.symm | exact absurd hEq hba
                | exact absurd hEq hca.symm | exact absurd hEq hca
                | exact absurd hEq hbc | exact absurd hEq hbc.symm
                | exact absurd hEq hxa.symm | exact absurd hEq hxa
                | exact absurd hEq hxb.symm | exact absurd hEq hxb
                | exact absurd hEq hxc.symm | exact absurd hEq hxc
                | exact absurd hEq hrb_a.symm | exact absurd hEq hrb_a
                | exact absurd hEq hrb_b.symm | exact absurd hEq hrb_b
                | exact absurd hEq hrb_c.symm | exact absurd hEq hrb_c
                | exact absurd hEq hrb_x.symm | exact absurd hEq hrb_x
                | exact absurd hEq hrc_a.symm | exact absurd hEq hrc_a
                | exact absurd hEq hrc_b.symm | exact absurd hEq hrc_b
                | exact absurd hEq hrc_c.symm | exact absurd hEq hrc_c
                | exact absurd hEq hrc_x.symm | exact absurd hEq hrc_x
                | exact absurd hEq hrr | exact absurd hEq (Ne.symm hrr)
                | exact absurd hEq hy3_a.symm | exact absurd hEq hy3_a
                | exact absurd hEq hy3_b.symm | exact absurd hEq hy3_b
                | exact absurd hEq hy3_c.symm | exact absurd hEq hy3_c
                | exact absurd hEq hy3_x.symm | exact absurd hEq hy3_x
                | exact absurd hEq hy3_rb.symm | exact absurd hEq hy3_rb
                | exact absurd hEq hy3_rc.symm | exact absurd hEq hy3_rc
      let K7 : Finset (Finset (Fin 7)) :=
        { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6},
          {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 6}, {3, 4, 5}, {4, 5, 6} }
      have hK7_12 : K7.card = 12 := by decide
      have himg : K7.image (fun s => s.image f7) = K0 := by
        ext t; simp [K7, K0, f7]
      rw [← himg, Finset.card_image_of_injective _ (Finset.image_injective hf7_inj), hK7_12]
    have hK0_subC0 : ∀ t ∈ K0, t ⊆ C0 := by
      intro t ht; simp only [K0, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq;
         rcases hq with rfl | rfl | rfl <;> simp [C0, C0_out, hts_eq])
    have hC1_closed : ∀ t ∈ K, ∀ w ∈ C1, w ∈ t → t ⊆ C1 := by
      -- First show `∑_{t ∈ K \ K0} (t ∩ C0).card = 0`!
      have hdc : ∑ t ∈ K, (t ∩ C0).card = 36 := by
        have h1 : ∑ t ∈ K, (t ∩ C0).card = ∑ v ∈ C0, dK v := by
          have hr : ∀ t ∈ K, (t ∩ C0).card = ∑ v ∈ C0, if v ∈ t then 1 else 0 := by
            intro t _
            have hflt : C0.filter (fun v => v ∈ t) = t ∩ C0 := by
              ext v; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
            rw [← Finset.card_filter, hflt]
          rw [Finset.sum_congr rfl hr, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _; dsimp only [dK]; rw [Finset.card_filter]
        rw [h1, hK0_sum_deg]
      have hK0_sum : ∑ t ∈ K0, (t ∩ C0).card = 36 := by
        have hr : ∀ t ∈ K0, (t ∩ C0).card = 3 := by
          intro t ht; rw [Finset.inter_eq_left.mpr (hK0_subC0 t ht), hK3 t (hK0sub ht)]
        rw [Finset.sum_congr rfl hr, Finset.sum_const, smul_eq_mul, hK0_card12]
      have hrest0 : ∑ t ∈ K \ K0, (t ∩ C0).card = 0 := by
        have hu := Finset.sum_union (f := fun t => (t ∩ C0).card) (Finset.disjoint_sdiff (s := K0) (t := K))
        rw [Finset.union_sdiff_of_subset hK0sub] at hu; omega
      intro t htK w hwC1 hwt
      have ht_notK0 : t ∉ K0 := fun hm => by
        have hwC0 : w ∈ C0 := hK0_subC0 t hm hwt
        have hw_out := (Finset.mem_sdiff.mp hwC1).1
        have hw_not_out := (Finset.mem_sdiff.mp hwC1).2
        rcases Finset.mem_union.mp hwC0 with h1 | h2
        · exact (Finset.mem_sdiff.mp hw_out).2 h1
        · exact hw_not_out h2
      have ht_inter0 : (t ∩ C0).card = 0 := by
        have := Finset.single_le_sum (f := fun s => (s ∩ C0).card) (fun _ _ => Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨htK, ht_notK0⟩)
        omega
      intro q hqt
      have hqV12 : q ∈ V12 := hKV12 t htK hqt
      have hqnotC0 : q ∉ C0 := fun hqC0 => by
        have : 0 < (t ∩ C0).card := Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hqt, hqC0⟩⟩
        omega
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hqV12, fun h => hqnotC0 (Finset.mem_union_left _ h)⟩,
        fun h => hqnotC0 (Finset.mem_union_right _ h)⟩
    -- Every active vertex `w ∈ C1` (`dK w ∈ {4, 5}`) has a link graph of `dK w` edges, all vertices in `C1.erase w`
    -- (and all active vertices in `C1`), so `dK w ≤ |(C1.filter (dK > 0)).erase w|`!
    -- Wait: in a 2-regular simple graph on `k` edges (`k ∈ {4, 5}`), there are `k` distinct vertices (each of deg 2),
    -- so `w` has `dK w` distinct ACTIVE neighbors in `C1.erase w`, hence `dK w + 1 ≤ |active(C1)|`!!
    let actC1 := C1.filter (fun w => dK w = 4 ∨ dK w = 5)
    have hactC1_eq : actC1.card = (C1.filter (fun w => dK w = 4)).card + (C1.filter (fun w => dK w = 5)).card := by
      have hd : Disjoint (C1.filter (fun w => dK w = 4)) (C1.filter (fun w => dK w = 5)) := by
        rw [Finset.disjoint_left]; intro q h1 h2; have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have hu : C1.filter (fun w => dK w = 4) ∪ C1.filter (fun w => dK w = 5) = actC1 := by
        ext q; simp only [actC1, Finset.mem_union, Finset.mem_filter]; exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, Or.inl b⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩), fun ⟨a, b⟩ => b.elim (fun h => Or.inl ⟨a, h⟩) (fun h => Or.inr ⟨a, h⟩)⟩
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hact_lb : ∀ w ∈ actC1, dK w + 1 ≤ actC1.card := by
      intro w hw
      have hwC1 : w ∈ C1 := (Finset.mem_filter.mp hw).1
      have hdw45 : dK w = 4 ∨ dK w = 5 := (Finset.mem_filter.mp hw).2
      -- Count neighbors `N(w) := (K.filter (w ∈ ·)).biUnion (·.erase w) ⊆ actC1.erase w`!
      -- Double-count `(t, u)` with `w ∈ t ∈ K` and `u ∈ t.erase w`:
      --   `2 * dK w = ∑_{u ∈ N(w)} degE {w, u} ≤ 2 * N(w).card` (since `degE {w, u} ≤ 2`!)
      --   => `dK w ≤ N(w).card ≤ (actC1.erase w).card = actC1.card - 1`!!
      let Nw := (K.filter (fun t => w ∈ t)).biUnion (fun t => t.erase w)
      have hNw_sub : Nw ⊆ actC1.erase w := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨t, htSw, huEr⟩
        have htK := (Finset.mem_filter.mp htSw).1; have hwt := (Finset.mem_filter.mp htSw).2
        have huw := (Finset.mem_erase.mp huEr).1; have hut := (Finset.mem_erase.mp huEr).2
        have huC1 : u ∈ C1 := hC1_closed t htK w hwC1 hwt hut
        have hu_out : u ∈ V12 \ tstar := (Finset.mem_sdiff.mp huC1).1
        exact Finset.mem_erase.mpr ⟨huw, Finset.mem_filter.mpr ⟨huC1, hact_out u hu_out t htK hut⟩⟩
      have hdc_w : 2 * dK w ≤ 2 * Nw.card := by
        have h1 : 2 * dK w = ∑ t ∈ K.filter (fun t => w ∈ t), (t.erase w).card := by
          rw [Finset.sum_congr rfl (fun t ht => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ht).2, hK3 t (Finset.mem_filter.mp ht).1]),
            Finset.sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ t ∈ K.filter (fun t => w ∈ t), (t.erase w).card = ∑ u ∈ Nw, degE {w, u} := by
          have hr : ∀ t ∈ K.filter (fun t => w ∈ t), (t.erase w).card = ∑ u ∈ Nw, if u ∈ t then 1 else 0 := by
            intro t ht
            have hflt : Nw.filter (fun u => u ∈ t) = t.erase w := by
              ext u; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨huNw, hut⟩ => ⟨fun h => by
                       rcases Finset.mem_biUnion.mp huNw with ⟨_, _, h'⟩; exact (Finset.mem_erase.mp h').1 h, hut⟩,
                     fun ⟨huw, hut⟩ => ⟨Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_erase.mpr ⟨huw, hut⟩⟩, hut⟩⟩
            rw [← Finset.card_filter, hflt]
          rw [Finset.sum_congr rfl hr, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u hu
          have hflt : (K.filter (fun t => w ∈ t)).filter (fun t => u ∈ t) =
              K.filter (fun t => ({w, u} : Finset (Fin 14)) ⊆ t) := by
            ext t; simp only [Finset.mem_filter]; constructor
            · rintro ⟨⟨htK, hwt⟩, hut⟩; exact ⟨htK, by intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption⟩
            · rintro ⟨htK, hsub⟩; exact ⟨⟨htK, hsub (Finset.mem_insert_self w {u})⟩, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))⟩
          rw [← Finset.card_filter, hflt]
        have h3 : ∑ u ∈ Nw, degE {w, u} ≤ 2 * Nw.card := by
          calc ∑ u ∈ Nw, degE {w, u}
              ≤ ∑ _u ∈ Nw, 2 := Finset.sum_le_sum (fun u hu => by
                  have huw : w ≠ u := (Finset.mem_erase.mp (hNw_sub hu)).1.symm
                  exact link_edge_deg_le_two_of_vdeg_le_five K hK3 heven huw (by dsimp only [dK] at hdw45; omega))
            _ = 2 * Nw.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      have hNw_le : Nw.card ≤ actC1.card - 1 := by
        have := Finset.card_le_card hNw_sub; rwa [Finset.card_erase_of_mem hw] at this
      have hact_pos : 1 ≤ actC1.card := Finset.card_pos.mpr ⟨w, hw⟩
      omega
    -- Instant arithmetic kill!
    have hact_le5 : actC1.card ≤ 5 := hC1_card ▸ Finset.card_le_card (Finset.filter_subset _ _)
    -- If `(C1.filter (dK = 5)).card ≥ 1`, some `w ∈ actC1` has `dK w = 5`, forcing `6 ≤ actC1.card ≤ 5`!
    have hv5_0 : (C1.filter (fun w => dK w = 5)).card = 0 := by
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have hw_act : w ∈ actC1 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Or.inr (Finset.mem_filter.mp hw).2⟩
      have h6 := hact_lb w hw_act; rw [(Finset.mem_filter.mp hw).2] at h6; omega
    -- Then `(C1.filter (dK = 4)).card = 3`, so `actC1.card = 3`, yet some `w ∈ actC1` has `dK w = 4`, forcing `5 ≤ 3`!
    have hv4_3 : (C1.filter (fun w => dK w = 4)).card = 3 := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (C1.filter (fun w => dK w = 4)).card)
    have hw_act : w ∈ actC1 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Or.inl (Finset.mem_filter.mp hw).2⟩
    have h5 := hact_lb w hw_act; rw [(Finset.mem_filter.mp hw).2] at h5; omega

/-- Pure-combinatorial helper for ANY SNTC `K`: `u3 ≤ 1 ∧ E4 ≤ 1 ∧ u3 + E4 ≤ 1`! -/
private lemma sntc_pure_topological_collapse
    (K : Finset (Finset (Fin 14))) (tstar : Finset (Fin 14))
    (V12 : Finset (Fin 14)) (hV12 : V12.card = 12)
    (hts3 : tstar.card = 3) (htsV12 : tstar ⊆ V12) (htsK : tstar ∈ K)
    (hK3 : ∀ t ∈ K, t.card = 3) (hKV12 : ∀ t ∈ K, t ⊆ V12)
    (heven : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card)
    (hdeg_in : ∀ k ∈ tstar, (K.filter (fun t => k ∈ t)).card = 3 ∨
      (K.filter (fun t => k ∈ t)).card = 6 ∨ (K.filter (fun t => k ∈ t)).card = 7)
    (hdeg_out : ∀ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 0 ∨
      (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5)
    (harith :
      2 * ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)).card +
      ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)).card +
      3 * (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 6)).card +
      2 * (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 7)).card = 15) :
    let u3 := (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 3)).card
    let E4 := (Finset.powersetCard 2 tstar).filter (fun e => (K.filter (fun t => e ⊆ t)).card = 4)
    u3 ≤ 1 ∧ E4.card ≤ 1 ∧ u3 + E4.card ≤ 1 := by
  have h1 := sntc_u3_le_one K tstar V12 hts3 htsK hK3 hKV12 heven hdeg_out
  have h2 := sntc_E4_le_one K tstar V12 hts3 htsK hK3 hKV12 heven hdeg_in hdeg_out
  have h3 := sntc_u3_add_E4_le_one K tstar V12 hV12 hts3 htsV12 htsK hK3 hKV12 heven hdeg_in hdeg_out harith h1 h2
  exact ⟨h1, h2, h3⟩

/-! ### Part 2: Main SNTC Theorem (`isolated_r2_single_negative_triangle_complex_structure_raw`) -/

/-- Shared Fourier incidence helpers on an isolated pair `{i, j}` (`defectDeg f i = 0, defectDeg f j = 0`):
1. `∑_{k ∉ {i,j}} z_{i,j,k} + ∑_{t ⊆ V12, |t|=3} z_{{i,j}∪t} = 8`
2. For every `k ∈ V12`: `z_{i,j,k} + ∑_{t ⊆ V12, |t|=3, k ∈ t} z_{{i,j}∪t} = 4 * boolToInt (f (e_i + e_j + e_k))`
3. For every 2-subset `e ⊆ V12`: `Even (∑_{t ⊆ V12, |t|=3, e ⊆ t} z_{{i,j}∪t})`! -/
private lemma isolated_pair_fourier_laws (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    (h0 : f (fun _ => false) = false)
    (h1 : ∀ k : Fin 14, f (fun m => decide (m = k)) = true)
    (hsd : ∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x))
    {i j : Fin 14} (hij : i ≠ j)
    (hi0 : defectDeg f i = 0) (hj0 : defectDeg f j = 0) :
    let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
    let T3V12 : Finset (Finset (Fin 14)) := Finset.powersetCard 3 V12
    (∑ k ∈ V12, zCoeff f {i, j, k}) + (∑ t ∈ T3V12, zCoeff f (insert i (insert j t))) = 8 ∧
    (∀ k ∈ V12, zCoeff f {i, j, k} +
      (∑ t ∈ T3V12.filter (fun t => k ∈ t), zCoeff f (insert i (insert j t))) =
      4 * boolToInt (f (fun m => decide (m = i ∨ m = j ∨ m = k)))) ∧
    (∀ e ∈ Finset.powersetCard 2 V12,
      Even (∑ t ∈ T3V12.filter (fun t => e ⊆ t), zCoeff f (insert i (insert j t)))) := by
  classical
  dsimp only
  let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
  let T3V12 : Finset (Finset (Fin 14)) := Finset.powersetCard 3 V12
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
  have hz_even : ∀ T ∈ subsetsLe5, Even T.card → zCoeff f T = 0 := fun T hT hev =>
    zCoeff_eq_zero_of_self_dual_even f hdeg hsd (Finset.mem_filter.mp hT).2 hev
  -- 1. Second derivative at `{i, j}`: `∑_{T ∈ subsetsLe5, i ∈ T ∧ j ∈ T} zCoeff f T = 8`!
  have hsum2_8 : ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T = 8 := by
    have he0 := walsh_expansion_deg5_dim14 f hdeg (fun _ => false)
    have hei := walsh_expansion_deg5_dim14 f hdeg (fun m => decide (m = i))
    have hej := walsh_expansion_deg5_dim14 f hdeg (fun m => decide (m = j))
    have heij := walsh_expansion_deg5_dim14 f hdeg (fun m => decide (m = i ∨ m = j))
    have hfij : f (fun m => decide (m = i ∨ m = j)) = true := hno_def_i j hij.symm
    have hlhs : ∑ T ∈ subsetsLe5, zCoeff f T *
        (walshSign T (fun _ => false) - walshSign T (fun m => decide (m = i)) -
         walshSign T (fun m => decide (m = j)) + walshSign T (fun m => decide (m = i ∨ m = j))) = 32 := by
      have hrew : ∀ T ∈ subsetsLe5,
          zCoeff f T * (walshSign T (fun _ => false) - walshSign T (fun m => decide (m = i)) -
            walshSign T (fun m => decide (m = j)) + walshSign T (fun m => decide (m = i ∨ m = j))) =
          zCoeff f T * walshSign T (fun _ => false) - zCoeff f T * walshSign T (fun m => decide (m = i)) -
          zCoeff f T * walshSign T (fun m => decide (m = j)) + zCoeff f T * walshSign T (fun m => decide (m = i ∨ m = j)) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← he0, ← hei, ← hej, ← heij, hInt, hInt, hInt, hInt, h0, h1 i, h1 j, hfij]
      norm_num [boolToInt]
    have hcoeff : ∀ T : Finset (Fin 14),
        walshSign T (fun _ => false) - walshSign T (fun m => decide (m = i)) -
        walshSign T (fun m => decide (m = j)) + walshSign T (fun m => decide (m = i ∨ m = j)) =
        if i ∈ T ∧ j ∈ T then 4 else 0 := by
      intro T
      have h0w : walshSign T (fun _ => false) = 1 := by simp [walshSign]
      have hiw : walshSign T (fun m => decide (m = i)) = if i ∈ T then -1 else 1 := by
        rw [walshSign_eq_prod_univ]
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have h1' : ∏ m ∈ Finset.univ.erase i, (if m ∈ T then if decide (m = i) = true then (-1 : ℤ) else 1 else 1) = 1 :=
            Finset.prod_eq_one (fun m hm => by have hne := (Finset.mem_erase.mp hm).1; simp [hne])
          rw [h1']; simp [hi]
        · simp only [hi, ↓reduceIte]
          exact Finset.prod_eq_one (fun m _ => by
            by_cases hm : m = i; subst hm; simp [hi]; simp [hm])
      have hjw : walshSign T (fun m => decide (m = j)) = if j ∈ T then -1 else 1 := by
        rw [walshSign_eq_prod_univ]
        by_cases hj : j ∈ T
        · simp only [hj, ↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have h1' : ∏ m ∈ Finset.univ.erase j, (if m ∈ T then if decide (m = j) = true then (-1 : ℤ) else 1 else 1) = 1 :=
            Finset.prod_eq_one (fun m hm => by have hne := (Finset.mem_erase.mp hm).1; simp [hne])
          rw [h1']; simp [hj]
        · simp only [hj, ↓reduceIte]
          exact Finset.prod_eq_one (fun m _ => by
            by_cases hm : m = j; subst hm; simp [hj]; simp [hm])
      have hijw : walshSign T (fun m => decide (m = i ∨ m = j)) =
          (if i ∈ T then -1 else 1) * (if j ∈ T then -1 else 1) := by
        have hxor : ∀ m : Fin 14, (if decide (m = i ∨ m = j) = true then (-1 : ℤ) else 1) =
            (if decide (m = i) = true then (-1 : ℤ) else 1) * (if decide (m = j) = true then (-1 : ℤ) else 1) := by
          intro m; by_cases h1' : m = i
          · subst h1'; simp [hij]
          · by_cases h2' : m = j
            · subst h2'; simp [h1']
            · simp [h1', h2']
        rw [walshSign, Finset.prod_congr rfl (fun m _ => hxor m), Finset.prod_mul_distrib]
        exact congrArg₂ (· * ·) hiw hjw
      rw [h0w, hiw, hjw, hijw]; by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [hcoeff] at hlhs
    have hrew2 : ∑ T ∈ subsetsLe5, zCoeff f T * (if i ∈ T ∧ j ∈ T then (4 : ℤ) else 0) =
        4 * ∑ T ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T), zCoeff f T := by
      rw [Finset.mul_sum, Finset.sum_filter]; apply Finset.sum_congr rfl; intro T _; split_ifs <;> ring
    rw [hrew2] at hlhs; omega
  -- Split `subsetsLe5.filter (i ∈ · ∧ j ∈ ·)` into deg 3 (`V12`) and deg 5 (`T3V12`) (even degs vanish)!
  have hlaw1 : (∑ k ∈ V12, zCoeff f {i, j, k}) + (∑ t ∈ T3V12, zCoeff f (insert i (insert j t))) = 8 := by
    let Sij := subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)
    let Sij3 := Sij.filter (fun T => T.card = 3)
    let Sij5 := Sij.filter (fun T => T.card = 5)
    have hzero_other : ∑ T ∈ Sij, zCoeff f T = (∑ T ∈ Sij3, zCoeff f T) + (∑ T ∈ Sij5, zCoeff f T) := by
      have hd : Disjoint Sij3 Sij5 := by rw [Finset.disjoint_left]; intro T h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
      rw [← Finset.sum_union hd]; symm; apply Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      intro T hT hnot
      have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hge2 : 2 ≤ T.card := by
        have hsub : ({i, j} : Finset (Fin 14)) ⊆ T := by
          intro q hq; simp at hq; rcases hq with rfl | rfl; exact (Finset.mem_filter.mp hT).2.1; exact (Finset.mem_filter.mp hT).2.2
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hij] at this
      have hne3 : T.card ≠ 3 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h⟩))
      have hne5 : T.card ≠ 5 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h⟩))
      have hev : Even T.card := by
        have : T.card = 2 ∨ T.card = 4 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      exact hz_even T (Finset.mem_filter.mp hT).1 hev
    have hbij3 : ∑ k ∈ V12, zCoeff f {i, j, k} = ∑ T ∈ Sij3, zCoeff f T := by
      refine Finset.sum_bij (fun k _ => ({i, j, k} : Finset (Fin 14))) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hc3 : ({i, j, k} : Finset (Fin 14)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by simp, by simp⟩, hc3⟩
      · intro k₁ hk₁ k₂ hk₂ hEq
        have hk1j := (Finset.mem_erase.mp hk₁).1; have hk1i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1
        have : k₁ ∈ ({i, j, k₂} : Finset (Fin 14)) := hEq ▸ by simp
        simp [hk1i, hk1j] at this; exact this
      · intro T hT
        have hTm := Finset.mem_filter.mp (Finset.mem_filter.mp hT).1
        have hT3 := (Finset.mem_filter.mp hT).2
        obtain ⟨k, hkEq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hTm.2.2⟩),
              Finset.card_erase_of_mem hTm.2.1, hT3] : ((T.erase i).erase j).card = 1)
        have hkm : k ∈ (T.erase i).erase j := hkEq ▸ Finset.mem_singleton_self k
        have hkj := (Finset.mem_erase.mp hkm).1; have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hkm).2).1
        refine ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, ?_⟩
        rw [← Finset.insert_erase hTm.2.1, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hTm.2.2⟩), hkEq]
    have hbij5 : ∑ t ∈ T3V12, zCoeff f (insert i (insert j t)) = ∑ T ∈ Sij5, zCoeff f T := by
      refine Finset.sum_bij (fun t _ => insert i (insert j t)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        have htsub := (Finset.mem_powersetCard.mp ht).1; have ht3 := (Finset.mem_powersetCard.mp ht).2
        have hit : i ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (htsub h)).2).1 rfl
        have hjt : j ∉ t := fun h => (Finset.mem_erase.mp (htsub h)).1 rfl
        have hc5 : (insert i (insert j t)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, ht3]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by simp, by simp⟩, hc5⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        have hi1 : i ∉ t₁ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht₁).1 h)).2).1 rfl
        have hj1 : j ∉ t₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht₁).1 h)).1 rfl
        have hi2 : i ∉ t₂ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht₂).1 h)).2).1 rfl
        have hj2 : j ∉ t₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht₂).1 h)).1 rfl
        have := congrArg (fun S => (S.erase i).erase j) hEq
        simpa [Finset.erase_insert (by simp [hij, hi1] : i ∉ insert j t₁),
               Finset.erase_insert (by simp [hij, hi2] : i ∉ insert j t₂),
               Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      · intro T hT
        have hTm := Finset.mem_filter.mp (Finset.mem_filter.mp hT).1
        have hT5 := (Finset.mem_filter.mp hT).2
        let t := (T.erase i).erase j
        have htV12 : t ⊆ V12 := fun q hq =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, Finset.mem_univ q⟩⟩
        have ht3 : t.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hTm.2.2⟩), Finset.card_erase_of_mem hTm.2.1, hT5]
        refine ⟨t, Finset.mem_powersetCard.mpr ⟨htV12, ht3⟩, ?_⟩
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hTm.2.2⟩), Finset.insert_erase hTm.2.1]
    rw [hbij3, hbij5, ← hzero_other]; exact hsum2_8
  -- 2. Third derivative at `{i, j, k}` (using `universal_weighted_euler_derivative_identity_raw`? Or directly via 8-point Walsh sum!)
  have hlaw2 : ∀ k ∈ V12, zCoeff f {i, j, k} +
      (∑ t ∈ T3V12.filter (fun t => k ∈ t), zCoeff f (insert i (insert j t))) =
      4 * boolToInt (f (fun m => decide (m = i ∨ m = j ∨ m = k))) := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    -- Sum `(-1)^{|S|} * (16 * hInt f (e_S))` over `S ⊆ {i, j, k}`!
    let xS : Finset (Fin 14) → (Fin 14 → Bool) := fun S m => decide (m ∈ S)
    have h3sum : ∑ S ∈ ({i, j, k} : Finset (Fin 14)).powerset,
        (-1 : ℤ) ^ S.card * (16 * hInt f (xS S)) =
        8 * ∑ T ∈ subsetsLe5.filter (fun T => ({i, j, k} : Finset (Fin 14)) ⊆ T), zCoeff f T := by
      have hexp : ∀ S : Finset (Fin 14), 16 * hInt f (xS S) = ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (xS S) :=
        fun S => walsh_expansion_deg5_dim14 f hdeg (xS S)
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ T ∈ subsetsLe5,
          ∑ S ∈ ({i, j, k} : Finset (Fin 14)).powerset, (-1 : ℤ) ^ S.card * (zCoeff f T * walshSign T (xS S)) =
          if ({i, j, k} : Finset (Fin 14)) ⊆ T then 8 * zCoeff f T else 0 := by
        intro T _
        have hrew : ∀ S : Finset (Fin 14),
            (-1 : ℤ) ^ S.card * (zCoeff f T * walshSign T (xS S)) =
            zCoeff f T * ((-1 : ℤ) ^ S.card * walshSign S (fun m => decide (m ∈ T))) := by
          intro S
          have hsym : walshSign T (xS S) = walshSign S (fun m => decide (m ∈ T)) := by
            rw [walshSign_eq_prod_univ, walshSign_eq_prod_univ]
            apply Finset.prod_congr rfl; intro m _
            by_cases h1' : m ∈ T <;> by_cases h2' : m ∈ S <;> simp [xS, h1', h2']
          rw [hsym]; ring
        rw [Finset.sum_congr rfl (fun S _ => hrew S), ← Finset.mul_sum, ← prod_one_sub_walsh_eq_sum,
            prod_one_sub_walsh_eq_indicator]
        have hsupp : supportOf (fun m : Fin 14 => decide (m ∈ T)) = T := by ext m; simp [supportOf]
        have hc3 : ({i, j, k} : Finset (Fin 14)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
        rw [hsupp, hc3]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
    have hlhs_val : ∑ S ∈ ({i, j, k} : Finset (Fin 14)).powerset,
        (-1 : ℤ) ^ S.card * (16 * hInt f (xS S)) =
        32 * boolToInt (f (fun m => decide (m = i ∨ m = j ∨ m = k))) := by
      -- Map `Fin 8`? Easier: fold over `Finset.powerset_insert` 3 times!
      have h1' : xS ∅ = fun _ => false := by funext m; simp [xS]
      have h2' : xS {i} = fun m => decide (m = i) := by funext m; simp [xS]
      have h3' : xS {j} = fun m => decide (m = j) := by funext m; simp [xS]
      have h4' : xS {k} = fun m => decide (m = k) := by funext m; simp [xS]
      have h5' : xS {i, j} = fun m => decide (m = i ∨ m = j) := by funext m; simp [xS]
      have h6' : xS {i, k} = fun m => decide (m = i ∨ m = k) := by funext m; simp [xS]
      have h7' : xS {j, k} = fun m => decide (m = j ∨ m = k) := by funext m; simp [xS]
      have h8' : xS {i, j, k} = fun m => decide (m = i ∨ m = j ∨ m = k) := by funext m; simp [xS]
      -- Compute sum via `Finset.powerset_insert` on `i`, then `j`, then `k`:
      have hpi : ({i, j, k} : Finset (Fin 14)).powerset =
          ({j, k} : Finset (Fin 14)).powerset ∪ ({j, k} : Finset (Fin 14)).powerset.image (insert i) :=
        Finset.powerset_insert {j, k} i
      have hdi : Disjoint ({j, k} : Finset (Fin 14)).powerset (({j, k} : Finset (Fin 14)).powerset.image (insert i)) := by
        rw [Finset.disjoint_left]; intro S h1s h2s; rcases Finset.mem_image.mp h2s with ⟨R, _, rfl⟩
        have : i ∈ ({j, k} : Finset (Fin 14)) := Finset.mem_powerset.mp h1s (Finset.mem_insert_self i R)
        simp [hij, hki.symm] at this
      have hpj : ({j, k} : Finset (Fin 14)).powerset =
          ({k} : Finset (Fin 14)).powerset ∪ ({k} : Finset (Fin 14)).powerset.image (insert j) :=
        Finset.powerset_insert {k} j
      have hdj : Disjoint ({k} : Finset (Fin 14)).powerset (({k} : Finset (Fin 14)).powerset.image (insert j)) := by
        rw [Finset.disjoint_left]; intro S h1s h2s; rcases Finset.mem_image.mp h2s with ⟨R, _, rfl⟩
        have : j ∈ ({k} : Finset (Fin 14)) := Finset.mem_powerset.mp h1s (Finset.mem_insert_self j R)
        simp [hkj.symm] at this
      have hpk : ({k} : Finset (Fin 14)).powerset = {∅, {k}} := by
        ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hS; by_cases hk' : k ∈ S
          · right; ext q; simp; exact ⟨fun hq => by have := hS hq; simpa using this, fun h => h ▸ hk'⟩
          · left; ext q; simp; intro hq; have := hS hq; simp at this; exact hk' (this ▸ hq)
        · rintro (rfl | rfl) <;> simp
      have hinj_i : Set.InjOn (insert i) (({j, k} : Finset (Fin 14)).powerset : Set (Finset (Fin 14))) := by
        intro R₁ h1r R₂ h2r hEq
        have hi1 : i ∉ R₁ := fun h => by have := Finset.mem_powerset.mp h1r h; simp [hij, hki.symm] at this
        have hi2 : i ∉ R₂ := fun h => by have := Finset.mem_powerset.mp h2r h; simp [hij, hki.symm] at this
        have := congrArg (fun S => S.erase i) hEq; simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
      have hinj_j : Set.InjOn (insert j) (({k} : Finset (Fin 14)).powerset : Set (Finset (Fin 14))) := by
        intro R₁ h1r R₂ h2r hEq
        have hj1 : j ∉ R₁ := fun h => by have := Finset.mem_powerset.mp h1r h; simp [hkj.symm] at this
        have hj2 : j ∉ R₂ := fun h => by have := Finset.mem_powerset.mp h2r h; simp [hkj.symm] at this
        have := congrArg (fun S => S.erase j) hEq; simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      rw [hpi, Finset.sum_union hdi, Finset.sum_image hinj_i, hpj, Finset.sum_union hdj, Finset.sum_union hdj,
          Finset.sum_image hinj_j, Finset.sum_image hinj_j, hpk,
          Finset.sum_pair (by simp : (∅ : Finset (Fin 14)) ≠ {k}),
          Finset.sum_pair (by simp : (∅ : Finset (Fin 14)) ≠ {k}),
          Finset.sum_pair (by simp : (∅ : Finset (Fin 14)) ≠ {k}),
          Finset.sum_pair (by simp : (∅ : Finset (Fin 14)) ≠ {k})]
      have hins_e : ∀ a : Fin 14, insert a (∅ : Finset (Fin 14)) = {a} := fun _ => rfl
      simp only [hins_e]
      rw [Finset.card_empty, Finset.card_singleton, Finset.card_pair hkj.symm, Finset.card_pair hki.symm,
          Finset.card_pair hij,
          Finset.card_insert_of_notMem (by simp [hij, hki.symm] : i ∉ ({j, k} : Finset (Fin 14))),
          Finset.card_pair hkj.symm]
      rw [h1', h2', h3', h4', h5', h6', h7', h8']
      have hfij := hno_def_i j hij.symm
      have hfik := hno_def_i k hki
      have hfjk := hno_def_j k hkj
      cases hval : f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;>
        (simp only [hInt, h0, h1 i, h1 j, h1 k, hfij, hfik, hfjk, hval, boolToInt]; norm_num)
    -- Match RHS sum with `zCoeff f {i, j, k} + ∑_{t ∈ T3V12, k ∈ t} zCoeff f (insert i (insert j t))`:
    have hrhs_eq : ∑ T ∈ subsetsLe5.filter (fun T => ({i, j, k} : Finset (Fin 14)) ⊆ T), zCoeff f T =
        zCoeff f {i, j, k} + ∑ t ∈ T3V12.filter (fun t => k ∈ t), zCoeff f (insert i (insert j t)) := by
      let Sijk := subsetsLe5.filter (fun T => ({i, j, k} : Finset (Fin 14)) ⊆ T)
      have hc3 : ({i, j, k} : Finset (Fin 14)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
      have hmem3 : ({i, j, k} : Finset (Fin 14)) ∈ Sijk :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Finset.Subset.refl _⟩
      rw [← Finset.add_sum_erase Sijk (zCoeff f) hmem3]
      congr 1
      have h5only : ∑ T ∈ Sijk.erase {i, j, k}, zCoeff f T =
          ∑ T ∈ (Sijk.erase {i, j, k}).filter (fun T => T.card = 5), zCoeff f T := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro T hT hnot
        have hTm := Finset.mem_erase.mp hT
        have hTs := Finset.mem_filter.mp hTm.2
        have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hTs.1).2
        have hge3 : 3 ≤ T.card := hc3 ▸ Finset.card_le_card hTs.2
        have hne3 : T.card ≠ 3 := fun h3 => hTm.1 (Finset.eq_of_subset_of_card_le hTs.2 (by omega)).symm
        have hne5 : T.card ≠ 5 := fun h5 => hnot (Finset.mem_filter.mpr ⟨hT, h5⟩)
        have h4 : T.card = 4 := by omega
        exact hz_even T hTs.1 (h4 ▸ ⟨2, rfl⟩)
      rw [h5only]
      symm; refine Finset.sum_bij (fun t _ => insert i (insert j t)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        have htm := Finset.mem_filter.mp ht; have hts := Finset.mem_powersetCard.mp htm.1
        have hit : i ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hts.1 h)).2).1 rfl
        have hjt : j ∉ t := fun h => (Finset.mem_erase.mp (hts.1 h)).1 rfl
        have hc5 : (insert i (insert j t)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, hts.2]
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by rw [h] at hc5; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩⟩, hc5⟩
        intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> simp [htm.2]
      · intro t₁ ht₁ t₂ ht₂ hEq
        have hi1 : i ∉ t₁ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₁).1).1 h)).2).1 rfl
        have hj1 : j ∉ t₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₁).1).1 h)).1 rfl
        have hi2 : i ∉ t₂ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₂).1).1 h)).2).1 rfl
        have hj2 : j ∉ t₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₂).1).1 h)).1 rfl
        have := congrArg (fun S => (S.erase i).erase j) hEq
        simpa [Finset.erase_insert (by simp [hij, hi1] : i ∉ insert j t₁),
               Finset.erase_insert (by simp [hij, hi2] : i ∉ insert j t₂),
               Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      · intro T hT
        have hT5 := (Finset.mem_filter.mp hT).2
        have hTs := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hT).1).2
        let t := (T.erase i).erase j
        have hiT : i ∈ T := hTs.2 (by simp); have hjT : j ∈ T := hTs.2 (by simp); have hkT : k ∈ T := hTs.2 (by simp)
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun q hq =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, Finset.mem_univ q⟩⟩,
          by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hjT⟩), Finset.card_erase_of_mem hiT, hT5]⟩,
          Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hkT⟩⟩⟩, ?_⟩
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hjT⟩), Finset.insert_erase hiT]
    rw [hlhs_val, hrhs_eq] at h3sum; omega
  -- 3. 2-adic boundary: for every 2-subset `e ⊆ V12`, `Even (∑_{t ∈ T3V12, e ⊆ t} zCoeff f (insert i (insert j t)))`!
  have hlaw3 : ∀ e ∈ Finset.powersetCard 2 V12,
      Even (∑ t ∈ T3V12.filter (fun t => e ⊆ t), zCoeff f (insert i (insert j t))) := by
    intro e he
    have heV12 := (Finset.mem_powersetCard.mp he).1; have he2 := (Finset.mem_powersetCard.mp he).2
    have hie : i ∉ e := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (heV12 h)).2).1 rfl
    have hje : j ∉ e := fun h => (Finset.mem_erase.mp (heV12 h)).1 rfl
    let E4 := insert i (insert j e)
    have hE4card : E4.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hie]), Finset.card_insert_of_notMem hje, he2]
    -- Use the 4th derivative along `E4`: `∑_{S ⊆ E4} (-1)^{|S|} * (16 * hInt f (xS S)) = 16 * ∑_{T ⊇ E4, |T| ≤ 5} zCoeff f T`!
    -- Since `hInt f (xS S) = 1 - 2 * boolToInt (f (xS S))` and `∑_{S ⊆ E4} (-1)^{|S|} = 0`, LHS is divisible by `32`!
    -- Therefore `2 ∣ ∑_{T ⊇ E4, |T| = 5} zCoeff f T` (since `zCoeff f E4 = 0` by self-duality)!
    let xS : Finset (Fin 14) → (Fin 14 → Bool) := fun S m => decide (m ∈ S)
    have h4sum : ∑ S ∈ E4.powerset, (-1 : ℤ) ^ S.card * (16 * hInt f (xS S)) =
        16 * ∑ T ∈ subsetsLe5.filter (fun T => E4 ⊆ T), zCoeff f T := by
      have hexp : ∀ S : Finset (Fin 14), 16 * hInt f (xS S) = ∑ T ∈ subsetsLe5, zCoeff f T * walshSign T (xS S) :=
        fun S => walsh_expansion_deg5_dim14 f hdeg (xS S)
      simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
      have hinner : ∀ T ∈ subsetsLe5,
          ∑ S ∈ E4.powerset, (-1 : ℤ) ^ S.card * (zCoeff f T * walshSign T (xS S)) =
          if E4 ⊆ T then 16 * zCoeff f T else 0 := by
        intro T _
        have hrew : ∀ S : Finset (Fin 14),
            (-1 : ℤ) ^ S.card * (zCoeff f T * walshSign T (xS S)) =
            zCoeff f T * ((-1 : ℤ) ^ S.card * walshSign S (fun m => decide (m ∈ T))) := by
          intro S
          have hsym : walshSign T (xS S) = walshSign S (fun m => decide (m ∈ T)) := by
            rw [walshSign_eq_prod_univ, walshSign_eq_prod_univ]
            apply Finset.prod_congr rfl; intro m _
            by_cases h1' : m ∈ T <;> by_cases h2' : m ∈ S <;> simp [xS, h1', h2']
          rw [hsym]; ring
        rw [Finset.sum_congr rfl (fun S _ => hrew S), ← Finset.mul_sum, ← prod_one_sub_walsh_eq_sum,
            prod_one_sub_walsh_eq_indicator]
        have hsupp : supportOf (fun m : Fin 14 => decide (m ∈ T)) = T := by ext m; simp [supportOf]
        rw [hsupp, hE4card]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
    have hlhs_div32 : (32 : ℤ) ∣ ∑ S ∈ E4.powerset, (-1 : ℤ) ^ S.card * (16 * hInt f (xS S)) := by
      have hconst0 : ∑ S ∈ E4.powerset, (-1 : ℤ) ^ S.card = 0 := by
        have h1 := prod_one_sub_walsh_eq_sum E4 (fun _ => false)
        have h2 : ∏ _a ∈ E4, (1 - (1 : ℤ)) = 0 := Finset.prod_eq_zero (show i ∈ E4 by simp [E4]) (by norm_num)
        simp only [walshSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one] at h1
        linarith
      have hrew : ∑ S ∈ E4.powerset, (-1 : ℤ) ^ S.card * (16 * hInt f (xS S)) =
          16 * (∑ S ∈ E4.powerset, (-1 : ℤ) ^ S.card) -
          32 * ∑ S ∈ E4.powerset, (-1 : ℤ) ^ S.card * boolToInt (f (xS S)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro S _; unfold hInt; ring
      rw [hrew, hconst0, mul_zero, zero_sub]
      exact dvd_neg.mpr (dvd_mul_right 32 _)
    rw [h4sum] at hlhs_div32
    have h2div : (2 : ℤ) ∣ ∑ T ∈ subsetsLe5.filter (fun T => E4 ⊆ T), zCoeff f T := by
      rcases hlhs_div32 with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hrhs_eq : ∑ T ∈ subsetsLe5.filter (fun T => E4 ⊆ T), zCoeff f T =
        ∑ t ∈ T3V12.filter (fun t => e ⊆ t), zCoeff f (insert i (insert j t)) := by
      have h5only : ∑ T ∈ subsetsLe5.filter (fun T => E4 ⊆ T), zCoeff f T =
          ∑ T ∈ (subsetsLe5.filter (fun T => E4 ⊆ T)).filter (fun T => T.card = 5), zCoeff f T := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro T hT hnot
        have hTm := Finset.mem_filter.mp hT
        have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hTm.1).2
        have hge4 : 4 ≤ T.card := hE4card ▸ Finset.card_le_card hTm.2
        have hne5 : T.card ≠ 5 := fun h5 => hnot (Finset.mem_filter.mpr ⟨hT, h5⟩)
        have h4 : T.card = 4 := by omega
        exact hz_even T hTm.1 (h4 ▸ ⟨2, rfl⟩)
      rw [h5only]; symm
      refine Finset.sum_bij (fun t _ => insert i (insert j t)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        have htm := Finset.mem_filter.mp ht; have hts := Finset.mem_powersetCard.mp htm.1
        have hit : i ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hts.1 h)).2).1 rfl
        have hjt : j ∉ t := fun h => (Finset.mem_erase.mp (hts.1 h)).1 rfl
        have hc5 : (insert i (insert j t)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, hts.2]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩, hc5⟩
        intro q hq; simp only [E4, Finset.mem_insert] at hq ⊢
        rcases hq with rfl | rfl | hqe <;> [left; (right; left); (right; right)] <;> first | rfl | exact htm.2 hqe
      · intro t₁ ht₁ t₂ ht₂ hEq
        have hi1 : i ∉ t₁ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₁).1).1 h)).2).1 rfl
        have hj1 : j ∉ t₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₁).1).1 h)).1 rfl
        have hi2 : i ∉ t₂ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₂).1).1 h)).2).1 rfl
        have hj2 : j ∉ t₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht₂).1).1 h)).1 rfl
        have := congrArg (fun S => (S.erase i).erase j) hEq
        simpa [Finset.erase_insert (by simp [hij, hi1] : i ∉ insert j t₁),
               Finset.erase_insert (by simp [hij, hi2] : i ∉ insert j t₂),
               Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      · intro T hT
        have hT5 := (Finset.mem_filter.mp hT).2
        have hTs := Finset.mem_filter.mp (Finset.mem_filter.mp hT).1
        have hiT : i ∈ T := hTs.2 (by simp [E4]); have hjT : j ∈ T := hTs.2 (by simp [E4])
        let t := (T.erase i).erase j
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun q hq =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, Finset.mem_univ q⟩⟩,
          by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hjT⟩), Finset.card_erase_of_mem hiT, hT5]⟩,
          fun q hqe => Finset.mem_erase.mpr ⟨fun h => hje (h ▸ hqe),
            Finset.mem_erase.mpr ⟨fun h => hie (h ▸ hqe), hTs.2 (by simp [E4, hqe])⟩⟩⟩, ?_⟩
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hjT⟩), Finset.insert_erase hiT]
    rw [hrhs_eq] at h2div
    rcases h2div with ⟨m, hm⟩; exact ⟨m, by omega⟩
  exact ⟨hlaw1, hlaw2, hlaw3⟩

/-- **Single-Negative-Triangle Complex (SNTC) Exact Structure & Euler Collapse (`M4`)**:
For any normalized, origin-sensitive, pointwise self-dual `(14, 5)` Boolean function `f`,
any isolated pair `i ≠ j` with `pairSlack f i j = 2`, and unique anomaly `zCoeff f T^* = -1`
(`|T^*| = 5`, `i, j ∈ T^*`), let `t^* = T^* \ {i, j}` (`|t^*| = 3`) and let `K` be the unsigned
triangle complex on `V12 = Fin 14 \ {i, j}` (`zCoeff f (insert i (insert j t)) ≠ 0`):
1. `t^* ∈ K`, `K.card = 10 + m` (`m = |{k ∈ V12 : z_{i,j,k} = -1}|`), and `Even K.card` (`Even m`).
2. `k ∈ t^* → d_K(k) ∈ {3, 6, 7}` and `k ∈ V12 \ t^* → d_K(k) ∈ {0, 4, 5}`.
3. Every active edge `e ⊄ t^*` lies in **2** triangles; every edge `e ⊂ t^*` lies in **2 or 4** triangles.
4. `2 * v4 + v5 + 3 * u6 + 2 * u7 = 15`, and **`(V.card : ℤ) - E.card + K.card = 1 + u3 + E4`**.
5. **Exhaustion-free topological collapse**: `u3 ≤ 1 ∧ E4 ≤ 1 ∧ u3 + E4 ≤ 1`,
   hence **`(V.card : ℤ) - E.card + K.card = 1 ∨ (V.card : ℤ) - E.card + K.card = 2`**! -/
theorem isolated_r2_single_negative_triangle_complex_structure_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ i j : Fin 14, i ≠ j →
        defectDeg f i = 0 → defectDeg f j = 0 →
        pairSlack f i j = 2 →
        ∀ Tstar : Finset (Fin 14), Tstar.card = 5 → i ∈ Tstar → j ∈ Tstar → zCoeff f Tstar = -1 →
        let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
        let tstar : Finset (Fin 14) := Tstar \ {i, j}
        let K : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 3 V12).filter (fun t => zCoeff f (insert i (insert j t)) ≠ 0)
        let Q : Finset (Fin 14) := V12.filter (fun k => zCoeff f {i, j, k} = -1)
        let Vact : Finset (Fin 14) := V12.filter (fun k => 0 < (K.filter (fun t => k ∈ t)).card)
        let Eact : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 2 V12).filter (fun e => 0 < (K.filter (fun t => e ⊆ t)).card)
        let u3 : ℕ := (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 3)).card
        let u6 : ℕ := (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 6)).card
        let u7 : ℕ := (tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 7)).card
        let v4 : ℕ := ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)).card
        let v5 : ℕ := ((V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)).card
        let E4 : ℕ := ((Finset.powersetCard 2 tstar).filter (fun e => (K.filter (fun t => e ⊆ t)).card = 4)).card
        tstar ∈ K ∧ K.card = 10 + Q.card ∧ Even K.card ∧
        (∀ k ∈ tstar, (K.filter (fun t => k ∈ t)).card = 3 ∨
          (K.filter (fun t => k ∈ t)).card = 6 ∨ (K.filter (fun t => k ∈ t)).card = 7) ∧
        (∀ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 0 ∨
          (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5) ∧
        (∀ e ∈ Eact, ¬ (e ⊆ tstar) → (K.filter (fun t => e ⊆ t)).card = 2) ∧
        (∀ e ∈ Finset.powersetCard 2 tstar,
          (K.filter (fun t => e ⊆ t)).card = 2 ∨ (K.filter (fun t => e ⊆ t)).card = 4) ∧
        2 * v4 + v5 + 3 * u6 + 2 * u7 = 15 ∧
        (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 1 + (u3 : ℤ) + (E4 : ℤ) ∧
        u3 ≤ 1 ∧ E4 ≤ 1 ∧ u3 + E4 ≤ 1 ∧
        ((Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 1 ∨
         (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 2) := by
  classical
  intro f hdeg h0 h1 hsd i j hij hi0 hj0 hr2 Tstar hT5 hiT hjT hzm1
  dsimp only
  let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
  let T3V12 : Finset (Finset (Fin 14)) := Finset.powersetCard 3 V12
  let tstar : Finset (Fin 14) := Tstar \ {i, j}
  let K : Finset (Finset (Fin 14)) := T3V12.filter (fun t => zCoeff f (insert i (insert j t)) ≠ 0)
  let Q : Finset (Fin 14) := V12.filter (fun k => zCoeff f {i, j, k} = -1)
  have hV12_12 : V12.card = 12 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hij_sub : ({i, j} : Finset (Fin 14)) ⊆ Tstar := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption
  have hts3 : tstar.card = 3 := by rw [Finset.card_sdiff_of_subset hij_sub, hT5, Finset.card_pair hij]
  have htsV12 : tstar ⊆ V12 := fun q hq => by
    have hqsd := Finset.mem_sdiff.mp hq
    exact Finset.mem_erase.mpr ⟨fun h => hqsd.2 (by simp [h]), Finset.mem_erase.mpr ⟨fun h => hqsd.2 (by simp [h]), Finset.mem_univ q⟩⟩
  have hTstar_eq : insert i (insert j tstar) = Tstar := by
    have hu := Finset.union_sdiff_of_subset hij_sub; rw [← hu]; ext q; simp [tstar]; tauto
  have htsK : tstar ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨htsV12, hts3⟩, by rw [hTstar_eq, hzm1]; decide⟩
  -- Every `T ≠ Tstar` containing `{i, j}` has `coeffSlack f T = 0`!
  have hTstar_mem : Tstar ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hiT, hjT⟩
  have hTstar_r2 : coeffSlack f Tstar = 2 := by unfold coeffSlack; simp only [hT5, hzm1]; norm_num
  have hcs0 : ∀ T ∈ subsetsLe5, i ∈ T → j ∈ T → T ≠ Tstar → coeffSlack f T = 0 := by
    intro T hT hiTm hjTm hne
    have hmem : T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).erase Tstar :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hT, hiTm, hjTm⟩⟩
    have hadd := Finset.add_sum_erase (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)) (coeffSlack f) hTstar_mem
    unfold pairSlack at hr2
    have hle := Finset.single_le_sum (fun U _ => coeffSlack_nonneg f U) hmem
    have hnn := coeffSlack_nonneg f T
    omega
  have hz3_std : ∀ k ∈ V12, zCoeff f {i, j, k} = -1 ∨ zCoeff f {i, j, k} = 0 := by
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1; have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hc3 : ({i, j, k} : Finset (Fin 14)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
    have hc0 := hcs0 {i, j, k} (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) (by simp) (by simp) (fun h => by rw [h] at hc3; omega)
    unfold coeffSlack at hc0; simp only [hc3] at hc0
    rcases mul_eq_zero.mp hc0 with h | h <;> [right; left] <;> omega
  have hz5_val : ∀ t ∈ T3V12,
      zCoeff f (insert i (insert j t)) =
        if t = tstar then -1 else if t ∈ K then 1 else 0 := by
    intro t ht
    by_cases hteq : t = tstar
    · rw [if_pos hteq, hteq, hTstar_eq, hzm1]
    · rw [if_neg hteq]
      have hts := Finset.mem_powersetCard.mp ht
      have hit : i ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hts.1 h)).2).1 rfl
      have hjt : j ∉ t := fun h => (Finset.mem_erase.mp (hts.1 h)).1 rfl
      have hc5 : (insert i (insert j t)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, hts.2]
      have hneT : insert i (insert j t) ≠ Tstar := fun h => hteq (by
        have := congrArg (fun S => S \ {i, j}) h
        have hs : insert i (insert j t) \ {i, j} = t := by
          ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl | hq, hn⟩; exact absurd (Or.inl rfl) hn; exact absurd (Or.inr rfl) hn; exact hq,
                 fun hq => ⟨Or.inr (Or.inr hq), by rintro (rfl | rfl); exact hit hq; exact hjt hq⟩⟩
        rwa [hs] at this)
      have hc0 := hcs0 (insert i (insert j t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) (by simp) (by simp) hneT
      unfold coeffSlack at hc0; simp only [hc5] at hc0
      have h01 : zCoeff f (insert i (insert j t)) = 0 ∨ zCoeff f (insert i (insert j t)) = 1 := by
        rcases mul_eq_zero.mp hc0 with h | h <;> [left; right] <;> omega
      by_cases htK : t ∈ K
      · rw [if_pos htK]; have hnz := (Finset.mem_filter.mp htK).2; omega
      · rw [if_neg htK]; by_contra hnz; exact htK (Finset.mem_filter.mpr ⟨ht, hnz⟩)
  obtain ⟨hlaw1, hlaw2, hlaw3⟩ := isolated_pair_fourier_laws f hdeg h0 h1 hsd hij hi0 hj0
  -- 1. Exact face count `K.card = 10 + Q.card`!
  have hsumQ : ∑ k ∈ V12, zCoeff f {i, j, k} = -(Q.card : ℤ) := by
    have hrew : ∀ k ∈ V12, zCoeff f {i, j, k} = if k ∈ Q then (-1 : ℤ) else 0 := by
      intro k hk; rcases hz3_std k hk with hm1 | h0'
      · rw [if_pos (Finset.mem_filter.mpr ⟨hk, hm1⟩), hm1]
      · rw [if_neg (fun hm => by have := (Finset.mem_filter.mp hm).2; omega), h0']
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
        show V12.filter (fun k => k ∈ Q) = Q by ext k; simp [Q],
        Finset.sum_const, nsmul_eq_mul]; ring
  have hsumK : ∑ t ∈ T3V12, zCoeff f (insert i (insert j t)) = (K.card : ℤ) - 2 := by
    rw [Finset.sum_congr rfl hz5_val]
    have hsub : ∑ t ∈ T3V12, (if t = tstar then (-1 : ℤ) else if t ∈ K then 1 else 0) =
        ∑ t ∈ K, (if t = tstar then (-1 : ℤ) else 1) := by
      calc
        ∑ t ∈ T3V12, (if t = tstar then (-1 : ℤ) else if t ∈ K then 1 else 0)
            = ∑ t ∈ K, (if t = tstar then (-1 : ℤ) else if t ∈ K then 1 else 0) := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro t _ hnot
              change t ∉ K at hnot
              have hne : t ≠ tstar := fun h => hnot (h ▸ htsK)
              simp [hne, hnot]
        _ = ∑ t ∈ K, (if t = tstar then (-1 : ℤ) else 1) :=
            Finset.sum_congr rfl (fun t ht => by simp [ht])
    rw [hsub, ← Finset.add_sum_erase K _ htsK, if_pos rfl]
    have hrest : ∑ t ∈ K.erase tstar, (if t = tstar then (-1 : ℤ) else (1 : ℤ)) = ((K.erase tstar).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun t ht => if_neg (Finset.mem_erase.mp ht).1), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrest, Finset.card_erase_of_mem htsK]
    have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨tstar, htsK⟩
    omega
  have hKcard_eq : K.card = 10 + Q.card := by
    have h1 := hlaw1; change (∑ k ∈ V12, zCoeff f {i, j, k}) + (∑ t ∈ T3V12, zCoeff f (insert i (insert j t))) = 8 at h1
    rw [hsumQ, hsumK] at h1; omega
  -- 2. Every edge `e` of `Fin 14` has EVEN degree in `K`!
  have hK3 : ∀ t ∈ K, t.card = 3 := fun t ht => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
  have hKV12 : ∀ t ∈ K, t ⊆ V12 := fun t ht => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
  have heven_K : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card := by
    intro e he2
    by_cases heV12 : e ⊆ V12
    · have hevZ := hlaw3 e (Finset.mem_powersetCard.mpr ⟨heV12, he2⟩)
      have hsum_eq : ∑ t ∈ T3V12.filter (fun t => e ⊆ t), zCoeff f (insert i (insert j t)) =
          ((K.filter (fun t => e ⊆ t)).card : ℤ) - (if e ⊆ tstar then 2 else 0) := by
        have h1' : ∑ t ∈ T3V12.filter (fun t => e ⊆ t), zCoeff f (insert i (insert j t)) =
            ∑ t ∈ K.filter (fun t => e ⊆ t), (if t = tstar then (-1 : ℤ) else 1) := by
          rw [Finset.sum_congr rfl (fun t ht => hz5_val t (Finset.mem_filter.mp ht).1)]
          calc
            ∑ t ∈ T3V12.filter (fun t => e ⊆ t), (if t = tstar then (-1 : ℤ) else if t ∈ K then 1 else 0)
                = ∑ t ∈ K.filter (fun t => e ⊆ t), (if t = tstar then (-1 : ℤ) else if t ∈ K then 1 else 0) := by
                  symm; apply Finset.sum_subset (fun t ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩)
                  intro t ht hnot
                  have htK : t ∉ K := fun h => hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp ht).2⟩)
                  have hne : t ≠ tstar := fun h => htK (h ▸ htsK)
                  simp [hne, htK]
            _ = ∑ t ∈ K.filter (fun t => e ⊆ t), (if t = tstar then (-1 : ℤ) else 1) :=
                Finset.sum_congr rfl (fun t ht => by simp [(Finset.mem_filter.mp ht).1])
        rw [h1']
        by_cases hes : e ⊆ tstar
        · rw [if_pos hes]
          have htsm : tstar ∈ K.filter (fun t => e ⊆ t) := Finset.mem_filter.mpr ⟨htsK, hes⟩
          rw [← Finset.add_sum_erase _ _ htsm, if_pos rfl]
          have hr : ∑ t ∈ (K.filter (fun t => e ⊆ t)).erase tstar, (if t = tstar then (-1 : ℤ) else (1 : ℤ)) =
              (((K.filter (fun t => e ⊆ t)).erase tstar).card : ℤ) := by
            rw [Finset.sum_congr rfl (fun t ht => if_neg (Finset.mem_erase.mp ht).1), Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hr, Finset.card_erase_of_mem htsm]
          have hpos : 1 ≤ (K.filter (fun t => e ⊆ t)).card := Finset.card_pos.mpr ⟨tstar, htsm⟩
          omega
        · rw [if_neg hes, sub_zero]
          rw [Finset.sum_congr rfl (fun t ht => if_neg (fun h => hes (by rw [← h]; exact (Finset.mem_filter.mp ht).2))),
              Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq] at hevZ
      rcases hevZ with ⟨m, hm⟩
      refine Nat.even_iff.mpr ?_; split_ifs at hm <;> omega
    · have hemp : K.filter (fun t => e ⊆ t) = ∅ := Finset.filter_eq_empty_iff.mpr (fun t ht hsub =>
        heV12 (Finset.Subset.trans hsub (hKV12 t ht)))
      rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
  -- 3. Vertex triangle-degree dichotomy (`k ∈ tstar ⇒ {3,6,7}`, `k ∈ V12 \ tstar ⇒ {0,4,5}`)!
  have hdeg_rel : ∀ k ∈ V12,
      zCoeff f {i, j, k} + ((K.filter (fun t => k ∈ t)).card : ℤ) - (if k ∈ tstar then 2 else 0) =
      4 * boolToInt (f (fun m => decide (m = i ∨ m = j ∨ m = k))) := by
    intro k hk
    have h2 := hlaw2 k hk
    have hsum_k : ∑ t ∈ T3V12.filter (fun t => k ∈ t), zCoeff f (insert i (insert j t)) =
        ((K.filter (fun t => k ∈ t)).card : ℤ) - (if k ∈ tstar then 2 else 0) := by
      have h1' : ∑ t ∈ T3V12.filter (fun t => k ∈ t), zCoeff f (insert i (insert j t)) =
          ∑ t ∈ K.filter (fun t => k ∈ t), (if t = tstar then (-1 : ℤ) else 1) := by
        rw [Finset.sum_congr rfl (fun t ht => hz5_val t (Finset.mem_filter.mp ht).1)]
        calc
          ∑ t ∈ T3V12.filter (fun t => k ∈ t), (if t = tstar then (-1 : ℤ) else if t ∈ K then 1 else 0)
              = ∑ t ∈ K.filter (fun t => k ∈ t), (if t = tstar then (-1 : ℤ) else if t ∈ K then 1 else 0) := by
                symm; apply Finset.sum_subset (fun t ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩)
                intro t ht hnot
                have htK : t ∉ K := fun h => hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp ht).2⟩)
                have hne : t ≠ tstar := fun h => htK (h ▸ htsK)
                simp [hne, htK]
          _ = ∑ t ∈ K.filter (fun t => k ∈ t), (if t = tstar then (-1 : ℤ) else 1) :=
              Finset.sum_congr rfl (fun t ht => by simp [(Finset.mem_filter.mp ht).1])
      rw [h1']
      by_cases hks : k ∈ tstar
      · rw [if_pos hks]
        have htsm : tstar ∈ K.filter (fun t => k ∈ t) := Finset.mem_filter.mpr ⟨htsK, hks⟩
        rw [← Finset.add_sum_erase _ _ htsm, if_pos rfl]
        have hr : ∑ t ∈ (K.filter (fun t => k ∈ t)).erase tstar, (if t = tstar then (-1 : ℤ) else (1 : ℤ)) =
            (((K.filter (fun t => k ∈ t)).erase tstar).card : ℤ) := by
          rw [Finset.sum_congr rfl (fun t ht => if_neg (Finset.mem_erase.mp ht).1), Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hr, Finset.card_erase_of_mem htsm]
        have hpos : 1 ≤ (K.filter (fun t => k ∈ t)).card := Finset.card_pos.mpr ⟨tstar, htsm⟩
        omega
      · rw [if_neg hks, sub_zero]
        rw [Finset.sum_congr rfl (fun t ht => if_neg (fun h => hks (by rw [← h]; exact (Finset.mem_filter.mp ht).2))),
            Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_k] at h2; linarith
  have hdeg_in : ∀ k ∈ tstar, (K.filter (fun t => k ∈ t)).card = 3 ∨
      (K.filter (fun t => k ∈ t)).card = 6 ∨ (K.filter (fun t => k ∈ t)).card = 7 := by
    intro k hk
    have hr := hdeg_rel k (htsV12 hk); rw [if_pos hk] at hr
    have hne := link_edges_ne_one_two K hK3 heven_K k
    rcases hz3_std k (htsV12 hk) with hz | hz <;> cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;>
      (rw [hz, hv] at hr; simp [boolToInt] at hr; omega)
  have hdeg_out : ∀ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 0 ∨
      (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5 := by
    intro k hk
    have hkV12 := (Finset.mem_sdiff.mp hk).1; have hknot := (Finset.mem_sdiff.mp hk).2
    have hr := hdeg_rel k hkV12; rw [if_neg hknot] at hr
    have hne := link_edges_ne_one_two K hK3 heven_K k
    rcases hz3_std k hkV12 with hz | hz <;> cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;>
      (rw [hz, hv] at hr; simp only [boolToInt, mul_zero, mul_one, zero_add, sub_zero] at hr; omega)
  -- 4. Edge-degree dichotomy & `Even K.card`!
  let Vact : Finset (Fin 14) := V12.filter (fun k => 0 < (K.filter (fun t => k ∈ t)).card)
  let Eact : Finset (Finset (Fin 14)) := (Finset.powersetCard 2 V12).filter (fun e => 0 < (K.filter (fun t => e ⊆ t)).card)
  have hedge_out2 : ∀ e ∈ Eact, ¬ (e ⊆ tstar) → (K.filter (fun t => e ⊆ t)).card = 2 := by
    intro e he hnot
    have he2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have heV12 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
    have hpos := (Finset.mem_filter.mp he).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hge2 : 2 ≤ (K.filter (fun t => ({u, v} : Finset (Fin 14)) ⊆ t)).card := by
      rcases heven_K {u, v} (Finset.card_pair huv) with ⟨m, hm⟩; omega
    have hle2 : (K.filter (fun t => ({u, v} : Finset (Fin 14)) ⊆ t)).card ≤ 2 := by
      by_cases hu : u ∈ tstar
      · have hv_out : v ∈ V12 \ tstar := Finset.mem_sdiff.mpr ⟨heV12 (by simp), fun hv => hnot (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption)⟩
        have hv5 : (K.filter (fun t => v ∈ t)).card ≤ 5 := by rcases hdeg_out v hv_out with h | h | h <;> omega
        have := link_edge_deg_le_two_of_vdeg_le_five K hK3 heven_K huv.symm hv5
        rwa [Finset.pair_comm] at this
      · have hu_out : u ∈ V12 \ tstar := Finset.mem_sdiff.mpr ⟨heV12 (by simp), hu⟩
        have hu5 : (K.filter (fun t => u ∈ t)).card ≤ 5 := by rcases hdeg_out u hu_out with h | h | h <;> omega
        exact link_edge_deg_le_two_of_vdeg_le_five K hK3 heven_K huv hu5
    omega
  have hedge_in24 : ∀ e ∈ Finset.powersetCard 2 tstar,
      (K.filter (fun t => e ⊆ t)).card = 2 ∨ (K.filter (fun t => e ⊆ t)).card = 4 := by
    intro e he
    have hesub := (Finset.mem_powersetCard.mp he).1; have he2 := (Finset.mem_powersetCard.mp he).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hpos : 0 < (K.filter (fun t => ({u, v} : Finset (Fin 14)) ⊆ t)).card :=
      Finset.card_pos.mpr ⟨tstar, Finset.mem_filter.mpr ⟨htsK, hesub⟩⟩
    have hu7 : (K.filter (fun t => u ∈ t)).card ≤ 7 := by rcases hdeg_in u (hesub (by simp)) with h | h | h <;> omega
    have hle4 := link_edge_deg_le_four_of_vdeg_le_seven K hK3 heven_K huv hu7
    rcases heven_K {u, v} (Finset.card_pair huv) with ⟨m, hm⟩; omega
  -- Double count `3 * K.card = 2 * Eact.card + 2 * E4` (forcing `Even K.card`!)
  let E4set := (Finset.powersetCard 2 tstar).filter (fun e => (K.filter (fun t => e ⊆ t)).card = 4)
  have h3K_eq : 3 * K.card = 2 * Eact.card + 2 * E4set.card := by
    have h1' : 3 * K.card = ∑ t ∈ K, (Finset.powersetCard 2 t).card := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [Finset.card_powersetCard, hK3 t ht]),
          Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    have h2' : ∑ t ∈ K, (Finset.powersetCard 2 t).card = ∑ e ∈ Eact, (K.filter (fun t => e ⊆ t)).card := by
      have hr : ∀ t ∈ K, (Finset.powersetCard 2 t).card = ∑ e ∈ Eact, if e ⊆ t then 1 else 0 := by
        intro t ht; rw [← Finset.card_filter]; congr 1; ext e
        simp only [Eact, Finset.mem_filter, Finset.mem_powersetCard]; constructor
        · rintro ⟨het, he2⟩; exact ⟨⟨⟨Finset.Subset.trans het (hKV12 t ht), he2⟩, Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, het⟩⟩⟩, het⟩
        · rintro ⟨⟨⟨_, he2⟩, _⟩, het⟩; exact ⟨het, he2⟩
      rw [Finset.sum_congr rfl hr, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
    have hE4sub : E4set ⊆ Eact := fun e he => by
      have hm := Finset.mem_filter.mp he; have hs := Finset.mem_powersetCard.mp hm.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hs.1 htsV12, hs.2⟩, by omega⟩
    have hsum_E : ∑ e ∈ Eact, (K.filter (fun t => e ⊆ t)).card = 2 * Eact.card + 2 * E4set.card := by
      have hterm : ∀ e ∈ Eact, (K.filter (fun t => e ⊆ t)).card = 2 + if e ∈ E4set then 2 else 0 := by
        intro e he
        by_cases hes : e ⊆ tstar
        · have hem : e ∈ Finset.powersetCard 2 tstar :=
            Finset.mem_powersetCard.mpr ⟨hes, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩
          rcases hedge_in24 e hem with h2 | h4
          · rw [if_neg (fun hm => by have := (Finset.mem_filter.mp hm).2; omega), h2]
          · rw [if_pos (Finset.mem_filter.mpr ⟨hem, h4⟩), h4]
        · rw [if_neg (fun hm => hes (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hm).1).1),
              hedge_out2 e he hes]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          ← Finset.sum_filter, show Eact.filter (fun e => e ∈ E4set) = E4set by ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hE4sub h,
          Finset.sum_const, smul_eq_mul]; omega
    omega
  have hK_even : Even K.card := Nat.even_iff.mpr (by omega)
  -- 5. Exact arithmetic identity `2 * v4 + v5 + 3 * u6 + 2 * u7 = 15` and `χ(K) = 1 + u3 + E4`!
  let u3set := tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 3)
  let u6set := tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 6)
  let u7set := tstar.filter (fun k => (K.filter (fun t => k ∈ t)).card = 7)
  let v4set := (V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)
  let v5set := (V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)
  have hu_sum : u3set.card + u6set.card + u7set.card = 3 := by
    have hd1 : Disjoint u3set u6set := by rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hd2 : Disjoint (u3set ∪ u6set) u7set := by
      rw [Finset.disjoint_union_left]; constructor <;>
        (rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega)
    have hun : (u3set ∪ u6set) ∪ u7set = tstar := by
      ext k; simp only [u3set, u6set, u7set, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases hdeg_in k h with h3 | h6 | h7
        · exact Or.inl (Or.inl ⟨h, h3⟩)
        · exact Or.inl (Or.inr ⟨h, h6⟩)
        · exact Or.inr ⟨h, h7⟩
    have := Finset.card_union_of_disjoint hd2; rw [hun, Finset.card_union_of_disjoint hd1, hts3] at this; exact this.symm
  -- Characterize `Q`: `k ∈ Q ↔ (k ∈ tstar ∧ dK k ∈ {3, 7}) ∨ (k ∈ V12 \ tstar ∧ dK k = 5)`!
  have hQ_card : Q.card = v5set.card + u3set.card + u7set.card := by
    have hQeq : Q = v5set ∪ (u3set ∪ u7set) := by
      ext k; simp only [Q, v5set, u3set, u7set, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hkV12, hzm1k⟩
        have hr := hdeg_rel k hkV12
        by_cases hks : k ∈ tstar
        · rw [if_pos hks, hzm1k] at hr
          right; cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k))
          · rw [hv] at hr; simp [boolToInt] at hr; left; exact ⟨hks, by omega⟩
          · rw [hv] at hr; simp [boolToInt] at hr; right; exact ⟨hks, by omega⟩
        · rw [if_neg hks, hzm1k] at hr
          left; have hne := link_edges_ne_one_two K hK3 heven_K k
          cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k))
          · rw [hv] at hr; simp [boolToInt] at hr; omega
          · rw [hv] at hr; simp [boolToInt] at hr; exact ⟨⟨hkV12, hks⟩, by omega⟩
      · rintro (⟨⟨hkV12, hks⟩, hd5⟩ | (⟨hks, hd3⟩ | ⟨hks, hd7⟩))
        · have hr := hdeg_rel k hkV12; rw [if_neg hks, hd5] at hr
          refine ⟨hkV12, ?_⟩
          rcases hz3_std k hkV12 with hm1 | h0'
          · exact hm1
          · rw [h0'] at hr; cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;> simp [hv, boolToInt] at hr <;> omega
        · have hr := hdeg_rel k (htsV12 hks); rw [if_pos hks, hd3] at hr
          refine ⟨htsV12 hks, ?_⟩
          rcases hz3_std k (htsV12 hks) with hm1 | h0'
          · exact hm1
          · rw [h0'] at hr; cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;> simp [hv, boolToInt] at hr <;> omega
        · have hr := hdeg_rel k (htsV12 hks); rw [if_pos hks, hd7] at hr
          refine ⟨htsV12 hks, ?_⟩
          rcases hz3_std k (htsV12 hks) with hm1 | h0'
          · exact hm1
          · rw [h0'] at hr; cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;> simp [hv, boolToInt] at hr <;> omega
    have hd1 : Disjoint u3set u7set := by rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hd2 : Disjoint v5set (u3set ∪ u7set) := by
      rw [Finset.disjoint_union_right]; constructor <;>
        (rw [Finset.disjoint_left]; intro k h1' h2'; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1').1).2 (Finset.mem_filter.mp h2').1)
    rw [hQeq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]; omega
  -- Double-count `3 * K.card = ∑_{k ∈ V12} dK k = 4*v4 + 5*v5 + 3*u3 + 6*u6 + 7*u7`!
  have h3K_deg : 3 * K.card = 4 * v4set.card + 5 * v5set.card + 3 * u3set.card + 6 * u6set.card + 7 * u7set.card := by
    have hdc : 3 * K.card = ∑ k ∈ V12, (K.filter (fun t => k ∈ t)).card := by
      have h1' : 3 * K.card = ∑ t ∈ K, t.card := by
        rw [Finset.sum_congr rfl hK3, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2' : ∑ t ∈ K, t.card = ∑ k ∈ V12, (K.filter (fun t => k ∈ t)).card := by
        have hr : ∀ t ∈ K, t.card = ∑ k ∈ V12, if k ∈ t then 1 else 0 := by
          intro t ht; rw [← Finset.card_filter]; congr 1; ext k; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hKV12 t ht h, h⟩, fun h => h.2⟩
        rw [Finset.sum_congr rfl hr, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _; rw [Finset.card_filter]
      omega
    rw [hdc, ← Finset.union_sdiff_of_subset htsV12, Finset.sum_union Finset.disjoint_sdiff]
    have hts_sum : ∑ k ∈ tstar, (K.filter (fun t => k ∈ t)).card = 3 * u3set.card + 6 * u6set.card + 7 * u7set.card := by
      have hd1 : Disjoint u3set u6set := by rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
      have hd2 : Disjoint (u3set ∪ u6set) u7set := by
        rw [Finset.disjoint_union_left]; constructor <;> (rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega)
      have hun : (u3set ∪ u6set) ∪ u7set = tstar := by
        ext k; simp only [u3set, u6set, u7set, Finset.mem_union, Finset.mem_filter]; constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h; rcases hdeg_in k h with h3 | h6 | h7; exact Or.inl (Or.inl ⟨h, h3⟩); exact Or.inl (Or.inr ⟨h, h6⟩); exact Or.inr ⟨h, h7⟩
      have hs : ∑ k ∈ (u3set ∪ u6set) ∪ u7set, (K.filter (fun t => k ∈ t)).card =
          3 * u3set.card + 6 * u6set.card + 7 * u7set.card := by
        rw [Finset.sum_union hd2, Finset.sum_union hd1,
            Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
            Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
            Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
            Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        dsimp only [u3set, u6set, u7set]; omega
      rwa [hun] at hs
    have hout_sum : ∑ k ∈ V12 \ tstar, (K.filter (fun t => k ∈ t)).card = 4 * v4set.card + 5 * v5set.card := by
      let v0set := (V12 \ tstar).filter (fun k => (K.filter (fun t => k ∈ t)).card = 0)
      have hd1 : Disjoint v0set v4set := by rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
      have hd2 : Disjoint (v0set ∪ v4set) v5set := by
        rw [Finset.disjoint_union_left]; constructor <;> (rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega)
      have hun : (v0set ∪ v4set) ∪ v5set = V12 \ tstar := by
        ext k; simp only [v0set, v4set, v5set, Finset.mem_union, Finset.mem_filter]; constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h; rcases hdeg_out k h with h0' | h4 | h5; exact Or.inl (Or.inl ⟨h, h0'⟩); exact Or.inl (Or.inr ⟨h, h4⟩); exact Or.inr ⟨h, h5⟩
      have hs : ∑ k ∈ (v0set ∪ v4set) ∪ v5set, (K.filter (fun t => k ∈ t)).card =
          4 * v4set.card + 5 * v5set.card := by
        rw [Finset.sum_union hd2, Finset.sum_union hd1,
            Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
            Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
            Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
            Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        dsimp only [v4set, v5set]; omega
      rwa [hun] at hs
    omega
  have harith : 2 * v4set.card + v5set.card + 3 * u6set.card + 2 * u7set.card = 15 := by omega
  have hVact_card : Vact.card = v4set.card + v5set.card + 3 := by
    have hVeq : Vact = tstar ∪ (v4set ∪ v5set) := by
      ext k; simp only [Vact, v4set, v5set, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hkV12, hpos⟩; by_cases hks : k ∈ tstar
        · exact Or.inl hks
        · right; rcases hdeg_out k (Finset.mem_sdiff.mpr ⟨hkV12, hks⟩) with h0' | h4 | h5
          · omega
          · exact Or.inl ⟨⟨hkV12, hks⟩, h4⟩
          · exact Or.inr ⟨⟨hkV12, hks⟩, h5⟩
      · rintro (hks | (⟨⟨hkV12, _⟩, h4⟩ | ⟨⟨hkV12, _⟩, h5⟩))
        · refine ⟨htsV12 hks, ?_⟩; rcases hdeg_in k hks with h | h | h <;> omega
        · exact ⟨hkV12, by omega⟩
        · exact ⟨hkV12, by omega⟩
    have hd1 : Disjoint v4set v5set := by rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hd2 : Disjoint tstar (v4set ∪ v5set) := by
      rw [Finset.disjoint_union_right]; constructor <;>
        (rw [Finset.disjoint_left]; intro k h1' h2'; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2').1).2 h1')
    rw [hVeq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hts3]; omega
  have hchi_eq : (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 1 + (u3set.card : ℤ) + (E4set.card : ℤ) := by
    omega
  -- 6. Invoke our exhaustion-free pure-combinatorial collapse theorem!
  obtain ⟨hu3_le1, hE4_le1, hsum_le1⟩ := sntc_pure_topological_collapse K tstar V12 hV12_12 hts3 htsV12 htsK
    hK3 hKV12 heven_K hdeg_in hdeg_out harith
  refine ⟨htsK, hKcard_eq, hK_even, hdeg_in, hdeg_out, hedge_out2, hedge_in24, harith, hchi_eq,
    hu3_le1, hE4_le1, hsum_le1, ?_⟩
  change (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 1 ∨
    (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 2
  change u3set.card + E4set.card ≤ 1 at hsum_le1
  omega

/-! ### Part 3: Companion Complete `M4` Structure for Deg-3 `(+1)` and `(-2)` `R_{ij} = 2` Anomalies -/

/-- **Complete `R_{ij} = 2` Degree-3 Anomaly Complex Structure (`M4`)**:
For any normalized, origin-sensitive, pointwise self-dual `(14, 5)` Boolean function `f`,
any isolated pair `i ≠ j` with `pairSlack f i j = 2`, and unique degree-3 anomaly at `c ∈ V12`
(`zCoeff f {i, j, c} = 1 ∨ zCoeff f {i, j, c} = -2`), let `K` be the triangle complex on `V12`:
1. Every active edge `e` of `K` lies in **EXACTLY 2** triangles (even edges incident to `c`!).
2. Every `k ∈ V12 \ {c}` has `d_K(k) ∈ {0, 4, 5}`, and `Even K.card`.
3. If `zCoeff f {i, j, c} = 1`: `d_K(c) = 3`, `K.card = 7 + v5`, `2 * v4 + v5 = 9`, `χ(K) = 2`!
4. If `zCoeff f {i, j, c} = -2`: `d_K(c) = 6`, `K.card = 10 + v5`, `2 * v4 + v5 = 12`, `χ(K) = 2`! -/
theorem isolated_r2_deg3_anomaly_complex_structure_raw :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ i j : Fin 14, i ≠ j →
        defectDeg f i = 0 → defectDeg f j = 0 →
        pairSlack f i j = 2 →
        ∀ c : Fin 14, c ≠ i → c ≠ j → (zCoeff f {i, j, c} = 1 ∨ zCoeff f {i, j, c} = -2) →
        let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
        let K : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 3 V12).filter (fun t => zCoeff f (insert i (insert j t)) ≠ 0)
        let Vact : Finset (Fin 14) := V12.filter (fun k => 0 < (K.filter (fun t => k ∈ t)).card)
        let Eact : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 2 V12).filter (fun e => 0 < (K.filter (fun t => e ⊆ t)).card)
        let v4 : ℕ := ((V12.erase c).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)).card
        let v5 : ℕ := ((V12.erase c).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)).card
        (∀ e ∈ Eact, (K.filter (fun t => e ⊆ t)).card = 2) ∧
        (∀ k ∈ V12.erase c, (K.filter (fun t => k ∈ t)).card = 0 ∨
          (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5) ∧
        Even K.card ∧
        (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 2 ∧
        (zCoeff f {i, j, c} = 1 → (K.filter (fun t => c ∈ t)).card = 3 ∧ K.card = 7 + v5 ∧ 2 * v4 + v5 = 9) ∧
        (zCoeff f {i, j, c} = -2 → (K.filter (fun t => c ∈ t)).card = 6 ∧ K.card = 10 + v5 ∧ 2 * v4 + v5 = 12) := by
  classical
  intro f hdeg h0 h1 hsd i j hij hi0 hj0 hr2 c hci hcj hzc
  dsimp only
  let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
  let T3V12 : Finset (Finset (Fin 14)) := Finset.powersetCard 3 V12
  let K : Finset (Finset (Fin 14)) := T3V12.filter (fun t => zCoeff f (insert i (insert j t)) ≠ 0)
  let Vact : Finset (Fin 14) := V12.filter (fun k => 0 < (K.filter (fun t => k ∈ t)).card)
  let Eact : Finset (Finset (Fin 14)) := (Finset.powersetCard 2 V12).filter (fun e => 0 < (K.filter (fun t => e ⊆ t)).card)
  have hcV12 : c ∈ V12 := Finset.mem_erase.mpr ⟨hcj, Finset.mem_erase.mpr ⟨hci, Finset.mem_univ c⟩⟩
  have hT3card : ({i, j, c} : Finset (Fin 14)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hci.symm]), Finset.card_insert_of_notMem (by simp [hcj.symm]), Finset.card_singleton]
  have hT3_r2 : coeffSlack f {i, j, c} = 2 := by
    unfold coeffSlack; simp only [hT3card]; rcases hzc with h | h <;> rw [h] <;> norm_num
  have hT3_mem : ({i, j, c} : Finset (Fin 14)) ∈ subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by simp, by simp⟩
  have hcs0 : ∀ T ∈ subsetsLe5, i ∈ T → j ∈ T → T ≠ {i, j, c} → coeffSlack f T = 0 := by
    intro T hT hiTm hjTm hne
    have hmem : T ∈ (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)).erase {i, j, c} :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hT, hiTm, hjTm⟩⟩
    have hadd := Finset.add_sum_erase (subsetsLe5.filter (fun T => i ∈ T ∧ j ∈ T)) (coeffSlack f) hT3_mem
    unfold pairSlack at hr2
    have hle := Finset.single_le_sum (fun U _ => coeffSlack_nonneg f U) hmem
    have hnn := coeffSlack_nonneg f T
    omega
  have hz3_std : ∀ k ∈ V12.erase c, zCoeff f {i, j, k} = -1 ∨ zCoeff f {i, j, k} = 0 := by
    intro k hk
    have hkc := (Finset.mem_erase.mp hk).1
    have hkV12 := (Finset.mem_erase.mp hk).2
    have hkj := (Finset.mem_erase.mp hkV12).1; have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hkV12).2).1
    have hc3 : ({i, j, k} : Finset (Fin 14)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
    have hne : ({i, j, k} : Finset (Fin 14)) ≠ {i, j, c} := fun h => by
      have hkc' : k ∈ ({i, j, c} : Finset (Fin 14)) := h ▸ by simp
      simp [hki, hkj, hkc] at hkc'
    have hc0 := hcs0 {i, j, k} (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) (by simp) (by simp) hne
    unfold coeffSlack at hc0; simp only [hc3] at hc0
    rcases mul_eq_zero.mp hc0 with h | h <;> [right; left] <;> omega
  have hz5_01 : ∀ t ∈ T3V12, zCoeff f (insert i (insert j t)) = if t ∈ K then 1 else 0 := by
    intro t ht
    have hts := Finset.mem_powersetCard.mp ht
    have hit : i ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hts.1 h)).2).1 rfl
    have hjt : j ∉ t := fun h => (Finset.mem_erase.mp (hts.1 h)).1 rfl
    have hc5 : (insert i (insert j t)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hit]), Finset.card_insert_of_notMem hjt, hts.2]
    have hc0 := hcs0 (insert i (insert j t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) (by simp) (by simp)
      (fun h => by rw [h] at hc5; omega)
    unfold coeffSlack at hc0; simp only [hc5] at hc0
    have h01 : zCoeff f (insert i (insert j t)) = 0 ∨ zCoeff f (insert i (insert j t)) = 1 := by
      rcases mul_eq_zero.mp hc0 with h | h <;> [left; right] <;> omega
    by_cases htK : t ∈ K
    · rw [if_pos htK]; have hnz := (Finset.mem_filter.mp htK).2; omega
    · rw [if_neg htK]; by_contra hnz; exact htK (Finset.mem_filter.mpr ⟨ht, hnz⟩)
  obtain ⟨hlaw1, hlaw2, hlaw3⟩ := isolated_pair_fourier_laws f hdeg h0 h1 hsd hij hi0 hj0
  have hK3 : ∀ t ∈ K, t.card = 3 := fun t ht => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
  have hKV12 : ∀ t ∈ K, t ⊆ V12 := fun t ht => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
  have heven_K : ∀ e : Finset (Fin 14), e.card = 2 → Even (K.filter (fun t => e ⊆ t)).card := by
    intro e he2; by_cases heV12 : e ⊆ V12
    · have hevZ := hlaw3 e (Finset.mem_powersetCard.mpr ⟨heV12, he2⟩)
      have hsum_eq : ∑ t ∈ T3V12.filter (fun t => e ⊆ t), zCoeff f (insert i (insert j t)) =
          ((K.filter (fun t => e ⊆ t)).card : ℤ) := by
        rw [Finset.sum_congr rfl (fun t ht => hz5_01 t (Finset.mem_filter.mp ht).1), ← Finset.sum_filter,
            show (T3V12.filter (fun t => e ⊆ t)).filter (fun t => t ∈ K) = K.filter (fun t => e ⊆ t) by
              ext t; simp only [K, Finset.mem_filter]; tauto,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq] at hevZ; rcases hevZ with ⟨m, hm⟩; exact Nat.even_iff.mpr (by omega)
    · have hemp : K.filter (fun t => e ⊆ t) = ∅ := Finset.filter_eq_empty_iff.mpr (fun t ht hsub =>
        heV12 (Finset.Subset.trans hsub (hKV12 t ht)))
      rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
  have hdeg_rel : ∀ k ∈ V12,
      zCoeff f {i, j, k} + ((K.filter (fun t => k ∈ t)).card : ℤ) =
      4 * boolToInt (f (fun m => decide (m = i ∨ m = j ∨ m = k))) := by
    intro k hk; have h2 := hlaw2 k hk
    have hsum_k : ∑ t ∈ T3V12.filter (fun t => k ∈ t), zCoeff f (insert i (insert j t)) =
        ((K.filter (fun t => k ∈ t)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun t ht => hz5_01 t (Finset.mem_filter.mp ht).1), ← Finset.sum_filter,
          show (T3V12.filter (fun t => k ∈ t)).filter (fun t => t ∈ K) = K.filter (fun t => k ∈ t) by
            ext t; simp only [K, Finset.mem_filter]; tauto,
          Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_k] at h2; exact h2
  have hdeg_out : ∀ k ∈ V12.erase c, (K.filter (fun t => k ∈ t)).card = 0 ∨
      (K.filter (fun t => k ∈ t)).card = 4 ∨ (K.filter (fun t => k ∈ t)).card = 5 := by
    intro k hk; have hr := hdeg_rel k (Finset.mem_erase.mp hk).2
    have hne := link_edges_ne_one_two K hK3 heven_K k
    rcases hz3_std k hk with hz | hz <;> cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k)) <;>
      (rw [hz, hv] at hr; simp only [boolToInt, mul_zero, mul_one, zero_add] at hr; omega)
  have hdeg_c_pos1 : zCoeff f {i, j, c} = 1 → (K.filter (fun t => c ∈ t)).card = 3 := by
    intro hz1; have hr := hdeg_rel c hcV12; rw [hz1] at hr
    cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = c)) <;> simp [hv, boolToInt] at hr <;> omega
  have hdeg_c_neg2 : zCoeff f {i, j, c} = -2 → (K.filter (fun t => c ∈ t)).card = 6 := by
    intro hzm2; have hr := hdeg_rel c hcV12; rw [hzm2] at hr
    have hne := link_edges_ne_one_two K hK3 heven_K c
    cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = c)) <;> simp [hv, boolToInt] at hr <;> omega
  -- Every active edge `e ∈ Eact` has an endpoint `≠ c`, whose degree is `≤ 5`, hence `degE e = 2`!
  have hedge_all2 : ∀ e ∈ Eact, (K.filter (fun t => e ⊆ t)).card = 2 := by
    intro e he
    have he2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have heV12 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
    have hpos := (Finset.mem_filter.mp he).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hge2 : 2 ≤ (K.filter (fun t => ({u, v} : Finset (Fin 14)) ⊆ t)).card := by
      rcases heven_K {u, v} (Finset.card_pair huv) with ⟨m, hm⟩; omega
    have hle2 : (K.filter (fun t => ({u, v} : Finset (Fin 14)) ⊆ t)).card ≤ 2 := by
      by_cases huc : u = c
      · have hvc : v ≠ c := fun h => huv (huc.trans h.symm)
        have hv5 : (K.filter (fun t => v ∈ t)).card ≤ 5 := by
          rcases hdeg_out v (Finset.mem_erase.mpr ⟨hvc, heV12 (by simp)⟩) with h | h | h <;> omega
        have := link_edge_deg_le_two_of_vdeg_le_five K hK3 heven_K huv.symm hv5
        rwa [Finset.pair_comm] at this
      · have hu5 : (K.filter (fun t => u ∈ t)).card ≤ 5 := by
          rcases hdeg_out u (Finset.mem_erase.mpr ⟨huc, heV12 (by simp)⟩) with h | h | h <;> omega
        exact link_edge_deg_le_two_of_vdeg_le_five K hK3 heven_K huv hu5
    omega
  have h3K_2E : 3 * K.card = 2 * Eact.card := by
    have h1' : 3 * K.card = ∑ t ∈ K, (Finset.powersetCard 2 t).card := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [Finset.card_powersetCard, hK3 t ht]),
          Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    have h2' : ∑ t ∈ K, (Finset.powersetCard 2 t).card = ∑ e ∈ Eact, (K.filter (fun t => e ⊆ t)).card := by
      have hr : ∀ t ∈ K, (Finset.powersetCard 2 t).card = ∑ e ∈ Eact, if e ⊆ t then 1 else 0 := by
        intro t ht; rw [← Finset.card_filter]; congr 1; ext e
        simp only [Eact, Finset.mem_filter, Finset.mem_powersetCard]; constructor
        · rintro ⟨het, he2⟩; exact ⟨⟨⟨Finset.Subset.trans het (hKV12 t ht), he2⟩, Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, het⟩⟩⟩, het⟩
        · rintro ⟨⟨⟨_, he2⟩, _⟩, het⟩; exact ⟨het, he2⟩
      rw [Finset.sum_congr rfl hr, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
    rw [h1', h2', Finset.sum_congr rfl hedge_all2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hK_even : Even K.card := Nat.even_iff.mpr (by omega)
  let v4set := (V12.erase c).filter (fun k => (K.filter (fun t => k ∈ t)).card = 4)
  let v5set := (V12.erase c).filter (fun k => (K.filter (fun t => k ∈ t)).card = 5)
  have hQ_out : ∑ k ∈ V12.erase c, zCoeff f {i, j, k} = -(v5set.card : ℤ) := by
    have hrew : ∀ k ∈ V12.erase c, zCoeff f {i, j, k} = if k ∈ v5set then (-1 : ℤ) else 0 := by
      intro k hk; have hr := hdeg_rel k (Finset.mem_erase.mp hk).2
      have hne := link_edges_ne_one_two K hK3 heven_K k
      rcases hz3_std k hk with hm1 | h0'
      · cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k))
        · rw [hm1, hv] at hr; simp [boolToInt] at hr; omega
        · rw [hm1, hv] at hr; simp [boolToInt] at hr
          rw [if_pos (Finset.mem_filter.mpr ⟨hk, by omega⟩), hm1]
      · cases hv : f (fun m => decide (m = i ∨ m = j ∨ m = k))
        · rw [h0', hv] at hr; simp only [boolToInt, mul_zero, zero_add] at hr
          rw [if_neg (fun hm => by have := (Finset.mem_filter.mp hm).2; omega), h0']
        · rw [h0', hv] at hr; simp only [boolToInt, mul_one, zero_add] at hr
          rw [if_neg (fun hm => by have := (Finset.mem_filter.mp hm).2; omega), h0']
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
        show (V12.erase c).filter (fun k => k ∈ v5set) = v5set by ext k; simp [v5set],
        Finset.sum_const, nsmul_eq_mul]; ring
  have hsumK_eq : ∑ t ∈ T3V12, zCoeff f (insert i (insert j t)) = (K.card : ℤ) := by
    rw [Finset.sum_congr rfl hz5_01, ← Finset.sum_filter,
        show T3V12.filter (fun t => t ∈ K) = K by ext t; simp [K],
        Finset.sum_const, nsmul_eq_mul, mul_one]
  have hK_formula : zCoeff f {i, j, c} - (v5set.card : ℤ) + (K.card : ℤ) = 8 := by
    rw [← Finset.add_sum_erase V12 _ hcV12, hQ_out, hsumK_eq] at hlaw1; linarith
  have h3K_deg : 3 * K.card = (K.filter (fun t => c ∈ t)).card + 4 * v4set.card + 5 * v5set.card := by
    have hdc : 3 * K.card = ∑ k ∈ V12, (K.filter (fun t => k ∈ t)).card := by
      have h1' : 3 * K.card = ∑ t ∈ K, t.card := by
        rw [Finset.sum_congr rfl hK3, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2' : ∑ t ∈ K, t.card = ∑ k ∈ V12, (K.filter (fun t => k ∈ t)).card := by
        have hr : ∀ t ∈ K, t.card = ∑ k ∈ V12, if k ∈ t then 1 else 0 := by
          intro t ht; rw [← Finset.card_filter]; congr 1; ext k; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hKV12 t ht h, h⟩, fun h => h.2⟩
        rw [Finset.sum_congr rfl hr, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _; rw [Finset.card_filter]
      omega
    rw [hdc, ← Finset.add_sum_erase V12 _ hcV12]
    let v0set := (V12.erase c).filter (fun k => (K.filter (fun t => k ∈ t)).card = 0)
    have hd1 : Disjoint v0set v4set := by rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hd2 : Disjoint (v0set ∪ v4set) v5set := by
      rw [Finset.disjoint_union_left]; constructor <;> (rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega)
    have hun : (v0set ∪ v4set) ∪ v5set = V12.erase c := by
      ext k; simp only [v0set, v4set, v5set, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases hdeg_out k h with h0' | h4 | h5; exact Or.inl (Or.inl ⟨h, h0'⟩); exact Or.inl (Or.inr ⟨h, h4⟩); exact Or.inr ⟨h, h5⟩
    have hs : ∑ k ∈ (v0set ∪ v4set) ∪ v5set, (K.filter (fun t => k ∈ t)).card =
        4 * v4set.card + 5 * v5set.card := by
      rw [Finset.sum_union hd2, Finset.sum_union hd1,
          Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
          Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
          Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
          Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [v4set, v5set]; omega
    rw [hun] at hs; omega
  have hVact_card : Vact.card = v4set.card + v5set.card + 1 := by
    have hdc_pos : 0 < (K.filter (fun t => c ∈ t)).card := by
      rcases hzc with h1' | hm2
      · rw [hdeg_c_pos1 h1']; decide
      · rw [hdeg_c_neg2 hm2]; decide
    have hVeq : Vact = insert c (v4set ∪ v5set) := by
      ext k; simp only [Vact, v4set, v5set, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hkV12, hpos⟩; by_cases hkc : k = c
        · exact Or.inl hkc
        · right; rcases hdeg_out k (Finset.mem_erase.mpr ⟨hkc, hkV12⟩) with h0' | h4 | h5
          · omega
          · exact Or.inl ⟨⟨hkc, hkV12⟩, h4⟩
          · exact Or.inr ⟨⟨hkc, hkV12⟩, h5⟩
      · rintro (rfl | (⟨⟨_, hkV12⟩, h4⟩ | ⟨⟨_, hkV12⟩, h5⟩))
        · exact ⟨hcV12, hdc_pos⟩
        · exact ⟨hkV12, by omega⟩
        · exact ⟨hkV12, by omega⟩
    have hd1 : Disjoint v4set v5set := by rw [Finset.disjoint_left]; intro k h1' h2'; have a := (Finset.mem_filter.mp h1').2; have b := (Finset.mem_filter.mp h2').2; omega
    have hcnot : c ∉ v4set ∪ v5set := by simp [v4set, v5set]
    rw [hVeq, Finset.card_insert_of_notMem hcnot, Finset.card_union_of_disjoint hd1]
  refine ⟨hedge_all2, hdeg_out, hK_even, ?_, ?_, ?_⟩
  · change (Vact.card : ℤ) - (Eact.card : ℤ) + (K.card : ℤ) = 2
    rcases hzc with h1' | hm2
    · have := hdeg_c_pos1 h1'; omega
    · have := hdeg_c_neg2 hm2; omega
  · intro hz1
    change (K.filter (fun t => c ∈ t)).card = 3 ∧ K.card = 7 + v5set.card ∧ 2 * v4set.card + v5set.card = 9
    have := hdeg_c_pos1 hz1; omega
  · intro hzm2
    change (K.filter (fun t => c ∈ t)).card = 6 ∧ K.card = 10 + v5set.card ∧ 2 * v4set.card + v5set.card = 12
    have := hdeg_c_neg2 hzm2; omega

end DegreeSensitivity
