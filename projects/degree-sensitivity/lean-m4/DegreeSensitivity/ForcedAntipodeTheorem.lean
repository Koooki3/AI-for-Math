module

public import DegreeSensitivity.ForcedAntipodeCertData
public import DegreeSensitivity.ForcedAntipodeGraph
public import DegreeSensitivity.RigidityMoments

@[expose] public section

/-!
# End-to-End Formal Proofs of `layer2_ge_85_deg5_dim14` and `forced_antipode_deg5_dim14`

Complete, zero-`sorry`, zero-`native_decide` proofs (using only `[propext, Classical.choice, Quot.sound]`)
of two structural theorems for normalized degree-5 Boolean functions on 14 variables:

1. **`layer2_ge_85_deg5_dim14_proof`**: Unconditionally, `S_2(f) ≥ 85` (equivalently, the defect
   graph `G_f` has `≤ 6` edges and hence `≥ 2` isolated vertices; eliminates the unique `S_2 = 84`
   integer layer profile inside the Lean kernel).
2. **`forced_antipode_deg5_dim14_proof` (Forced Antipode Theorem)**: Every normalized `(14, 5)`
   Boolean function MUST satisfy `f(1^14) = true`. Proof pipeline:
   - Steps 1A–1B (`faStep1aCert`, `faStep1bCert`): `f(1^14) = false ⇒ S_2 = 91, S_13 = 0`.
   - Steps 2A–2B (`faStep2aCert`, `faStep2bCert`): `⇒ S_3 = 224`, uniquely fixing all 15 layer
     sums `faSProfile` via 6th finite differences `Δ^6 p(k) = 0`.
   - Step 3 (`faStep3Cert`, 5 integer PSD vectors): `m(3,3,2) - m(3,4,3) < 6161/48048`, forcing
     `∑_P (d_P - 7)(d_P - 8) + 3 ∑_Q (2 f(Q) - q_Q + 2)^2 < 1`, so `d_P ∈ {7, 8}` for all
     2-subsets `P` and `q_Q = 2 + 2 f(Q)` for all 4-subsets `Q`.
   - Step 4 (`ForcedAntipodeGraph.no_trifree_2k2free_13_deg45`): The 13-vertex link graph of
     weight-3 zeros at coordinate `Fin.last 13` is triangle-free, induced-`2K₂`-free, with all
     degrees in `{4, 5}` — contradiction!
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Basic Counting & Integrality Helpers -/

private lemma sum_boolToReal_eq_natCast {α : Type*} (S : Finset α) (g : α → Bool) :
    ∃ m : ℕ, ∑ x ∈ S, boolToReal (g x) = (m : ℝ) := by
  refine ⟨(S.filter (fun x => g x = true)).card, ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases g x <;> simp [boolToReal]

private lemma realLayerSum_eq_card {n k : ℕ} (f : BooleanFun n) :
    realLayerSum (fun x => boolToReal (f x)) k =
      (((hammingLayer n k).filter (fun x => f x = true)).card : ℝ) := by
  unfold realLayerSum
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases h : f x <;> simp [boolToReal, h]

private lemma realLayerSum_eq_natCast {n : ℕ} (f : BooleanFun n) (k : ℕ) :
    ∃ s : ℕ, realLayerSum (fun x => boolToReal (f x)) k = (s : ℝ) :=
  sum_boolToReal_eq_natCast (hammingLayer n k) f

private lemma realLayerSum_eq_choose_mul_layerAvg {n k : ℕ} (f : BooleanFun n) (hk : k ≤ n) :
    realLayerSum (fun x => boolToReal (f x)) k =
      (Nat.choose n k : ℝ) * layerAvg (fun x => boolToReal (f x)) k := by
  have hc : (Nat.choose n k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [layerAvg, mul_div_cancel₀ _ hc]

private lemma realLayerSum_le_choose {n k : ℕ} (f : BooleanFun n) (hk : k ≤ n) :
    realLayerSum (fun x => boolToReal (f x)) k ≤ (Nat.choose n k : ℝ) := by
  rw [realLayerSum_eq_choose_mul_layerAvg f hk]
  have hle := layerAvg_bool_le_one f k hk
  have hc : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma basisVec_eq_decide {n : ℕ} (i : Fin n) :
    basisVec i = (fun j => decide (j = i)) := by
  funext j; exact basisVec_apply i j

private lemma countFin_eq_finset_card :
    ∀ (n : ℕ) (p : Fin n → Bool),
      ForcedAntipodeGraph.countFin n p =
        (Finset.univ.filter (fun i : Fin n => p i = true)).card
  | 0, p => by simp [ForcedAntipodeGraph.countFin]
  | n + 1, p => by
      simp only [ForcedAntipodeGraph.countFin]
      rw [countFin_eq_finset_card n (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin n,
          (if p i.castSucc = true then (1 : ℕ) else 0) =
            (if p ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = true then 1 else 0) := fun _ => rfl
      simp only [hcast]
      have hlast : Fin.last n = ⟨n, Nat.lt_succ_self n⟩ := rfl
      rw [hlast]; omega

/-! ### Part 2: Unconditional Layer-2 Bound (`S_2 ≥ 85`) -/

/-- Complete kernel-verified proof of `layer2_ge_85_deg5_dim14`. -/
theorem layer2_ge_85_deg5_dim14_proof
    (f : BooleanFun 14) (hf : polyDegree f ≤ 5)
    (hf0 : f (fun _ => false) = false)
    (hf1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    85 ≤ (Finset.univ.filter (fun x : Fin 14 → Bool =>
      (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card := by
  have hf0' : f (zeroVec 14) = false := hf0
  have hf1' : ∀ i : Fin 14, f (basisVec i) = true := by
    intro i; rw [basisVec_eq_decide]; exact hf1 i
  have hcert := layerAvg_bound_of_bino_cert_sliced f hf hf0' hf1' [] (by simp)
    s2Ge85Cert 2 1 s2Ge85Scale s2Ge85Lb s2Ge85Cert_u_ok s2Ge85Cert_c_ok
  have hsc : (0 : ℝ) < (s2Ge85Scale : ℝ) := by exact_mod_cast s2Ge85Scale_pos
  have hstr : (84 : ℝ) * (s2Ge85Scale : ℝ) < 91 * (s2Ge85Lb : ℝ) := by
    exact_mod_cast s2Ge85Lb_strict
  have hgt : (84 : ℝ) < 91 * layerAvg (fun x => boolToReal (f x)) 2 := by
    push_cast at hcert; nlinarith
  have hc2 : Nat.choose 14 2 = 91 := by rw [← fastChoose_eq]; decide
  have hsum := realLayerSum_eq_choose_mul_layerAvg f (k := 2) (by omega)
  rw [hc2, realLayerSum_eq_card] at hsum
  have h91 : ((91 : ℕ) : ℝ) = 91 := by norm_num
  rw [h91] at hsum
  have hcard_gt : (84 : ℝ) < (((hammingLayer 14 2).filter (fun x => f x = true)).card : ℝ) := by
    linarith
  have hcard_nat : 85 ≤ ((hammingLayer 14 2).filter (fun x => f x = true)).card := by
    have : 84 < ((hammingLayer 14 2).filter (fun x => f x = true)).card := by
      exact_mod_cast hcard_gt
    omega
  have hfilt_eq : (hammingLayer 14 2).filter (fun x => f x = true) =
      Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true) := by
    ext x
    rw [Finset.mem_filter, mem_hammingLayer_iff, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ x, h⟩, fun h => h.2⟩
  rw [← hfilt_eq]
  exact hcard_nat

/-! ### Part 3: Forced Antipode Steps 1–2 & Unique Layer Profile (`faSProfile`) -/

private lemma deg5_diff6_dim14 (f : BooleanFun 14) (hf : polyDegree f ≤ 5) (k : ℕ) (hk : k + 6 ≤ 14) :
    layerAvg (fun x => boolToReal (f x)) k -
    6 * layerAvg (fun x => boolToReal (f x)) (k + 1) +
    15 * layerAvg (fun x => boolToReal (f x)) (k + 2) -
    20 * layerAvg (fun x => boolToReal (f x)) (k + 3) +
    15 * layerAvg (fun x => boolToReal (f x)) (k + 4) -
    6 * layerAvg (fun x => boolToReal (f x)) (k + 5) +
    layerAvg (fun x => boolToReal (f x)) (k + 6) = 0 := by
  have h := layerAvg_finDiff_eq_zero f hf hk
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  have hc0 : Nat.choose 6 0 = 1 := by decide
  have hc1 : Nat.choose 6 1 = 6 := by decide
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  have hc4 : Nat.choose 6 4 = 15 := by decide
  have hc5 : Nat.choose 6 5 = 6 := by decide
  have hc6 : Nat.choose 6 6 = 1 := by decide
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6] at h
  norm_num at h
  linarith

private lemma fa_step12_bounds (f : BooleanFun 14) (hf : polyDegree f ≤ 5)
    (hf0 : f (zeroVec 14) = false) (hf1 : ∀ i : Fin 14, f (basisVec i) = true)
    (hf14 : f (fun _ => true) = false) :
    layerAvg (fun x => boolToReal (f x)) 2 = 1 ∧
    layerAvg (fun x => boolToReal (f x)) 3 = 8 / 13 ∧
    layerAvg (fun x => boolToReal (f x)) 13 = 0 ∧
    layerAvg (fun x => boolToReal (f x)) 14 = 0 := by
  set p : ℕ → ℝ := fun k => layerAvg (fun x => boolToReal (f x)) k
  -- Show p 14 = 0 from f (fun _ => true) = false
  have hp14 : p 14 = 0 := by
    have hsum14 : realLayerSum (fun x => boolToReal (f x)) 14 = 0 := by
      unfold realLayerSum
      apply Finset.sum_eq_zero; intro x hx
      have hcard : (supportOf x).card = 14 := mem_hammingLayer_iff.mp hx
      have hsupp : supportOf x = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
      have hxall : x = (fun _ => true) := by
        funext i
        have hi : i ∈ supportOf x := by rw [hsupp]; exact Finset.mem_univ i
        exact (mem_supportOf.mp hi)
      rw [hxall, hf14]; rfl
    simp [p, layerAvg, hsum14]
  have hextra1 : ∀ q ∈ ([(14, 0)] : List (ℕ × ℕ)),
      layerAvg (fun x => boolToReal (f x)) q.1 = (q.2 : ℝ) := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simpa using hp14
  -- Step 1A: p 2 > 90/91 => S_2 = 91 => p 2 = 1
  have hp2 : p 2 = 1 := by
    have hcert := layerAvg_bound_of_bino_cert_sliced f hf hf0 hf1 [(14, 0)] hextra1
      faStep1aCert 2 1 faStep1aScale faStep1aLb faStep1aCert_u_ok faStep1aCert_c_ok
    have hsc : (0 : ℝ) < (faStep1aScale : ℝ) := by exact_mod_cast faStep1aScale_pos
    have hstr : (90 : ℝ) * (faStep1aScale : ℝ) < 91 * (faStep1aLb : ℝ) := by
      exact_mod_cast faStep1aLb_strict
    have hgt : (90 : ℝ) < 91 * p 2 := by dsimp only [p]; push_cast at hcert; nlinarith
    obtain ⟨s2, hs2⟩ := realLayerSum_eq_natCast f 2
    have hc2 : Nat.choose 14 2 = 91 := by rw [← fastChoose_eq]; decide
    have hsum := realLayerSum_eq_choose_mul_layerAvg f (k := 2) (by omega)
    rw [hs2, hc2] at hsum
    have hle := realLayerSum_le_choose f (k := 2) (by omega)
    rw [hs2, hc2] at hle
    norm_num at hsum hle
    have hs2_gt : (90 : ℝ) < (s2 : ℝ) := by dsimp only [p] at hgt; linarith
    have hs2_nat : s2 = 91 := by
      have h1 : 90 < s2 := by exact_mod_cast hs2_gt
      have h2 : s2 ≤ 91 := by exact_mod_cast hle
      omega
    rw [hs2_nat] at hsum; dsimp only [p]; norm_num at hsum; linarith
  -- Step 1B: -p 13 > -1/14 => S_13 = 0 => p 13 = 0
  have hp13 : p 13 = 0 := by
    have hcert := layerAvg_bound_of_bino_cert_sliced f hf hf0 hf1 [(14, 0)] hextra1
      faStep1bCert 13 (-1) faStep1bScale faStep1bLb faStep1bCert_u_ok faStep1bCert_c_ok
    have hsc : (0 : ℝ) < (faStep1bScale : ℝ) := by exact_mod_cast faStep1bScale_pos
    have hstr : -(faStep1bScale : ℝ) < 14 * (faStep1bLb : ℝ) := by
      have hR : ((-1 : ℤ) * (faStep1bScale : ℤ) : ℝ) < ((14 : ℤ) * faStep1bLb : ℝ) := by
        exact_mod_cast faStep1bLb_strict
      push_cast at hR; linarith
    have hlt : 14 * p 13 < 1 := by dsimp only [p]; push_cast at hcert; nlinarith
    obtain ⟨s13, hs13⟩ := realLayerSum_eq_natCast f 13
    have hc13 : Nat.choose 14 13 = 14 := by rw [← fastChoose_eq]; decide
    have hsum := realLayerSum_eq_choose_mul_layerAvg f (k := 13) (by omega)
    rw [hs13, hc13] at hsum
    norm_num at hsum
    have hs13_lt : (s13 : ℝ) < 1 := by dsimp only [p] at hlt; linarith
    have hs13_nat : s13 = 0 := by
      have h1 : s13 < 1 := by exact_mod_cast hs13_lt
      omega
    rw [hs13_nat] at hsum; dsimp only [p]; norm_num at hsum; linarith
  have hextra2 : ∀ q ∈ ([(2, 1), (13, 0), (14, 0)] : List (ℕ × ℕ)),
      layerAvg (fun x => boolToReal (f x)) q.1 = (q.2 : ℝ) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simpa using hp2
    · simpa using hp13
    · simpa using hp14
  -- Steps 2A & 2B: 223 < S_3 < 225 => S_3 = 224 => p 3 = 8/13
  obtain ⟨s3, hs3⟩ := realLayerSum_eq_natCast f 3
  have hc3 : Nat.choose 14 3 = 364 := by rw [← fastChoose_eq]; decide
  have hsum3 := realLayerSum_eq_choose_mul_layerAvg f (k := 3) (by omega)
  rw [hs3, hc3] at hsum3
  norm_num at hsum3
  have hs3_ge : 224 ≤ s3 := by
    have hcert := layerAvg_bound_of_bino_cert_sliced f hf hf0 hf1 [(2, 1), (13, 0), (14, 0)] hextra2
      faStep2aCert 3 1 faStep2aScale faStep2aLb faStep2aCert_u_ok faStep2aCert_c_ok
    have hsc : (0 : ℝ) < (faStep2aScale : ℝ) := by exact_mod_cast faStep2aScale_pos
    have hstr : (223 : ℝ) * (faStep2aScale : ℝ) < 364 * (faStep2aLb : ℝ) := by
      exact_mod_cast faStep2aLb_strict
    have hgt : (223 : ℝ) < (s3 : ℝ) := by push_cast at hcert; nlinarith
    have h1 : 223 < s3 := by exact_mod_cast hgt
    omega
  have hs3_le : s3 ≤ 224 := by
    have hcert := layerAvg_bound_of_bino_cert_sliced f hf hf0 hf1 [(2, 1), (13, 0), (14, 0)] hextra2
      faStep2bCert 3 (-1) faStep2bScale faStep2bLb faStep2bCert_u_ok faStep2bCert_c_ok
    have hsc : (0 : ℝ) < (faStep2bScale : ℝ) := by exact_mod_cast faStep2bScale_pos
    have hstr : -(225 : ℝ) * (faStep2bScale : ℝ) < 364 * (faStep2bLb : ℝ) := by
      have hR : ((-225 : ℤ) * (faStep2bScale : ℤ) : ℝ) < ((364 : ℤ) * faStep2bLb : ℝ) := by
        exact_mod_cast faStep2bLb_strict
      push_cast at hR; linarith
    have hlt : (s3 : ℝ) < 225 := by push_cast at hcert; nlinarith
    have h1 : s3 < 225 := by exact_mod_cast hlt
    omega
  have hp3 : p 3 = 8 / 13 := by
    have hs3_eq : s3 = 224 := by omega
    rw [hs3_eq] at hsum3; dsimp only [p]; norm_num at hsum3; linarith
  exact ⟨hp2, hp3, hp13, hp14⟩

private lemma fa_profile_from_antipode_false (f : BooleanFun 14) (hf : polyDegree f ≤ 5)
    (hf0 : f (zeroVec 14) = false) (hf1 : ∀ i : Fin 14, f (basisVec i) = true)
    (hf14 : f (fun _ => true) = false) :
    ∀ k ≤ 14, realLayerSum (fun x => boolToReal (f x)) k = (faSProfile k : ℝ) := by
  set p : ℕ → ℝ := fun k => layerAvg (fun x => boolToReal (f x)) k
  have hp0 : p 0 = 0 := layerAvg_bool_zero hf0
  have hp1 : p 1 = 1 := layerAvg_bool_one (by omega) hf1
  obtain ⟨hp2, hp3, hp13, hp14⟩ := fa_step12_bounds f hf hf0 hf1 hf14
  change p 2 = 1 at hp2
  change p 3 = 8 / 13 at hp3
  change p 13 = 0 at hp13
  change p 14 = 0 at hp14
  -- Solve the 9 sixth-difference equations uniquely!
  have hd0 := deg5_diff6_dim14 f hf 0 (by omega)
  have hd1 := deg5_diff6_dim14 f hf 1 (by omega)
  have hd2 := deg5_diff6_dim14 f hf 2 (by omega)
  have hd3 := deg5_diff6_dim14 f hf 3 (by omega)
  have hd4 := deg5_diff6_dim14 f hf 4 (by omega)
  have hd5 := deg5_diff6_dim14 f hf 5 (by omega)
  have hd6 := deg5_diff6_dim14 f hf 6 (by omega)
  have hd7 := deg5_diff6_dim14 f hf 7 (by omega)
  have hd8 := deg5_diff6_dim14 f hf 8 (by omega)
  change p 0 - 6 * p 1 + 15 * p 2 - 20 * p 3 + 15 * p 4 - 6 * p 5 + p 6 = 0 at hd0
  change p 1 - 6 * p 2 + 15 * p 3 - 20 * p 4 + 15 * p 5 - 6 * p 6 + p 7 = 0 at hd1
  change p 2 - 6 * p 3 + 15 * p 4 - 20 * p 5 + 15 * p 6 - 6 * p 7 + p 8 = 0 at hd2
  change p 3 - 6 * p 4 + 15 * p 5 - 20 * p 6 + 15 * p 7 - 6 * p 8 + p 9 = 0 at hd3
  change p 4 - 6 * p 5 + 15 * p 6 - 20 * p 7 + 15 * p 8 - 6 * p 9 + p 10 = 0 at hd4
  change p 5 - 6 * p 6 + 15 * p 7 - 20 * p 8 + 15 * p 9 - 6 * p 10 + p 11 = 0 at hd5
  change p 6 - 6 * p 7 + 15 * p 8 - 20 * p 9 + 15 * p 10 - 6 * p 11 + p 12 = 0 at hd6
  change p 7 - 6 * p 8 + 15 * p 9 - 20 * p 10 + 15 * p 11 - 6 * p 12 + p 13 = 0 at hd7
  change p 8 - 6 * p 9 + 15 * p 10 - 20 * p 11 + 15 * p 12 - 6 * p 13 + p 14 = 0 at hd8
  have hp4 : p 4 = 3 / 13 := by
    linarith only [hp0, hp1, hp2, hp3, hp13, hp14, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]
  have hp5 : p 5 = 6 / 143 := by
    linarith only [hp0, hp1, hp2, hp3, hp4, hp13, hp14, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]
  have hp6 : p 6 = 14 / 143 := by linarith only [hp0, hp1, hp2, hp3, hp4, hp5, hd0]
  have hp7 : p 7 = 49 / 143 := by linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hd1]
  have hp8 : p 8 = 94 / 143 := by linarith only [hp2, hp3, hp4, hp5, hp6, hp7, hd2]
  have hp9 : p 9 = 129 / 143 := by linarith only [hp3, hp4, hp5, hp6, hp7, hp8, hd3]
  have hp10 : p 10 = 137 / 143 := by linarith only [hp4, hp5, hp6, hp7, hp8, hp9, hd4]
  have hp11 : p 11 = 10 / 13 := by linarith only [hp5, hp6, hp7, hp8, hp9, hp10, hd5]
  have hp12 : p 12 = 5 / 13 := by linarith only [hp6, hp7, hp8, hp9, hp10, hp11, hd6]
  have hfromAvg : ∀ (k : ℕ), k ≤ 14 →
      (Nat.choose 14 k : ℝ) * p k = (faSProfile k : ℝ) →
      realLayerSum (fun x => boolToReal (f x)) k = (faSProfile k : ℝ) := by
    intro k hk hmul
    rw [realLayerSum_eq_choose_mul_layerAvg f hk]; exact hmul
  have c2 : Nat.choose 14 2 = 91 := by rw [← fastChoose_eq]; decide
  have c3 : Nat.choose 14 3 = 364 := by rw [← fastChoose_eq]; decide
  have c4 : Nat.choose 14 4 = 1001 := by rw [← fastChoose_eq]; decide
  have c5 : Nat.choose 14 5 = 2002 := by rw [← fastChoose_eq]; decide
  have c6 : Nat.choose 14 6 = 3003 := by rw [← fastChoose_eq]; decide
  have c7 : Nat.choose 14 7 = 3432 := by rw [← fastChoose_eq]; decide
  have c8 : Nat.choose 14 8 = 3003 := by rw [← fastChoose_eq]; decide
  have c9 : Nat.choose 14 9 = 2002 := by rw [← fastChoose_eq]; decide
  have c10 : Nat.choose 14 10 = 1001 := by rw [← fastChoose_eq]; decide
  have c11 : Nat.choose 14 11 = 364 := by rw [← fastChoose_eq]; decide
  have c12 : Nat.choose 14 12 = 91 := by rw [← fastChoose_eq]; decide
  intro k hk
  match k with
  | 0 => exact hfromAvg 0 (by omega) (by rw [hp0]; norm_num [faSProfile])
  | 1 => exact hfromAvg 1 (by omega) (by rw [hp1]; norm_num [faSProfile])
  | 2 => exact hfromAvg 2 (by omega) (by rw [hp2, c2]; norm_num [faSProfile])
  | 3 => exact hfromAvg 3 (by omega) (by rw [hp3, c3]; norm_num [faSProfile])
  | 4 => exact hfromAvg 4 (by omega) (by rw [hp4, c4]; norm_num [faSProfile])
  | 5 => exact hfromAvg 5 (by omega) (by rw [hp5, c5]; norm_num [faSProfile])
  | 6 => exact hfromAvg 6 (by omega) (by rw [hp6, c6]; norm_num [faSProfile])
  | 7 => exact hfromAvg 7 (by omega) (by rw [hp7, c7]; norm_num [faSProfile])
  | 8 => exact hfromAvg 8 (by omega) (by rw [hp8, c8]; norm_num [faSProfile])
  | 9 => exact hfromAvg 9 (by omega) (by rw [hp9, c9]; norm_num [faSProfile])
  | 10 => exact hfromAvg 10 (by omega) (by rw [hp10, c10]; norm_num [faSProfile])
  | 11 => exact hfromAvg 11 (by omega) (by rw [hp11, c11]; norm_num [faSProfile])
  | 12 => exact hfromAvg 12 (by omega) (by rw [hp12, c12]; norm_num [faSProfile])
  | 13 => exact hfromAvg 13 (by omega) (by rw [hp13]; norm_num [faSProfile])
  | 14 => exact hfromAvg 14 (by omega) (by rw [hp14]; norm_num [faSProfile])
  | _ + 15 => omega

/-! ### Part 4: Link-Graph Extraction from `{7, 8}` Pair-Rigidity and Quad-Rigidity -/

private lemma exists_trifree_2k2free_13_deg45_of_rigidity (f : BooleanFun 14)
    (hpair : ∀ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)),
      pairDeg3 f P = 7 ∨ pairDeg3 f P = 8)
    (hquad : ∀ Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)),
      quadDeg3 f Q = 2 + 2 * boolToReal (f (indicator Q))) :
    ∃ adj : Fin 13 → Fin 13 → Bool,
      (∀ u, adj u u = false) ∧
      (∀ u v, adj u v = adj v u) ∧
      (∀ u, 4 ≤ ForcedAntipodeGraph.countFin 13 (fun w => adj u w)) ∧
      (∀ u, ForcedAntipodeGraph.countFin 13 (fun w => adj u w) ≤ 5) ∧
      (∀ u v w, adj u v = true → adj v w = true → adj u w = false) ∧
      (∀ a b c d, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        adj a b = true → adj c d = true →
        adj a c = true ∨ adj a d = true ∨ adj b c = true ∨ adj b d = true) := by
  let c0 : Fin 14 := Fin.last 13
  let adj : Fin 13 → Fin 13 → Bool := fun u v =>
    decide (u ≠ v) && !f (indicator ({u.castSucc, v.castSucc, c0} : Finset (Fin 14)))
  have hc0_ne : ∀ u : Fin 13, u.castSucc ≠ c0 := fun u => Fin.castSucc_ne_last u
  have hcast_inj : ∀ u v : Fin 13, u.castSucc = v.castSucc → u = v :=
    fun _ _ h => Fin.castSucc_injective 13 h
  have hadj_iff : ∀ u v : Fin 13, adj u v = true ↔
      u ≠ v ∧ f (indicator ({u.castSucc, v.castSucc, c0} : Finset (Fin 14))) = false := by
    intro u v
    simp only [adj, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  have hirrefl : ∀ u : Fin 13, adj u u = false := by intro u; simp [adj]
  have hsymm : ∀ u v : Fin 13, adj u v = adj v u := by
    intro u v
    have hset : ({u.castSucc, v.castSucc, c0} : Finset (Fin 14)) = {v.castSucc, u.castSucc, c0} :=
      Finset.insert_comm u.castSucc v.castSucc {c0}
    by_cases huv : u = v
    · subst huv; rfl
    · have hvu : v ≠ u := Ne.symm huv
      simp [adj, huv, hvu, hset]
  have hdeg_bounds : ∀ u : Fin 13,
      4 ≤ ForcedAntipodeGraph.countFin 13 (fun w => adj u w) ∧
      ForcedAntipodeGraph.countFin 13 (fun w => adj u w) ≤ 5 := by
    intro u
    let P : Finset (Fin 14) := {u.castSucc, c0}
    have hPmem : P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 14)) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (hc0_ne u)⟩
    have hsum_eq : pairDeg3 f P =
        ∑ w ∈ (Finset.univ : Finset (Fin 13)).erase u,
          boolToReal (f (indicator ({u.castSucc, w.castSucc, c0} : Finset (Fin 14)))) := by
      unfold pairDeg3
      symm
      apply Finset.sum_nbij (fun w => indicator ({u.castSucc, w.castSucc, c0} : Finset (Fin 14)))
      · intro w hw
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        rw [Finset.mem_filter, mem_hammingLayer_iff]
        refine ⟨?_, ?_⟩
        · rw [supportOf_indicator]
          have h1 : u.castSucc ≠ w.castSucc := fun h => hwu (hcast_inj u w h).symm
          simp [h1, hc0_ne u, hc0_ne w]
        · rw [supportOf_indicator]
          intro k hk
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
          rcases hk with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
      · intro w₁ hw₁ w₂ _ hEq
        have hw₁u : w₁ ≠ u := (Finset.mem_erase.mp hw₁).1
        have hs := congrArg supportOf hEq
        simp only [supportOf_indicator] at hs
        have hmem : w₁.castSucc ∈ ({u.castSucc, w₂.castSucc, c0} : Finset (Fin 14)) := by
          rw [← hs]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact absurd (hcast_inj w₁ u h) hw₁u
        · exact hcast_inj w₁ w₂ h
        · exact absurd h (hc0_ne w₁)
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, mem_hammingLayer_iff] at hx
        obtain ⟨hx3, hPsub⟩ := hx
        have hPcard : P.card = 2 := by simp [P, hc0_ne u]
        have hsdiff : (supportOf x \ P).card = 1 := by
          rw [Finset.card_sdiff_of_subset hPsub, hx3, hPcard]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff
        have hz_mem : z ∈ supportOf x \ P := by rw [hz]; exact Finset.mem_singleton_self z
        obtain ⟨hzx, hz_notP⟩ := Finset.mem_sdiff.mp hz_mem
        have hzc0 : z ≠ c0 := fun h => hz_notP (by simp [P, h])
        have hzu : z ≠ u.castSucc := fun h => hz_notP (by simp [P, h])
        have hzlt : z.val < 13 := by
          have : z.val < 14 := z.isLt
          have hne : z.val ≠ 13 := fun h => hzc0 (Fin.ext h)
          omega
        let w : Fin 13 := ⟨z.val, hzlt⟩
        have hw_cast : w.castSucc = z := Fin.ext rfl
        have hwu : w ≠ u := fun h => hzu (by rw [← hw_cast, h])
        refine ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩), ?_⟩
        have hsupp : supportOf x = {u.castSucc, w.castSucc, c0} := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hkx
            by_cases hkP : k ∈ P
            · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hkP
              rcases hkP with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
            · right; left
              have : k ∈ supportOf x \ P := Finset.mem_sdiff.mpr ⟨hkx, hkP⟩
              rw [hz, Finset.mem_singleton] at this; rw [hw_cast, this]
          · rintro (rfl | rfl | rfl)
            · exact hPsub (by simp [P])
            · rw [hw_cast]; exact hzx
            · exact hPsub (by simp [P])
        dsimp only
        rw [← hsupp, indicator_supportOf]
      · intro _ _; rfl
    have hcard_erase : ((Finset.univ : Finset (Fin 13)).erase u).card = 12 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hcount_real :
        (((Finset.univ : Finset (Fin 13)).filter (fun w => adj u w = true)).card : ℝ) +
          pairDeg3 f P = 12 := by
      rw [hsum_eq]
      have hfilt_eq : (Finset.univ : Finset (Fin 13)).filter (fun w => adj u w = true) =
          ((Finset.univ : Finset (Fin 13)).erase u).filter
            (fun w => f (indicator ({u.castSucc, w.castSucc, c0} : Finset (Fin 14))) = false) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, hadj_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩⟩
      rw [hfilt_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp only [Nat.cast_one]
      rw [← Finset.sum_add_distrib]
      calc ∑ w ∈ (Finset.univ : Finset (Fin 13)).erase u,
            ((if f (indicator ({u.castSucc, w.castSucc, c0} : Finset (Fin 14))) = false then (1 : ℝ) else 0) +
              boolToReal (f (indicator ({u.castSucc, w.castSucc, c0} : Finset (Fin 14)))))
          = ∑ _w ∈ (Finset.univ : Finset (Fin 13)).erase u, (1 : ℝ) := by
            apply Finset.sum_congr rfl; intro w _
            cases f (indicator ({u.castSucc, w.castSucc, c0} : Finset (Fin 14))) <;>
              norm_num [boolToReal]
        _ = 12 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]; norm_num
    rw [countFin_eq_finset_card 13 (fun w => adj u w)]
    rcases hpair P hPmem with h7 | h8
    · rw [h7] at hcount_real
      have hc5 : (((Finset.univ : Finset (Fin 13)).filter (fun w => adj u w = true)).card : ℝ) = 5 := by
        linarith
      have hnat : ((Finset.univ : Finset (Fin 13)).filter (fun w => adj u w = true)).card = 5 := by
        exact_mod_cast hc5
      omega
    · rw [h8] at hcount_real
      have hc4 : (((Finset.univ : Finset (Fin 13)).filter (fun w => adj u w = true)).card : ℝ) = 4 := by
        linarith
      have hnat : ((Finset.univ : Finset (Fin 13)).filter (fun w => adj u w = true)).card = 4 := by
        exact_mod_cast hc4
      omega
  have htrifree : ∀ u v w : Fin 13, adj u v = true → adj v w = true → adj u w = false := by
    intro u v w huv hvw
    by_contra hne
    have huw : adj u w = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨huv_ne, hfuv⟩ := (hadj_iff u v).mp huv
    obtain ⟨hvw_ne, hfvw⟩ := (hadj_iff v w).mp hvw
    obtain ⟨huw_ne, hfuw⟩ := (hadj_iff u w).mp huw
    have hab : u.castSucc ≠ v.castSucc := fun h => huv_ne (hcast_inj u v h)
    have hac : u.castSucc ≠ w.castSucc := fun h => huw_ne (hcast_inj u w h)
    have hbc : v.castSucc ≠ w.castSucc := fun h => hvw_ne (hcast_inj v w h)
    let Q : Finset (Fin 14) := {u.castSucc, v.castSucc, w.castSucc, c0}
    have hQmem : Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, card_four_finset hab hac (hc0_ne u) hbc (hc0_ne v) (hc0_ne w)⟩
    have hrig := hquad Q hQmem
    have hsum4 := quadDeg3_eq_sum_four f hab hac (hc0_ne u) hbc (hc0_ne v) (hc0_ne w)
    change quadDeg3 f Q = _ at hsum4
    rw [hfuv, hfuw, hfvw] at hsum4
    have hle1 : quadDeg3 f Q ≤ 1 := by
      rw [hsum4]
      cases f (indicator ({u.castSucc, v.castSucc, w.castSucc} : Finset (Fin 14))) <;>
        norm_num [boolToReal]
    have hge2 : 2 ≤ quadDeg3 f Q := by
      rw [hrig]
      cases f (indicator Q) <;> norm_num [boolToReal]
    linarith
  have htriple_zero : ∀ x y z : Fin 13,
      x ≠ z → y ≠ z → adj x y = true → adj x z = false → adj y z = false →
      f (indicator ({x.castSucc, y.castSucc, z.castSucc} : Finset (Fin 14))) = false := by
    intro x y z hxz hyz hxy hxz_f hyz_f
    obtain ⟨hxy_ne, hfxy⟩ := (hadj_iff x y).mp hxy
    have hfxz : f (indicator ({x.castSucc, z.castSucc, c0} : Finset (Fin 14))) = true := by
      cases h : f (indicator ({x.castSucc, z.castSucc, c0} : Finset (Fin 14)))
      · exfalso; have := (hadj_iff x z).mpr ⟨hxz, h⟩; rw [hxz_f] at this; exact Bool.noConfusion this
      · rfl
    have hfyz : f (indicator ({y.castSucc, z.castSucc, c0} : Finset (Fin 14))) = true := by
      cases h : f (indicator ({y.castSucc, z.castSucc, c0} : Finset (Fin 14)))
      · exfalso; have := (hadj_iff y z).mpr ⟨hyz, h⟩; rw [hyz_f] at this; exact Bool.noConfusion this
      · rfl
    have hab : x.castSucc ≠ y.castSucc := fun h => hxy_ne (hcast_inj x y h)
    have hac : x.castSucc ≠ z.castSucc := fun h => hxz (hcast_inj x z h)
    have hbc : y.castSucc ≠ z.castSucc := fun h => hyz (hcast_inj y z h)
    let Q : Finset (Fin 14) := {x.castSucc, y.castSucc, z.castSucc, c0}
    have hQmem : Q ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, card_four_finset hab hac (hc0_ne x) hbc (hc0_ne y) (hc0_ne z)⟩
    have hrig := hquad Q hQmem
    have hsum4 := quadDeg3_eq_sum_four f hab hac (hc0_ne x) hbc (hc0_ne y) (hc0_ne z)
    change quadDeg3 f Q = _ at hsum4
    rw [hfxy, hfxz, hfyz] at hsum4
    cases hval : f (indicator ({x.castSucc, y.castSucc, z.castSucc} : Finset (Fin 14)))
    · rfl
    · exfalso
      rw [hval] at hsum4
      cases hfQ : f (indicator Q) <;> rw [hfQ] at hrig <;> norm_num [boolToReal] at hsum4 hrig <;> linarith
  have h2k2free : ∀ a b c d : Fin 13,
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      adj a b = true → adj c d = true →
      adj a c = true ∨ adj a d = true ∨ adj b c = true ∨ adj b d = true := by
    intro a b c d hac had hbc hbd hab hcd
    by_contra hnone
    push Not at hnone
    obtain ⟨hac_f, had_f, hbc_f, hbd_f⟩ := hnone
    have hac_b : adj a c = false := Bool.eq_false_iff.mpr hac_f
    have had_b : adj a d = false := Bool.eq_false_iff.mpr had_f
    have hbc_b : adj b c = false := Bool.eq_false_iff.mpr hbc_f
    have hbd_b : adj b d = false := Bool.eq_false_iff.mpr hbd_f
    have hca_b : adj c a = false := by rw [hsymm]; exact hac_b
    have hda_b : adj d a = false := by rw [hsymm]; exact had_b
    have hcb_b : adj c b = false := by rw [hsymm]; exact hbc_b
    have hdb_b : adj d b = false := by rw [hsymm]; exact hbd_b
    have hab_ne : a ≠ b := ((hadj_iff a b).mp hab).1
    have hcd_ne : c ≠ d := ((hadj_iff c d).mp hcd).1
    have hf_abc := htriple_zero a b c hac hbc hab hac_b hbc_b
    have hf_abd := htriple_zero a b d had hbd hab had_b hbd_b
    have hf_cda := htriple_zero c d a hac.symm had.symm hcd hca_b hda_b
    have hf_cdb := htriple_zero c d b hbc.symm hbd.symm hcd hcb_b hdb_b
    have hset_acd : ({c.castSucc, d.castSucc, a.castSucc} : Finset (Fin 14)) =
        {a.castSucc, c.castSucc, d.castSucc} := by
      rw [Finset.pair_comm d.castSucc a.castSucc, Finset.insert_comm c.castSucc a.castSucc]
    have hset_bcd : ({c.castSucc, d.castSucc, b.castSucc} : Finset (Fin 14)) =
        {b.castSucc, c.castSucc, d.castSucc} := by
      rw [Finset.pair_comm d.castSucc b.castSucc, Finset.insert_comm c.castSucc b.castSucc]
    rw [hset_acd] at hf_cda
    rw [hset_bcd] at hf_cdb
    have h12 : a.castSucc ≠ b.castSucc := fun h => hab_ne (hcast_inj a b h)
    have h13 : a.castSucc ≠ c.castSucc := fun h => hac (hcast_inj a c h)
    have h14 : a.castSucc ≠ d.castSucc := fun h => had (hcast_inj a d h)
    have h23 : b.castSucc ≠ c.castSucc := fun h => hbc (hcast_inj b c h)
    have h24 : b.castSucc ≠ d.castSucc := fun h => hbd (hcast_inj b d h)
    have h34 : c.castSucc ≠ d.castSucc := fun h => hcd_ne (hcast_inj c d h)
    let Q5 : Finset (Fin 14) := {a.castSucc, b.castSucc, c.castSucc, d.castSucc}
    have hQ5mem : Q5 ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 14)) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, card_four_finset h12 h13 h14 h23 h24 h34⟩
    have hrig := hquad Q5 hQ5mem
    have hsum4 := quadDeg3_eq_sum_four f h12 h13 h14 h23 h24 h34
    change quadDeg3 f Q5 = _ at hsum4
    rw [hf_abc, hf_abd, hf_cda, hf_cdb] at hsum4
    cases hfQ5 : f (indicator Q5) <;> rw [hfQ5] at hrig <;> norm_num [boolToReal] at hsum4 hrig <;> linarith
  exact ⟨adj, hirrefl, hsymm, fun u => (hdeg_bounds u).1, fun u => (hdeg_bounds u).2, htrifree, h2k2free⟩

/-! ### Part 5: Complete End-to-End Forced Antipode Theorem -/

private lemma int_prod_78_nonneg (m : ℤ) : (0 : ℤ) ≤ (m - 7) * (m - 8) := by
  by_cases h7 : m ≤ 7
  · nlinarith
  · have h8 : 8 ≤ m := by omega
    nlinarith

private lemma int_prod_78_eq_zero_iff (m : ℤ) : (m - 7) * (m - 8) = 0 ↔ m = 7 ∨ m = 8 := by
  constructor
  · intro h; rcases mul_eq_zero.mp h with h1 | h2 <;> omega
  · rintro (rfl | rfl) <;> norm_num

/-- Complete end-to-end kernel-verified proof of the Forced Antipode Theorem for `(14, 5)`. -/
theorem forced_antipode_deg5_dim14_proof
    (f : BooleanFun 14) (hf : polyDegree f ≤ 5)
    (hf0 : f (fun _ => false) = false)
    (hf1 : ∀ i : Fin 14, f (fun j => decide (j = i)) = true) :
    f (fun _ => true) = true := by
  by_contra hne
  have hf14 : f (fun _ => true) = false := Bool.eq_false_iff.mpr hne
  have hf0' : f (zeroVec 14) = false := hf0
  have hf1' : ∀ i : Fin 14, f (basisVec i) = true := by
    intro i; rw [basisVec_eq_decide]; exact hf1 i
  have hS := fa_profile_from_antipode_false f hf hf0' hf1' hf14
  have hS3 : realLayerSum (fun x => boolToReal (f x)) 3 = 224 := by
    simpa [faSProfile] using hS 3 (by omega)
  have hS4 : realLayerSum (fun x => boolToReal (f x)) 4 = 231 := by
    simpa [faSProfile] using hS 4 (by omega)
  -- Step 3: Exact integer PSD + Binomial bound on `m(3,4,3) - m(3,3,2)`
  have hpsd := targetM_bound_of_psd_bino_sliced f hf faSProfile hS
    faStep3Cert faStep3TargetM faStep3Scale faStep3Lb faStep3Cert_hdr_ok faStep3Cert_slices_ok
  simp only [faStep3TargetM, evalTargetM, Int.cast_one, one_mul, Int.cast_neg, neg_mul, add_zero] at hpsd
  have hsc : (0 : ℝ) < (faStep3Scale : ℝ) := by exact_mod_cast faStep3Scale_pos
  have hstr : (-6161 : ℝ) * (faStep3Scale : ℝ) < 48048 * (faStep3Lb : ℝ) := by
    have hR : ((-6161 : ℤ) * (faStep3Scale : ℤ) : ℝ) < ((48048 : ℤ) * faStep3Lb : ℝ) := by
      exact_mod_cast faStep3Lb_strict
    push_cast at hR; linarith
  have hbound : 48048 * (pairCorr f 3 3 2 - pairCorr f 3 4 3) < 6161 := by
    nlinarith
  -- Compute the two integer-valued SOS sums via `RigidityMoments`
  set Pairs := Finset.powersetCard 2 (Finset.univ : Finset (Fin 14))
  set Quads := Finset.powersetCard 4 (Finset.univ : Finset (Fin 14))
  have hcardP : Pairs.card = 91 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hcardQ : Quads.card = 1001 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hpc332 : pairCount 14 3 3 2 = 12012 := by decide
  have hpc343 : pairCount 14 3 4 3 = 4004 := by decide
  have hpair_eq : ∑ P ∈ Pairs, (pairDeg3 f P - 7) * (pairDeg3 f P - 8) =
      12012 * pairCorr f 3 3 2 - 4312 := by
    have hm1 := sum_pairDeg3 f
    have hm2 := sum_pairDeg3_sq (n := 14) (by omega) f
    rw [hS3] at hm1 hm2; rw [hpc332] at hm2
    calc ∑ P ∈ Pairs, (pairDeg3 f P - 7) * (pairDeg3 f P - 8)
        = ∑ P ∈ Pairs, ((pairDeg3 f P) ^ 2 - 15 * pairDeg3 f P + 56) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ P ∈ Pairs, (pairDeg3 f P) ^ 2) - 15 * (∑ P ∈ Pairs, pairDeg3 f P) +
            ∑ _P ∈ Pairs, (56 : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 12012 * pairCorr f 3 3 2 - 4312 := by
          rw [hm2, hm1, Finset.sum_const, nsmul_eq_mul, hcardP]; norm_num; ring
  have hquad_eq : ∑ Q ∈ Quads, (2 * boolToReal (f (indicator Q)) - quadDeg3 f Q + 2) ^ 2 =
      12012 * pairCorr f 3 3 2 - 16016 * pairCorr f 3 4 3 - 616 := by
    have hmf := sum_quad_f f
    have hmf2 : ∑ Q ∈ Quads, (boolToReal (f (indicator Q))) ^ 2 = 231 := by
      calc ∑ Q ∈ Quads, (boolToReal (f (indicator Q))) ^ 2
          = ∑ Q ∈ Quads, boolToReal (f (indicator Q)) :=
            Finset.sum_congr rfl (fun Q _ => by cases f (indicator Q) <;> norm_num [boolToReal])
        _ = 231 := by rw [hmf, hS4]
    have hmt := sum_quadDeg3 f
    have hmft := sum_quad_f_mul_quadDeg3 (n := 14) (by omega) f
    have hmt2 := sum_quadDeg3_sq (n := 14) (by omega) f
    rw [hS4] at hmf; rw [hS3] at hmt hmt2; rw [hpc343] at hmft; rw [hpc332] at hmt2
    calc ∑ Q ∈ Quads, (2 * boolToReal (f (indicator Q)) - quadDeg3 f Q + 2) ^ 2
        = ∑ Q ∈ Quads, (4 * (boolToReal (f (indicator Q))) ^ 2 + (quadDeg3 f Q) ^ 2 + 4 -
            4 * (boolToReal (f (indicator Q)) * quadDeg3 f Q) +
            8 * boolToReal (f (indicator Q)) - 4 * quadDeg3 f Q) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 4 * (∑ Q ∈ Quads, (boolToReal (f (indicator Q))) ^ 2) +
            (∑ Q ∈ Quads, (quadDeg3 f Q) ^ 2) + (∑ _Q ∈ Quads, (4 : ℝ)) -
            4 * (∑ Q ∈ Quads, boolToReal (f (indicator Q)) * quadDeg3 f Q) +
            8 * (∑ Q ∈ Quads, boolToReal (f (indicator Q))) -
            4 * (∑ Q ∈ Quads, quadDeg3 f Q) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 12012 * pairCorr f 3 3 2 - 16016 * pairCorr f 3 4 3 - 616 := by
          rw [hmf2, hmt2, Finset.sum_const, nsmul_eq_mul, hcardQ, hmft, hmf, hmt]
          norm_num; ring
  have hlt1 : (∑ P ∈ Pairs, (pairDeg3 f P - 7) * (pairDeg3 f P - 8)) +
      3 * (∑ Q ∈ Quads, (2 * boolToReal (f (indicator Q)) - quadDeg3 f Q + 2) ^ 2) < 1 := by
    linarith
  -- Cast both sums to non-negative integers so `< 1` forces every summand to vanish!
  let dInt : Finset (Fin 14) → ℤ := fun P =>
    (((hammingLayer 14 3).filter (fun x => P ⊆ supportOf x ∧ f x = true)).card : ℤ)
  have hdInt_eq : ∀ P : Finset (Fin 14), pairDeg3 f P = (dInt P : ℝ) := by
    intro P
    unfold pairDeg3 dInt
    have hfilt : (hammingLayer 14 3).filter (fun x => P ⊆ supportOf x ∧ f x = true) =
        ((hammingLayer 14 3).filter (fun x => P ⊆ supportOf x)).filter (fun x => f x = true) := by
      ext x; simp [Finset.mem_filter, and_assoc]
    rw [hfilt, Finset.card_filter, Nat.cast_sum, Int.cast_sum]
    apply Finset.sum_congr rfl; intro x _
    cases f x <;> simp [boolToReal]
  let qInt : Finset (Fin 14) → ℤ := fun Q =>
    (((hammingLayer 14 3).filter (fun x => supportOf x ⊆ Q ∧ f x = true)).card : ℤ)
  have hqInt_eq : ∀ Q : Finset (Fin 14), quadDeg3 f Q = (qInt Q : ℝ) := by
    intro Q
    unfold quadDeg3 qInt
    have hfilt : (hammingLayer 14 3).filter (fun x => supportOf x ⊆ Q ∧ f x = true) =
        ((hammingLayer 14 3).filter (fun x => supportOf x ⊆ Q)).filter (fun x => f x = true) := by
      ext x; simp [Finset.mem_filter, and_assoc]
    rw [hfilt, Finset.card_filter, Nat.cast_sum, Int.cast_sum]
    apply Finset.sum_congr rfl; intro x _
    cases f x <;> simp [boolToReal]
  let fInt : Finset (Fin 14) → ℤ := fun Q => if f (indicator Q) then 1 else 0
  have hfInt_eq : ∀ Q : Finset (Fin 14), boolToReal (f (indicator Q)) = (fInt Q : ℝ) := by
    intro Q; cases h : f (indicator Q) <;> simp [fInt, boolToReal, h]
  let S_P : ℤ := ∑ P ∈ Pairs, (dInt P - 7) * (dInt P - 8)
  let S_Q : ℤ := ∑ Q ∈ Quads, (2 * fInt Q - qInt Q + 2) ^ 2
  have hSP_cast : ∑ P ∈ Pairs, (pairDeg3 f P - 7) * (pairDeg3 f P - 8) = (S_P : ℝ) := by
    simp only [S_P, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
    apply Finset.sum_congr rfl; intro P _; rw [hdInt_eq P]
  have hSQ_cast : ∑ Q ∈ Quads, (2 * boolToReal (f (indicator Q)) - quadDeg3 f Q + 2) ^ 2 = (S_Q : ℝ) := by
    simp only [S_Q, Int.cast_sum, Int.cast_pow, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    apply Finset.sum_congr rfl; intro Q _; rw [hfInt_eq Q, hqInt_eq Q]
  have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg (fun P _ => int_prod_78_nonneg (dInt P))
  have hSQ_nn : 0 ≤ S_Q := Finset.sum_nonneg (fun Q _ => sq_nonneg _)
  have hlt1_Z : S_P + 3 * S_Q < 1 := by
    have hR : ((S_P + 3 * S_Q : ℤ) : ℝ) < (1 : ℤ) := by
      push_cast; rw [← hSP_cast, ← hSQ_cast]; exact hlt1
    exact_mod_cast hR
  have hSP_zero : S_P = 0 := by omega
  have hSQ_zero : S_Q = 0 := by omega
  have hpair_rigid : ∀ P ∈ Pairs, pairDeg3 f P = 7 ∨ pairDeg3 f P = 8 := by
    intro P hP
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun P' _ => int_prod_78_nonneg (dInt P'))).mp hSP_zero P hP
    rw [hdInt_eq P]
    rcases (int_prod_78_eq_zero_iff (dInt P)).mp h0 with h7 | h8
    · left; rw [h7]; norm_num
    · right; rw [h8]; norm_num
  have hquad_rigid : ∀ Q ∈ Quads, quadDeg3 f Q = 2 + 2 * boolToReal (f (indicator Q)) := by
    intro Q hQ
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun Q' _ => sq_nonneg (2 * fInt Q' - qInt Q' + 2))).mp hSQ_zero Q hQ
    have hz : 2 * fInt Q - qInt Q + 2 = 0 := sq_eq_zero_iff.mp h0
    have hq_eq : qInt Q = 2 + 2 * fInt Q := by omega
    rw [hqInt_eq Q, hfInt_eq Q, hq_eq]; push_cast; ring
  -- Step 4: Link graph contradicts `no_trifree_2k2free_13_deg45`!
  obtain ⟨adj, hirr, hsym, hlo, hhi, htri, h2k2⟩ :=
    exists_trifree_2k2free_13_deg45_of_rigidity f hpair_rigid hquad_rigid
  exact ForcedAntipodeGraph.no_trifree_2k2free_13_deg45 adj hirr hsym hlo hhi htri h2k2

end DegreeSensitivity
