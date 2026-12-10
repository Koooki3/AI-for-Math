module

public import DegreeSensitivity

public section

/-!
# Proved Solution: Forced Antipode Theorem & Layer-2 Bound for `(n = 14, d = 5)`

Connects both advertised theorems in `Challenge.lean` to their complete, sorry-free,
`native_decide`-free proofs in `DegreeSensitivity.ForcedAntipodeTheorem`.
-/

namespace DegreeSensitivity

theorem layer2_ge_85_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      85 ≤ (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card :=
  layer2_ge_85_deg5_dim14_proof

theorem forced_antipode_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      f (fun _ => true) = true :=
  forced_antipode_deg5_dim14_proof

theorem antipodal_defect_sum_le_two_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      89 + (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card ≤
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card :=
  antipodal_defect_sum_le_two_deg5_dim14_proof

theorem layer2_ge_89_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      89 ≤ (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card :=
  layer2_ge_89_deg5_dim14_proof

theorem self_dual_reduction_of_layer13_le_one_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card ≤ 1 →
      ∃ F : BooleanFun 14,
        polyDegree F ≤ 5 ∧
        F (fun _ => false) = false ∧
        (∀ i : Fin 14, F (fun j => decide (j = i)) = true) ∧
        (∀ x : Fin 14 → Bool, F (fun j => !x j) = !(F x)) :=
  self_dual_reduction_of_layer13_le_one_deg5_dim14_proof

theorem layer2_eq_89_forces_self_dual_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 89 →
      ∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x) :=
  layer2_eq_89_forces_self_dual_deg5_dim14_proof

theorem layer13_le_one_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 13 ∧ f x = true)).card ≤ 1 :=
  layer13_le_one_deg5_dim14_proof

theorem full_self_dual_reduction_deg5_dim14 :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      ∃ F : BooleanFun 14,
        polyDegree F ≤ 5 ∧
        F (fun _ => false) = false ∧
        (∀ i : Fin 14, F (fun j => decide (j = i)) = true) ∧
        (∀ x : Fin 14 → Bool, F (fun j => !x j) = !(F x)) :=
  full_self_dual_reduction_deg5_dim14_proof

theorem recursive_d8_rational_exponent_cert :
    (6 : ℕ) ^ 41 < 3 ^ 67 ∧
    (2 : ℕ) ^ 67 * 200 ^ 41 < 621 ^ 41 ∧
    ((621 : ℚ) / 200) ^ 3 - 9 * ((621 : ℚ) / 200) - 2 < 0 :=
  recursive_d8_rational_exponent_cert_proof

theorem heterogeneous_recurrence_growth :
    ∀ (s : ℕ → ℚ) (c : ℚ), 0 ≤ c →
      c ≤ s 0 →
      c * (621 / 200) ≤ s 1 →
      c * (621 / 200) ^ 2 ≤ s 2 →
      (∀ k, 9 * s (k + 1) + 2 * s k ≤ s (k + 3)) →
      ∀ k, c * (621 / 200) ^ k ≤ s k :=
  heterogeneous_recurrence_growth_proof

theorem weighted_d8_no_2_9_1_poly :
    ∀ (F : BooleanFun 10) (P : MvPolynomial (Fin 10) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 9, 2 * m i.castSucc) + m (Fin.last 9) ≤ 8) →
      (∀ x : Fin 10 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 10, F (fun j => decide (j = i)) = true) →
      False :=
  weighted_d8_no_2_9_1_poly_proof

theorem covering_12_5_2_ge_9 :
    ∀ B : Fin 8 → Finset (Fin 12),
      (∀ b : Fin 8, (B b).card ≤ 5) →
      (∀ x y : Fin 12, x ≠ y → ∃ b : Fin 8, x ∈ B b ∧ y ∈ B b) →
      False :=
  covering_12_5_2_ge_9_proof

theorem s2_eq_90_exists_isolated_clean_pair :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      ∃ i j : Fin 14, i ≠ j ∧
        (∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true) ∧
        (∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true) ∧
        (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 3 →
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = -1024 ∨
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0) ∧
        (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 5 →
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0 ∨
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 1024) :=
  s2_eq_90_exists_isolated_clean_pair_raw

theorem s2_eq_91_exists_low_anomaly_pair :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawPairSlack : Fin 14 → Fin 14 → ℤ := fun i j =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T),
          let z := (∑ x : Fin 14 → Bool,
            (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
          if T.card = 1 then (z - 1) * (z - 2)
          else if T.card = 2 ∨ T.card = 3 then z * (z + 1)
          else if T.card = 4 ∨ T.card = 5 then z * (z - 1)
          else 0
      (∃ i j : Fin 14, i ≠ j ∧ rawPairSlack i j ≤ 2) ∧
      ((∀ i j : Fin 14, i ≠ j → 2 ≤ rawPairSlack i j) →
        42 ≤ ((Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter (fun P =>
          ∀ i ∈ P, ∀ j ∈ P, i ≠ j → rawPairSlack i j = 2)).card) :=
  s2_eq_91_exists_low_anomaly_pair_raw

theorem clean_pair_euler_derivative_identity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ {i j : Fin 14}, i ≠ j →
      (∀ k : Fin 14, k ≠ i → f (fun m => decide (m = i ∨ m = k)) = true) →
      (∀ k : Fin 14, k ≠ j → f (fun m => decide (m = j ∨ m = k)) = true) →
      (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 3 →
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = -1024 ∨
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0) →
      (∀ T : Finset (Fin 14), i ∈ T → j ∈ T → T.card = 5 →
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 0 ∨
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) = 1024) →
      let F : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Fin 14)).powersetCard 3 |>.filter (fun t =>
        i ∉ t ∧ j ∉ t ∧
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ insert i (insert j t), if x a then (-1 : ℤ) else 1)) = 1024)
      let Q : Finset (Fin 14) := Finset.univ.filter (fun k =>
        k ≠ i ∧ k ≠ j ∧
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) *
          (∏ a ∈ ({i, j, k} : Finset (Fin 14)), if x a then (-1 : ℤ) else 1)) = -1024)
      let E : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Fin 14)).powersetCard 2 |>.filter (fun e =>
        ∃ t ∈ F, e ⊆ t)
      let V : Finset (Fin 14) := Finset.univ.filter (fun v => ∃ t ∈ F, v ∈ t)
      (F.card : ℤ) = 8 + Q.card ∧
      (∀ e ∈ E, (F.filter (fun t => e ⊆ t)).card = 2) ∧
      (V.card : ℤ) - E.card + F.card = 2 ∧
      (∀ S : Finset (Fin 14), i ∉ S → j ∉ S →
        let chiS : ℤ := ((V ∩ S).card : ℤ) - ((E.filter (fun e => e ⊆ S)).card : ℤ) +
          ((F.filter (fun t => t ⊆ S)).card : ℤ)
        let hVal : Finset (Fin 14) → ℤ := fun A => if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1
        4 * (hVal S - hVal (insert i S) - hVal (insert j S) + hVal (insert i (insert j S))) = 8 - 8 * chiS ∧
        -1 ≤ chiS ∧ chiS ≤ 3) :=
  clean_pair_euler_derivative_identity_raw

theorem general_heterogeneous_recursive_separation :
    ∀ {m : ℕ} (r : Fin m → ℝ) (α C : ℝ) (S : ℝ → ℝ),
      (∀ i : Fin m, 0 < r i) →
      (∀ i : Fin m, r i < 1) →
      0 < α →
      (∑ i : Fin m, (r i) ^ α) = 1 →
      0 < C →
      (∀ i : Fin m, 1 ≤ r i * C) →
      (∀ B : ℝ, 1 ≤ B → B < C → 1 ≤ S B) →
      (∀ B : ℝ, C ≤ B → ∑ i : Fin m, S (r i * B) ≤ S B) →
      ∀ B : ℝ, 1 ≤ B → (B / C) ^ α ≤ S B :=
  general_heterogeneous_recursive_separation_proof

theorem weighted_d6_no_2_3_1_10_poly :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support,
        (∑ i : Fin 3, 2 * m ⟨i.val, by omega⟩) +
        (∑ j : Fin 10, m ⟨3 + j.val, by omega⟩) ≤ 6) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      False :=
  weighted_d6_no_2_3_1_10_poly_proof

theorem local_parseval_energy_identity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ i : Fin 14,
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let E_i : ℤ := ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T),
        (rawZ T) ^ 2
      let R_i : ℤ := ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T),
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let δ_i : ℤ := ∑ k ∈ Finset.univ.erase i,
        if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0
      E_i = 54 + 8 * δ_i + 6 * rawZ {i} + R_i ∧
      ((Finset.univ.filter (fun x : Fin 14 → Bool =>
        f x ≠ f (fun m => if m = i then !x m else x m))).card : ℤ) = 64 * E_i :=
  local_parseval_energy_identity_raw

theorem universal_weighted_euler_derivative_identity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      ∀ {i j : Fin 14}, i ≠ j →
      f (fun m => decide (m = i ∨ m = j)) = true →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rW : Finset (Fin 14) → ℤ := fun t => rawZ (insert i (insert j t))
      let dEdge : Finset (Fin 14) → ℤ := fun e =>
        ∑ t ∈ ((Finset.univ : Finset (Fin 14)).powersetCard 3).filter (fun t => i ∉ t ∧ j ∉ t ∧ e ⊆ t), rW t
      (∀ e : Finset (Fin 14), e.card = 2 → i ∉ e → j ∉ e → (2 : ℤ) ∣ dEdge e) ∧
      (∀ S : Finset (Fin 14), i ∉ S → j ∉ S →
        let chiR : ℤ :=
          (∑ k ∈ S, ((if f (fun m => decide (m = i ∨ m = j ∨ m = k)) then (1 : ℤ) else 0) +
                     (if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) +
                     (if f (fun m => decide (m = j ∨ m = k)) = false then (1 : ℤ) else 0))) -
          (∑ e ∈ S.powersetCard 2, dEdge e / 2) +
          (∑ t ∈ S.powersetCard 3, rW t)
        let hVal : Finset (Fin 14) → ℤ := fun A => if f (fun m => decide (m ∈ A)) then (-1 : ℤ) else 1
        4 * (hVal S - hVal (insert i S) - hVal (insert j S) + hVal (insert i (insert j S))) = 8 - 8 * chiR ∧
        -1 ≤ chiR ∧ chiR ≤ 3) :=
  universal_weighted_euler_derivative_identity_raw

end DegreeSensitivity
