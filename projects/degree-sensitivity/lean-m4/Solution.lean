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
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 3 then 2 else 1) * m i) ≤ 6) →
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

theorem constant_weight_affine_subspace_dim_le :
    ∀ {n d k : ℕ} (c : Fin n → Bool) (M : Fin n → Finset (Fin d)),
      let parity : Finset (Fin d) → (Fin d → Bool) → Bool :=
        fun S x => (S.filter (fun j => x j = true)).card % 2 == 1
      Function.Injective (fun x : Fin d → Bool => fun i : Fin n => xor (c i) (parity (M i) x)) →
      (∀ x : Fin d → Bool,
        (Finset.univ.filter (fun i : Fin n => xor (c i) (parity (M i) x) = true)).card = k) →
      d ≤ k :=
  fun c M hinj hwt => constant_weight_affine_subspace_dim_le_proof c M hinj hwt

theorem weighted_self_dualization_general :
    ∀ {n_h n_l D : ℕ} (w_h : Fin n_h → ℕ),
      Odd D → (∀ i : Fin n_h, Even (w_h i)) →
      ∀ (F : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool)
        (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ),
      (∀ m ∈ P.support,
        (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) →
      (∀ (x : Fin n_h → Bool) (y : Fin n_l → Bool),
        MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) P =
          if F x y then 1 else 0) →
      F (fun _ => false) (fun _ => false) = false →
      (∀ i : Fin n_h, F (fun a => decide (a = i)) (fun _ => false) = true) →
      (∀ j : Fin n_l, F (fun _ => false) (fun b => decide (b = j)) = true) →
      ∀ k : Fin n_l, F (fun _ => false) (fun b => decide (b ≠ k)) = false →
      let Ftilde : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool :=
        fun x y => if y k then !(F x (fun b => !y b)) else F x y
      Ftilde (fun _ => false) (fun _ => false) = false ∧
      (∀ i : Fin n_h, Ftilde (fun a => decide (a = i)) (fun _ => false) = true) ∧
      (∀ j : Fin n_l, Ftilde (fun _ => false) (fun b => decide (b = j)) = true) ∧
      (∀ x y, Ftilde x (fun b => !y b) = !(Ftilde x y)) ∧
      ∃ Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ,
        (∀ m ∈ Ptilde.support,
          (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) ∧
        ∀ x y,
          MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) Ptilde =
            if Ftilde x y then 1 else 0 :=
  weighted_self_dualization_general_raw

theorem nae_lifting_forced_endpoints :
    ∀ (F : BooleanFun 12) (P : MvPolynomial (Fin 12) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i) ≤ 5) →
      (∀ x : Fin 12 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 12, F (fun j => decide (j = i)) = true) →
      let f : BooleanFun 14 := fun x =>
        F (Fin.cons (((x 0 || x 1 || x 2) && !(x 0 && x 1 && x 2))) (fun j : Fin 11 => x (Fin.natAdd 3 j)))
      polyDegree f ≤ 5 ∧
      f (fun _ => false) = false ∧
      (∀ j : Fin 14, f (fun m => decide (m = j)) = true) ∧
      (∀ i : Fin 11, F (Fin.cons true (fun j => decide (j = i))) = true) ∧
      F (Fin.cons false (fun _ => true)) = true ∧
      F (Fin.cons true (fun _ => true)) = false ∧
      (∃ k : Fin 11, F (Fin.cons false (fun j => decide (j ≠ k))) = false) :=
  nae_lifting_forced_endpoints_raw

theorem nae_triple_replication_spectral_rigidity :
    ∀ (F : BooleanFun 12) (P : MvPolynomial (Fin 12) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 12, (if i.val = 0 then 2 else 1) * m i) ≤ 5) →
      (∀ x : Fin 12 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 12, F (fun j => decide (j = i)) = true) →
      (∀ (b : Bool) (y : Fin 11 → Bool), F (Fin.cons b (fun j => !y j)) = !(F (Fin.cons b y))) →
      let f : BooleanFun 14 := fun x =>
        F (Fin.cons (((x 0 || x 1 || x 2) && !(x 0 && x 1 && x 2))) (fun j : Fin 11 => x (Fin.natAdd 3 j)))
      let rawZ : Finset (Fin 14) → ℤ := fun S =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ S, if x a then (-1 : ℤ) else 1)) / 1024
      let rawU : Finset (Fin 11) → ℤ := fun T =>
        (∑ y : Fin 11 → Bool,
          ((if F (Fin.cons true y) then (1 : ℤ) else 0) - (if F (Fin.cons false y) then (1 : ℤ) else 0)) *
          (∏ j ∈ T, if y j then (-1 : ℤ) else 1)) / 256
      let S1 : Finset (Finset (Fin 11)) := (Finset.univ : Finset (Finset (Fin 11))).filter (fun T => T.card = 1)
      let S3 : Finset (Finset (Fin 11)) := (Finset.univ : Finset (Finset (Fin 11))).filter (fun T => T.card = 3)
      let E_delta : ℤ := (∑ T ∈ S1, (rawU T) ^ 2) + (∑ T ∈ S3, (rawU T) ^ 2)
      let R_delta : ℤ :=
        (∑ T ∈ S1, rawU T * (rawU T + 1)) +
        (∑ T ∈ S3, rawU T * (rawU T - 1))
      rawZ {0} = 0 ∧ rawZ {1} = 0 ∧ rawZ {2} = 0 ∧
      (∀ T : Finset (Fin 11), T.card = 1 ∨ T.card = 3 →
        rawZ ({0, 1} ∪ T.image (Fin.natAdd 3)) = rawU T ∧
        rawZ ({0, 2} ∪ T.image (Fin.natAdd 3)) = rawU T ∧
        rawZ ({1, 2} ∪ T.image (Fin.natAdd 3)) = rawU T) ∧
      (∑ T ∈ S1, rawU T) = -10 ∧ (∑ T ∈ S3, rawU T) = 18 ∧ E_delta = 28 + R_delta ∧
      let s2 : ℕ := (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card
      90 ≤ s2 ∧
      (s2 = 90 → R_delta ≤ 2 ∧ E_delta ≤ 30) ∧
      (s2 = 91 → R_delta ≤ 6 ∧ E_delta ≤ 34) :=
  nae_triple_replication_spectral_rigidity_raw

theorem weighted_evenization_general :
    ∀ {n_h n_l D : ℕ} (w_h : Fin n_h → ℕ),
      Even D → (∀ i : Fin n_h, Odd (w_h i)) →
      ∀ (F : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool)
        (P : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ),
      (∀ m ∈ P.support,
        (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) →
      (∀ (x : Fin n_h → Bool) (y : Fin n_l → Bool),
        MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) P =
          if F x y then 1 else 0) →
      F (fun _ => false) (fun _ => false) = false →
      (∀ i : Fin n_h, F (fun a => decide (a = i)) (fun _ => false) = true) →
      (∀ j : Fin n_l, F (fun _ => false) (fun b => decide (b = j)) = true) →
      ∀ k : Fin n_l, F (fun _ => true) (fun b => decide (b ≠ k)) = true →
      let Ftilde : (Fin n_h → Bool) → (Fin n_l → Bool) → Bool :=
        fun x y => if y k then F (fun a => !x a) (fun b => !y b) else F x y
      Ftilde (fun _ => false) (fun _ => false) = false ∧
      (∀ i : Fin n_h, Ftilde (fun a => decide (a = i)) (fun _ => false) = true) ∧
      (∀ j : Fin n_l, Ftilde (fun _ => false) (fun b => decide (b = j)) = true) ∧
      (∀ x y, Ftilde (fun a => !x a) (fun b => !y b) = Ftilde x y) ∧
      ∃ Ptilde : MvPolynomial (Fin n_h ⊕ Fin n_l) ℝ,
        (∀ m ∈ Ptilde.support,
          (∑ i : Fin n_h, w_h i * m (Sum.inl i)) + (∑ j : Fin n_l, m (Sum.inr j)) ≤ D) ∧
        ∀ x y,
          MvPolynomial.eval (Sum.elim (fun i => if x i then (1 : ℝ) else 0) (fun j => if y j then (1 : ℝ) else 0)) Ptilde =
            if Ftilde x y then 1 else 0 :=
  weighted_evenization_general_raw

theorem weighted_d6_no_3_1_13_poly :
    ∀ (F : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 14, (if i.val = 0 then 3 else 1) * m i) ≤ 6) →
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 14, F (fun j => decide (j = i)) = true) →
      False :=
  weighted_d6_no_3_1_13_poly_raw

theorem weighted_d12_no_3_6_2_7_poly :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 6 then 3 else 2) * m i) ≤ 12) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      False :=
  weighted_d12_no_3_6_2_7_poly_raw

theorem s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 90 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun i j =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ i ∈ T ∧ j ∈ T), rawCS T
      let Iso : Finset (Fin 14) := Finset.univ.filter (fun i =>
        (∑ k ∈ Finset.univ.erase i, if f (fun m => decide (m = i ∨ m = k)) = false then (1 : ℤ) else 0) = 0)
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      (∃ i j k : Fin 14, i ∈ Iso ∧ j ∈ Iso ∧ k ∈ Iso ∧
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ rawPS i j = 0 ∧ rawPS i k = 0) ∨
      (anom.card = 8 ∧
       (∀ T ∈ anom, rawCS T = 2) ∧
       36 ≤ (∑ T ∈ anom, (T ∩ Iso).card) ∧
       2 * (anom.filter (fun T => T.card = 1)).card + (anom.filter (fun T => T.card = 3)).card ≤ 2 ∧
       ((∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
         (anom.filter (fun T => T.card = 1)).card = 0 ∧
         (anom.filter (fun T => T.card = 3)).card ≤ 1 ∧
         7 ≤ (anom.filter (fun T => T.card = 5)).card)) :=
  s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies_raw

theorem intersecting_clean_pair_link_compatibility :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ m : Fin 14, f (fun r => decide (r = m)) = true) →
      (∀ x : Fin 14 → Bool, f (fun m => !x m) = !(f x)) →
      ∀ {i j k : Fin 14}, i ≠ j → i ≠ k → j ≠ k →
      (∑ m ∈ Finset.univ.erase i, if f (fun r => decide (r = i ∨ r = m)) = false then (1 : ℤ) else 0) = 0 →
      (∑ m ∈ Finset.univ.erase j, if f (fun r => decide (r = j ∨ r = m)) = false then (1 : ℤ) else 0) = 0 →
      (∑ m ∈ Finset.univ.erase k, if f (fun r => decide (r = k ∨ r = m)) = false then (1 : ℤ) else 0) = 0 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T),
          if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
          else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
          else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
          else 0
      rawPS i j = 0 → rawPS i k = 0 →
      let Lij := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ rawZ (insert i (insert j (insert k e))) = 1)
      let Lik := ((Finset.univ : Finset (Fin 14)).powersetCard 2).filter
        (fun e => i ∉ e ∧ j ∉ e ∧ k ∉ e ∧ rawZ (insert i (insert k (insert j e))) = 1)
      Lij = Lik ∧
      (Lij.card = 0 ∨ Lij.card = 4 ∨ Lij.card = 5) ∧
      (∀ a : Fin 14, (Lij.filter (fun e => a ∈ e)).card = 0 ∨ (Lij.filter (fun e => a ∈ e)).card = 2) :=
  intersecting_clean_pair_link_compatibility_raw

theorem s2_eq_91_low_anomaly_pair_count :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ m : Fin 14, f (fun r => decide (r = m)) = true) →
      (∀ x : Fin 14 → Bool, f (fun m => !x m) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T),
          if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
          else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
          else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
          else 0
      let allPairs := (Finset.univ : Finset (Fin 14)).powersetCard 2
      let N0 := (allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → rawPS i j = 0)).card
      let N2 := (allPairs.filter (fun P => ∀ i ∈ P, ∀ j ∈ P, i ≠ j → rawPS i j = 2)).card
      42 ≤ 2 * N0 + N2 ∧
      21 ≤ N0 + N2 ∧
      (∃ i : Fin 14, 3 ≤ ((Finset.univ.erase i).filter (fun j => rawPS i j ≤ 2)).card) ∧
      (N0 = 0 → ∃ i : Fin 14, 6 ≤ ((Finset.univ.erase i).filter (fun j => rawPS i j = 2)).card) :=
  s2_eq_91_low_anomaly_pair_count_raw

theorem support_extension_fourier_granularity :
    ∀ {n D m : ℕ} (w : Fin n → ℕ)
      (F : BooleanFun n) (P : MvPolynomial (Fin n) ℝ)
      (T : Finset (Fin n)),
      (∀ mon ∈ P.support, (∑ i : Fin n, w i * mon i) ≤ D) →
      (∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      (∀ U : Finset (Fin n), T ⊆ U → (∑ i ∈ U, w i) ≤ D → U.card ≤ m) →
      (T ≠ ∅ ∨ 1 ≤ m) →
      (2 : ℤ) ^ (n + 1 - m) ∣
        (∑ x : Fin n → Bool,
          (if F x then (-1 : ℤ) else 1) * (∏ i ∈ T, if x i then (-1 : ℤ) else 1)) :=
  support_extension_fourier_granularity_raw

theorem d8_2x8_1x5_forced_layer_bounds :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      26 ≤ (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 2 ∧
        F (fun k : Fin 13 => if h : k.val < 8 then x ⟨k.val, h⟩ else false) = true)).card ∧
      34 ≤ (Finset.univ.filter (fun p : Fin 8 × Fin 5 =>
        F (fun k : Fin 13 => decide (k.val = p.1.val ∨ k.val = p.2.val + 8)) = true)).card :=
  d8_2x8_1x5_forced_layer_bounds_raw

theorem d8_2x8_1x5_three_profile_reduction :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      let sK : ℕ → ℕ := fun k =>
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = k ∧
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) = true)).card
      sK 2 = 28 ∧
      ((sK 3 = 33 ∧ sK 4 = 13) ∨
       (sK 3 = 34 ∧ sK 4 = 16) ∨
       (sK 3 = 35 ∧ sK 4 = 21 ∧
        ∃ k : Fin 5, F (fun r : Fin 13 => if r.val < 8 then false else decide (r.val - 8 ≠ k.val)) = true)) :=
  d8_2x8_1x5_three_profile_reduction_raw

theorem no_deg4_dim8_u_slice :
    ∀ (g : BooleanFun 8) (P : MvPolynomial (Fin 8) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 8, m i) ≤ 4) →
      (∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if g x then 1 else 0) →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ g x = true)).card = 8 →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 4 ∧ g x = true)).card = 1 →
      False :=
  no_deg4_dim8_u_slice_raw

theorem no_deg4_dim8_p1_slice :
    ∀ (g : BooleanFun 8) (P : MvPolynomial (Fin 8) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 8, m i) ≤ 4) →
      (∀ x : Fin 8 → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if g x then 1 else 0) →
      g (fun _ => false) = false →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ g x = true)).card = 8 →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 2 ∧ g x = true)).card = 28 →
      1 ≤ (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 5 ∧ g x = true)).card →
      (Finset.univ.filter (fun x : Fin 8 → Bool =>
        (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 5 ∧ g x = true)).card ≤ 2 →
      False :=
  no_deg4_dim8_p1_slice_raw

theorem d8_2x8_1x5_p2_p3_forces_u_slice :
    ∀ (F : BooleanFun 13) (P : MvPolynomial (Fin 13) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 13, (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin 13 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 13, F (fun j => decide (j = i)) = true) →
      let sK : ℕ → ℕ := fun k =>
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = k ∧
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else false) = true)).card
      sK 2 = 28 →
      ((sK 3 = 34 ∧ sK 4 = 16) ∨ (sK 3 = 35 ∧ sK 4 = 21)) →
      ∃ j : Fin 5,
        let Fj : BooleanFun 8 := fun x =>
          F (fun r : Fin 13 => if h : r.val < 8 then x ⟨r.val, h⟩ else decide (r.val - 8 = j.val))
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 1 ∧ Fj x = true)).card = 8 ∧
        (Finset.univ.filter (fun x : Fin 8 → Bool =>
          (Finset.univ.filter (fun i : Fin 8 => x i = true)).card = 4 ∧ Fj x = true)).card = 1 :=
  d8_2x8_1x5_p2_p3_forces_u_slice_raw

theorem weighted_d8_no_2_8_1_k_poly :
    ∀ (k : ℕ), 5 ≤ k →
    ∀ (F : BooleanFun (8 + k)) (P : MvPolynomial (Fin (8 + k)) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin (8 + k), (if i.val < 8 then 2 else 1) * m i) ≤ 8) →
      (∀ x : Fin (8 + k) → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin (8 + k), F (fun j => decide (j = i)) = true) →
      False :=
  weighted_d8_no_2_8_1_k_poly_raw

end DegreeSensitivity
