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

theorem subcube_layer_r_mobius_identity :
    ∀ {m d r : ℕ}, d < r → r ≤ m →
    ∀ (g : BooleanFun m) (P : MvPolynomial (Fin m) ℝ),
      (∀ mon ∈ P.support, (∑ i : Fin m, mon i) ≤ d) →
      (∀ y : Fin m → Bool,
        MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0) P = if g y then 1 else 0) →
      ((Finset.univ.filter (fun y : Fin m → Bool =>
          (Finset.univ.filter (fun i : Fin m => y i = true)).card = r ∧ g y = true)).card : ℤ) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - k) * (Nat.choose (r - k - 1) (d - k) : ℤ) *
            (Nat.choose (m - k) (r - k) : ℤ) *
            ((Finset.univ.filter (fun y : Fin m → Bool =>
              (Finset.univ.filter (fun i : Fin m => y i = true)).card = k ∧ g y = true)).card : ℤ) :=
  fun hdr hrm g P hdeg hrep => subcube_layer_r_mobius_identity_raw hdr hrm g P hdeg hrep

theorem subcube_top_eval_mobius_layer_identity :
    ∀ {m d : ℕ}, d < m →
    ∀ (g : BooleanFun m) (P : MvPolynomial (Fin m) ℝ),
      (∀ mon ∈ P.support, (∑ i : Fin m, mon i) ≤ d) →
      (∀ y : Fin m → Bool,
        MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0) P = if g y then 1 else 0) →
      (if g (fun _ => true) then (1 : ℤ) else 0) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - k) * (Nat.choose (m - k - 1) (d - k) : ℤ) *
            ((Finset.univ.filter (fun y : Fin m → Bool =>
              (Finset.univ.filter (fun i : Fin m => y i = true)).card = k ∧ g y = true)).card : ℤ) :=
  fun hdm g P hdeg hrep => subcube_top_eval_mobius_layer_identity_raw hdm g P hdeg hrep

theorem self_dual_deg5_dim14_subcube_congruences :
    ∀ (f : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ mon ∈ P.support, (∑ i : Fin 14, mon i) ≤ 5) →
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if f x then 1 else 0) →
      f (fun _ => false) = false →
      (∀ i : Fin 14, f (fun j => decide (j = i)) = true) →
      (∀ x : Fin 14 → Bool, f (fun j => !x j) = !(f x)) →
      let supp : (Fin 14 → Bool) → Finset (Fin 14) := fun x => Finset.univ.filter (fun i => x i = true)
      let scS : Finset (Fin 14) → ℕ → ℤ := fun J k =>
        ((Finset.univ.filter (fun x : Fin 14 → Bool =>
          supp x ⊆ J ∧ (supp x).card = k ∧ f x = true)).card : ℤ)
      let scE : Finset (Fin 14) → ℤ := fun J =>
        ((Finset.univ.filter (fun x : Fin 14 → Bool =>
          supp x ⊆ J ∧ (supp x).card = 2 ∧ f x = false)).card : ℤ)
      let indVal : Finset (Fin 14) → ℤ := fun S => if f (fun i => decide (i ∈ S)) then 1 else 0
      ((3 : ℤ) ∣ (((Finset.univ.filter (fun x : Fin 14 → Bool =>
          (supp x).card = 5 ∧ f x = true)).card : ℤ) - 1)) ∧
      (∀ J : Finset (Fin 14), J.card = 8 →
        (3 : ℤ) ∣ (scS J 5 - (2 - scE J - indVal Jᶜ))) ∧
      (∀ J : Finset (Fin 14), J.card = 11 →
        (3 : ℤ) ∣ (scS J 5 - (scE J - indVal Jᶜ))) ∧
      (∀ J : Finset (Fin 14), J.card = 13 →
        (3 : ℤ) ∣ (scS J 4 + scS J 5) ∧
        (14 : ℤ) ∣ scS J 7 ∧
        (14 : ℤ) ∣ (scS J 8 - 6) ∧
        (14 : ℤ) ∣ (scS J 9 - (1 + 6 * scE J))) ∧
      (∀ J : Finset (Fin 14), J.card = 10 →
        (5 : ℤ) ∣ (scS J 5 - indVal J) ∧
        (5 : ℤ) ∣ scS J 6) ∧
      (∀ J : Finset (Fin 14), J.card = 12 →
        (7 : ℤ) ∣ scS J 6 ∧
        (7 : ℤ) ∣ scS J 7 ∧
        (7 : ℤ) ∣ (scS J 8 - 5) ∧
        (7 : ℤ) ∣ (scS J 9 - (3 - scE J))) := by
  intro f P hdeg hrep hf0 hf1 hsd
  have h := self_dual_deg5_dim14_subcube_congruences_raw f P hdeg hrep hf0 hf1 hsd
  have toDvd : ∀ {m a b : ℤ}, (a ≡ b [ZMOD m]) → m ∣ (a - b) := fun {m a b} hm => by
    have hd := Int.modEq_iff_dvd.mp hm
    exact dvd_sub_comm.mp hd
  refine ⟨toDvd h.1, fun J hJ => toDvd (h.2.1 J hJ), fun J hJ => toDvd (h.2.2.1 J hJ), ?_, ?_, ?_⟩
  · intro J hJ
    rcases h.2.2.2.1 J hJ with ⟨h3, h14_7, h14_8, h14_9⟩
    refine ⟨?_, h14_7, toDvd h14_8, toDvd h14_9⟩
    have h3' := toDvd h3; rw [sub_zero] at h3'; exact h3'
  · intro J hJ
    rcases h.2.2.2.2.1 J hJ with ⟨h5_5, h5_6⟩
    exact ⟨toDvd h5_5, h5_6⟩
  · intro J hJ
    rcases h.2.2.2.2.2 J hJ with ⟨h7_6, h7_7, h7_8, h7_9⟩
    exact ⟨h7_6, h7_7, toDvd h7_8, toDvd h7_9⟩

theorem weighted_d12_no_3_5_2_9_poly :
    ∀ (F : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 14, (if i.val < 5 then 3 else 2) * m i) ≤ 12) →
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin 14, F (fun j => decide (j = i)) = true) →
      False :=
  fun F P hwdeg hrep hF0 hF1 => weighted_d12_no_3_5_2_9_poly_raw ⟨F, P, hwdeg, hrep, hF0, hF1⟩

theorem weighted_d12_no_3_a_2_b_poly :
    ∀ (a b : ℕ), 5 ≤ a → 9 ≤ b →
    ∀ (F : BooleanFun (a + b)) (P : MvPolynomial (Fin (a + b)) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin (a + b), (if i.val < a then 3 else 2) * m i) ≤ 12) →
      (∀ x : Fin (a + b) → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) →
      F (fun _ => false) = false →
      (∀ i : Fin (a + b), F (fun j => decide (j = i)) = true) →
      False :=
  fun a b ha hb F P hwdeg hrep hF0 hF1 =>
    weighted_d12_no_3_a_2_b_poly_raw a b ha hb ⟨F, P, hwdeg, hrep, hF0, hF1⟩

private lemma sol_rawZ_eq (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    {T : Finset (Fin 14)} (hT : T.card ≤ 5) :
    (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 =
      zCoeff f T := by
  have hTm : T ∈ subsetsLe5 := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩
  rw [rawWalsh14_eq_1024_mul_zCoeff f hdeg hTm]; omega

private lemma sol_rawCS_eq (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5)
    {T : Finset (Fin 14)} (hT : T.card ≤ 5) :
    (let rawZ : Finset (Fin 14) → ℤ := fun U =>
       (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ U, if x a then (-1 : ℤ) else 1)) / 1024
     if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
     else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
     else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
     else 0) = coeffSlack f T := by
  dsimp only; unfold coeffSlack; rw [sol_rawZ_eq f hdeg hT]

private lemma sol_rawPS_eq (f : BooleanFun 14) (hdeg : polyDegree f ≤ 5) (u v : Fin 14) :
    (let rawZ : Finset (Fin 14) → ℤ := fun U =>
       (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ U, if x a then (-1 : ℤ) else 1)) / 1024
     ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T),
       if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
       else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
       else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
       else 0) = pairSlack f u v := by
  dsimp only; unfold pairSlack subsetsLe5
  have hfilt : (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T) =
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => u ∈ T ∧ v ∈ T) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  apply Finset.sum_congr rfl; intro T hT
  exact sol_rawCS_eq f hdeg (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2

theorem isolated_r2_pair_no_deg5_pos2_anomaly :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      ∀ i j : Fin 14, i ≠ j →
        rawDefDeg i = 0 → rawDefDeg j = 0 →
        rawPS i j = 2 →
        ¬ ∃ T : Finset (Fin 14), T.card = 5 ∧ i ∈ T ∧ j ∈ T ∧ rawZ T = 2 := by
  intro f hdeg h0 h1 hsd
  dsimp only
  intro i j hij hi0 hj0 hr2 ⟨T, hT5, hiT, hjT, hz2⟩
  rw [sol_rawPS_eq f hdeg i j] at hr2
  rw [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)] at hz2
  exact isolated_r2_pair_no_deg5_pos2_anomaly_raw f hdeg h0 h1 hsd i j hij hi0 hj0 hr2 ⟨T, hT5, hiT, hjT, hz2⟩

theorem s2_eq_90_branchB_anomaly_count_bounds :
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
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (¬ ∃ i j k : Fin 14, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          rawDefDeg i = 0 ∧ rawDefDeg j = 0 ∧ rawDefDeg k = 0 ∧
          rawPS i j = 0 ∧ rawPS i k = 0) →
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      let p := (anom.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card
      let q := (anom.filter (fun T => T.card = 5 ∧ rawZ T = -1)).card
      let n3 := (anom.filter (fun T => T.card = 3)).card
      let n1 := (anom.filter (fun T => T.card = 1)).card
      let c5odd := ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => Odd (rawZ T))).card
      (p + q + n3 + n1 = 8 ∧
       5 * p + 7 * n3 + 10 * n1 ≤ 20 ∧
       (n1 = 0 → n3 = 1 → p ≤ 1 ∧ 6 ≤ q)) ∧
      ((∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
        p + n3 ≤ 2 ∧ 6 ≤ q ∧ 114 ≤ c5odd) := by
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  intro hnoA
  have hnoA' : ¬ ∃ i j k : Fin 14, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      defectDeg f i = 0 ∧ defectDeg f j = 0 ∧ defectDeg f k = 0 ∧
      pairSlack f i j = 0 ∧ pairSlack f i k = 0 := by
    intro h; apply hnoA
    rcases h with ⟨i, j, k, h1', h2', h3', d1, d2, d3, p1, p2⟩
    refine ⟨i, j, k, h1', h2', h3', d1, d2, d3, ?_, ?_⟩
    · rw [sol_rawPS_eq f hdeg i j]; exact p1
    · rw [sol_rawPS_eq f hdeg i k]; exact p2
  have hmain := s2_eq_90_branchB_anomaly_count_bounds_raw f hdeg h0 h1 hsd hs2 hnoA'
  dsimp only at hmain
  have hanom_eq :
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => (if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
                   else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
                   else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
                   else 0) ≠ 0) =
      subsetsLe5.filter (fun T => coeffSlack f T ≠ 0) := by
    ext T; simp only [Finset.mem_filter, subsetsLe5]
    constructor
    · rintro ⟨hT, hne⟩; exact ⟨hT, by rwa [← sol_rawCS_eq f hdeg hT.2]⟩
    · rintro ⟨hT, hne⟩; exact ⟨hT, by rwa [sol_rawCS_eq f hdeg hT.2]⟩
  have hp_eq :
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter
        (fun T => T.card = 5 ∧ (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = 2) =
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter (fun T => T.card = 5 ∧ zCoeff f T = 2) := by
    ext T; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
  have hq_eq :
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter
        (fun T => T.card = 5 ∧ (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = -1) =
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter (fun T => T.card = 5 ∧ zCoeff f T = -1) := by
    ext T; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
  have hc5_eq :
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter
        (fun T => Odd ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024)) =
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => Odd (zCoeff f T)) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hu, h5⟩, ho⟩; exact ⟨⟨hu, h5⟩, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
    · rintro ⟨⟨hu, h5⟩, ho⟩; exact ⟨⟨hu, h5⟩, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
  rw [hanom_eq, hp_eq, hq_eq, hc5_eq]
  exact hmain

theorem s2_eq_91_no_clean_pair_pos2_le_nine :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      (∀ i j : Fin 14, i ≠ j → rawPS i j ≠ 0) →
      (((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => T.card = 5 ∧ rawZ T = 2)).card ≤ 9 := by
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  intro hN0
  have hN0' : ∀ i j : Fin 14, i ≠ j → pairSlack f i j ≠ 0 := fun i j hij => by
    have := hN0 i j hij; rwa [sol_rawPS_eq f hdeg i j] at this
  have hflt :
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => T.card = 5 ∧ (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = 2) =
      subsetsLe5.filter (fun T => T.card = 5 ∧ zCoeff f T = 2) := by
    ext T; simp only [Finset.mem_filter, subsetsLe5]
    constructor
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩
  rw [hflt]
  exact s2_eq_91_no_clean_pair_pos2_le_nine_raw f hdeg h0 h1 hsd hs2 hN0'

theorem s2_eq_90_branchB_irreducibility_and_unconditional_bounds :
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
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        rawDefDeg i = 0 → rawDefDeg j = 0 → rawDefDeg k = 0 →
        ¬ (rawPS i j = 0 ∧ rawPS i k = 0)) →
      let I : Finset (Fin 14) := Finset.univ.filter (fun k => rawDefDeg k = 0)
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      let n1 : ℕ := (anom.filter (fun T => T.card = 1)).card
      let n3 : ℕ := (anom.filter (fun T => T.card = 3)).card
      let p : ℕ := (anom.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card
      let q : ℕ := (anom.filter (fun T => T.card = 5 ∧ rawZ T = -1)).card
      anom.card = 8 ∧
      (∀ T ∈ anom, rawCS T = 2) ∧
      (∀ P ∈ anom, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ i ∈ P ∧ j ∈ P ∧
        rawPS i j = 2 ∧ ∀ T ∈ anom, i ∈ T → j ∈ T → T = P) ∧
      n1 = 0 ∧ p = 0 ∧ n3 ≤ 1 ∧ n3 + q = 8 ∧
      ((n3 = 0 ∧ q = 8) ∨ (n3 = 1 ∧ q = 7)) := by
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  intro hbranchB
  have hbranchB' : ∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
      defectDeg f i = 0 → defectDeg f j = 0 → defectDeg f k = 0 →
      ¬ (pairSlack f i j = 0 ∧ pairSlack f i k = 0) := by
    intro i j k hij hik hjk hi hj hk ⟨p1, p2⟩
    exact hbranchB i j k hij hik hjk hi hj hk ⟨by rwa [sol_rawPS_eq f hdeg i j], by rwa [sol_rawPS_eq f hdeg i k]⟩
  have hmain := s2_eq_90_branchB_irreducibility_and_unconditional_bounds_raw f hdeg h0 h1 hsd hs2 hbranchB'
  dsimp only at hmain
  have hanom_eq :
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => (if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
                   else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
                   else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
                   else 0) ≠ 0) =
      subsetsLe5.filter (fun T => coeffSlack f T ≠ 0) := by
    ext T; simp only [Finset.mem_filter, subsetsLe5]
    exact ⟨fun ⟨hT, hne⟩ => ⟨hT, by rwa [← sol_rawCS_eq f hdeg hT.2]⟩,
           fun ⟨hT, hne⟩ => ⟨hT, by rwa [sol_rawCS_eq f hdeg hT.2]⟩⟩
  have hp_eq :
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter
        (fun T => T.card = 5 ∧ (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = 2) =
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter (fun T => T.card = 5 ∧ zCoeff f T = 2) := by
    ext T; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hT, h5, hz⟩ => ⟨hT, h5, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩,
           fun ⟨hT, h5, hz⟩ => ⟨hT, h5, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩⟩
  have hq_eq :
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter
        (fun T => T.card = 5 ∧ (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = -1) =
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter (fun T => T.card = 5 ∧ zCoeff f T = -1) := by
    ext T; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hT, h5, hz⟩ => ⟨hT, h5, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩,
           fun ⟨hT, h5, hz⟩ => ⟨hT, h5, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩⟩
  rw [hanom_eq, hp_eq, hq_eq]
  rcases hmain with ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩
  refine ⟨h1', fun T hT => ?_, fun P hP => ?_, h4', h5', h6', h7', h8'⟩
  · have hT5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    rw [sol_rawCS_eq f hdeg hT5]; exact h2' T hT
  · obtain ⟨i, hi, j, hj, hij, hiP, hjP, hps2, huniq⟩ := h3' P hP
    exact ⟨i, hi, j, hj, hij, hiP, hjP, by rw [sol_rawPS_eq f hdeg i j]; exact hps2, huniq⟩

theorem s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners :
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
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        rawDefDeg i = 0 → rawDefDeg j = 0 → rawDefDeg k = 0 →
        ¬ (rawPS i j = 0 ∧ rawPS i k = 0)) →
      let I : Finset (Fin 14) := Finset.univ.filter (fun k => rawDefDeg k = 0)
      let anom : Finset (Finset (Fin 14)) :=
        ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter (fun T => rawCS T ≠ 0)
      (∀ v : Fin 14, ∃ T ∈ anom, v ∈ T) →
      let S1 := Finset.powersetCard 1 (Finset.univ : Finset (Fin 14))
      let S3 := Finset.powersetCard 3 (Finset.univ : Finset (Fin 14))
      let S5 := Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))
      (anom.filter (fun T => T.card = 1)).card = 0 ∧
      (anom.filter (fun T => T.card = 3)).card = 0 ∧
      (anom.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card = 0 ∧
      (anom.filter (fun T => T.card = 5 ∧ rawZ T = -1)).card = 8 ∧
      (S1.filter (fun T => rawZ T = 1)).card = 10 ∧
      (S1.filter (fun T => rawZ T = 2)).card = 4 ∧
      (S3.filter (fun T => rawZ T = -1)).card = 108 ∧
      (S5.filter (fun T => rawZ T = -1)).card = 8 ∧
      (S5.filter (fun T => rawZ T = 1)).card = 114 ∧
      (S5.filter (fun T => Odd (rawZ T))).card = 122 ∧
      47 ≤ ((Finset.powersetCard 2 I).filter (fun e =>
        ∃ i j, e = {i, j} ∧ i ≠ j ∧ rawPS i j = 2)).card ∧
      10 ≤ (I.filter (fun i =>
        8 ≤ ((I.erase i).filter (fun j => rawPS i j = 2)).card)).card := by
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  intro hbranchB hFAC
  have hbranchB' : ∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
      defectDeg f i = 0 → defectDeg f j = 0 → defectDeg f k = 0 →
      ¬ (pairSlack f i j = 0 ∧ pairSlack f i k = 0) := by
    intro i j k hij hik hjk hi hj hk ⟨p1, p2⟩
    exact hbranchB i j k hij hik hjk hi hj hk ⟨by rwa [sol_rawPS_eq f hdeg i j], by rwa [sol_rawPS_eq f hdeg i k]⟩
  have hanom_eq :
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => (if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
                   else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
                   else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                                     (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
                   else 0) ≠ 0) =
      subsetsLe5.filter (fun T => coeffSlack f T ≠ 0) := by
    ext T; simp only [Finset.mem_filter, subsetsLe5]
    exact ⟨fun ⟨hT, hne⟩ => ⟨hT, by rwa [← sol_rawCS_eq f hdeg hT.2]⟩,
           fun ⟨hT, hne⟩ => ⟨hT, by rwa [sol_rawCS_eq f hdeg hT.2]⟩⟩
  rw [hanom_eq] at hFAC ⊢
  have hmain := s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners_raw f hdeg h0 h1 hsd hs2 hbranchB' hFAC
  dsimp only at hmain
  have hps_rw : ∀ u v : Fin 14,
      (∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T),
        if T.card = 1 then (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1) *
                           (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 2)
        else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                           (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) + 1)
        else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
                           (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) - 1)
        else 0) = pairSlack f u v := fun u v => sol_rawPS_eq f hdeg u v
  simp_rw [hps_rw]
  have hflt_z : ∀ (k : ℕ) (hk : k ≤ 5) (val : ℤ),
      (Finset.powersetCard k (Finset.univ : Finset (Fin 14))).filter
        (fun T => (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = val) =
      (Finset.powersetCard k (Finset.univ : Finset (Fin 14))).filter (fun T => zCoeff f T = val) := by
    intro k hk val; ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hu, hkc⟩, hz⟩ => ⟨⟨hu, hkc⟩, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩,
           fun ⟨⟨hu, hkc⟩, hz⟩ => ⟨⟨hu, hkc⟩, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩⟩
  have hflt_a : ∀ (val : ℤ),
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter
        (fun T => T.card = 5 ∧ (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = val) =
      (subsetsLe5.filter (fun T => coeffSlack f T ≠ 0)).filter (fun T => T.card = 5 ∧ zCoeff f T = val) := by
    intro val; ext T; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hT, h5, hz⟩ => ⟨hT, h5, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩,
           fun ⟨hT, h5, hz⟩ => ⟨hT, h5, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩⟩
  have hflt_odd :
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter
        (fun T => Odd ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024)) =
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => Odd (zCoeff f T)) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hu, h5⟩, ho⟩ => ⟨⟨hu, h5⟩, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩,
           fun ⟨⟨hu, h5⟩, ho⟩ => ⟨⟨hu, h5⟩, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩⟩
  rw [hflt_a 2, hflt_a (-1), hflt_z 1 (by omega) 1, hflt_z 1 (by omega) 2,
      hflt_z 3 (by omega) (-1), hflt_z 5 (by omega) (-1), hflt_z 5 (by omega) 1, hflt_odd]
  exact hmain

theorem fourier_booleanity_convolution_exact_and_mod2_parity :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      ∀ U : Finset (Fin 14), U ≠ ∅ →
        let rawZ : Finset (Fin 14) → ℤ := fun T =>
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
        let SLe5 : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)
        let oddSupp := SLe5.filter (fun T => Odd (rawZ T))
        let oddPairsU := (Finset.powersetCard 2 oddSupp).filter (fun P =>
          ∃ A B, P = {A, B} ∧ A ≠ B ∧ symmDiff A B = U)
        (∑ T ∈ SLe5, rawZ T * (if symmDiff T U ∈ SLe5 then rawZ (symmDiff T U) else 0)) = 0 ∧
        Even oddPairsU.card ∧
        (U.card = 10 →
          let S5U := Finset.powersetCard 5 U
          let odd5U := S5U.filter (fun A => Odd (rawZ A))
          let odd5PairsU := (Finset.powersetCard 2 odd5U).filter (fun P =>
            ∃ A B, P = {A, B} ∧ Disjoint A B ∧ A ∪ B = U)
          (∑ A ∈ S5U, rawZ A * rawZ (U \ A)) = 0 ∧
          Even odd5PairsU.card ∧
          ((∀ A ∈ S5U, 0 ≤ rawZ A) →
            ∀ A ∈ S5U, rawZ A = 0 ∨ rawZ (U \ A) = 0)) := by
  intro f hdeg U hUne
  dsimp only
  have hmain := fourier_booleanity_convolution_exact_and_mod2_parity_raw f hdeg U hUne
  dsimp only at hmain
  rcases hmain with ⟨h1', h2', h3'⟩
  have hsum_eq :
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5),
        ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) *
        (if symmDiff T U ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5) then
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ symmDiff T U, if x a then (-1 : ℤ) else 1)) / 1024 else 0) =
      ∑ T ∈ subsetsLe5, zCoeff f T * (if symmDiff T U ∈ subsetsLe5 then zCoeff f (symmDiff T U) else 0) := by
    apply Finset.sum_congr rfl; intro T hT
    have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hT).2
    rw [sol_rawZ_eq f hdeg hT5]
    congr 1; dsimp only [subsetsLe5]
    by_cases hm : symmDiff T U ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)
    · simp only [hm, ↓reduceIte]; exact sol_rawZ_eq f hdeg (Finset.mem_filter.mp hm).2
    · simp only [hm, ↓reduceIte]
  have hodd_eq :
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => Odd ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024)) =
      subsetsLe5.filter (fun T => Odd (zCoeff f T)) := by
    ext T; simp only [Finset.mem_filter, subsetsLe5]
    exact ⟨fun ⟨hT, ho⟩ => ⟨hT, by rwa [← sol_rawZ_eq f hdeg hT.2]⟩,
           fun ⟨hT, ho⟩ => ⟨hT, by rwa [sol_rawZ_eq f hdeg hT.2]⟩⟩
  refine ⟨hsum_eq ▸ h1', hodd_eq ▸ h2', ?_⟩
  intro hU10
  obtain ⟨ha, hb, hc⟩ := h3' hU10
  have hsum10_eq :
      ∑ A ∈ Finset.powersetCard 5 U,
        ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ A, if x a then (-1 : ℤ) else 1)) / 1024) *
        ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ U \ A, if x a then (-1 : ℤ) else 1)) / 1024) =
      ∑ A ∈ Finset.powersetCard 5 U, zCoeff f A * zCoeff f (U \ A) := by
    apply Finset.sum_congr rfl; intro A hA
    have hA5 : A.card = 5 := (Finset.mem_powersetCard.mp hA).2
    have hUA5 : (U \ A).card = 5 := by rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1, hU10, hA5]
    rw [sol_rawZ_eq f hdeg (by omega : A.card ≤ 5), sol_rawZ_eq f hdeg (by omega : (U \ A).card ≤ 5)]
  have hodd5_eq :
      (Finset.powersetCard 5 U).filter
        (fun A => Odd ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ A, if x a then (-1 : ℤ) else 1)) / 1024)) =
      (Finset.powersetCard 5 U).filter (fun A => Odd (zCoeff f A)) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs, h5⟩, ho⟩ => ⟨⟨hs, h5⟩, by rwa [← sol_rawZ_eq f hdeg (by omega : A.card ≤ 5)]⟩,
           fun ⟨⟨hs, h5⟩, ho⟩ => ⟨⟨hs, h5⟩, by rwa [sol_rawZ_eq f hdeg (by omega : A.card ≤ 5)]⟩⟩
  refine ⟨hsum10_eq ▸ ha, hodd5_eq ▸ hb, ?_⟩
  intro hnn A hA
  have hnn' : ∀ X ∈ Finset.powersetCard 5 U, 0 ≤ zCoeff f X := fun X hX => by
    have hX5 := (Finset.mem_powersetCard.mp hX).2
    have := hnn X hX; rwa [sol_rawZ_eq f hdeg (by omega : X.card ≤ 5)] at this
  have hA5 := (Finset.mem_powersetCard.mp hA).2
  have hUA5 : (U \ A).card = 5 := by rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1, hU10, hA5]
  rw [sol_rawZ_eq f hdeg (by omega : A.card ≤ 5), sol_rawZ_eq f hdeg (by omega : (U \ A).card ≤ 5)]
  exact hc hnn' A hA

theorem isolated_r2_single_negative_triangle_complex_structure :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      ∀ i j : Fin 14, i ≠ j →
        rawDefDeg i = 0 → rawDefDeg j = 0 →
        rawPS i j = 2 →
        ∀ Tstar : Finset (Fin 14), Tstar.card = 5 → i ∈ Tstar → j ∈ Tstar → rawZ Tstar = -1 →
        let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
        let tstar : Finset (Fin 14) := Tstar \ {i, j}
        let K : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 3 V12).filter (fun t => rawZ (insert i (insert j t)) ≠ 0)
        let Q : Finset (Fin 14) := V12.filter (fun k => rawZ {i, j, k} = -1)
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
  intro f hdeg h0 h1 hsd
  dsimp only
  intro i j hij hi0 hj0 hr2 Tstar hT5 hiT hjT hzm1
  rw [sol_rawPS_eq f hdeg i j] at hr2
  rw [sol_rawZ_eq f hdeg (by omega : Tstar.card ≤ 5)] at hzm1
  have hK_eq :
      (Finset.powersetCard 3 ((Finset.univ.erase i).erase j)).filter
        (fun t => (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ insert i (insert j t), if x a then (-1 : ℤ) else 1)) / 1024 ≠ 0) =
      (Finset.powersetCard 3 ((Finset.univ.erase i).erase j)).filter (fun t => zCoeff f (insert i (insert j t)) ≠ 0) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    have hle5 : t.card = 3 → (insert i (insert j t)).card ≤ 5 := fun h3 => by
      have h1' := Finset.card_insert_le i (insert j t)
      have h2' := Finset.card_insert_le j t; omega
    exact ⟨fun ⟨⟨hs, h3⟩, hne⟩ => ⟨⟨hs, h3⟩, by rwa [← sol_rawZ_eq f hdeg (hle5 h3)]⟩,
           fun ⟨⟨hs, h3⟩, hne⟩ => ⟨⟨hs, h3⟩, by rwa [sol_rawZ_eq f hdeg (hle5 h3)]⟩⟩
  have hQ_eq :
      ((Finset.univ.erase i).erase j).filter
        (fun k => (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ ({i, j, k} : Finset (Fin 14)), if x a then (-1 : ℤ) else 1)) / 1024 = -1) =
      ((Finset.univ.erase i).erase j).filter (fun k => zCoeff f {i, j, k} = -1) := by
    ext k; simp only [Finset.mem_filter]
    have hle5 : ({i, j, k} : Finset (Fin 14)).card ≤ 5 := by
      have h1' := Finset.card_insert_le i {j, k}
      have h2' := Finset.card_insert_le j {k}; simp at h2'; omega
    exact ⟨fun ⟨hk, hz⟩ => ⟨hk, by rwa [← sol_rawZ_eq f hdeg hle5]⟩,
           fun ⟨hk, hz⟩ => ⟨hk, by rwa [sol_rawZ_eq f hdeg hle5]⟩⟩
  rw [hK_eq, hQ_eq]
  exact isolated_r2_single_negative_triangle_complex_structure_raw f hdeg h0 h1 hsd i j hij hi0 hj0 hr2 Tstar hT5 hiT hjT hzm1

theorem isolated_r2_deg3_anomaly_complex_structure :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      ∀ i j : Fin 14, i ≠ j →
        rawDefDeg i = 0 → rawDefDeg j = 0 →
        rawPS i j = 2 →
        ∀ c : Fin 14, c ≠ i → c ≠ j → (rawZ {i, j, c} = 1 ∨ rawZ {i, j, c} = -2) →
        let V12 : Finset (Fin 14) := (Finset.univ.erase i).erase j
        let K : Finset (Finset (Fin 14)) :=
          (Finset.powersetCard 3 V12).filter (fun t => rawZ (insert i (insert j t)) ≠ 0)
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
        (rawZ {i, j, c} = 1 → (K.filter (fun t => c ∈ t)).card = 3 ∧ K.card = 7 + v5 ∧ 2 * v4 + v5 = 9) ∧
        (rawZ {i, j, c} = -2 → (K.filter (fun t => c ∈ t)).card = 6 ∧ K.card = 10 + v5 ∧ 2 * v4 + v5 = 12) := by
  intro f hdeg h0 h1 hsd
  dsimp only
  intro i j hij hi0 hj0 hr2 c hci hcj hzc
  have hle5c : ({i, j, c} : Finset (Fin 14)).card ≤ 5 := by
    have h1' := Finset.card_insert_le i {j, c}
    have h2' := Finset.card_insert_le j {c}; simp at h2'; omega
  rw [sol_rawPS_eq f hdeg i j] at hr2
  rw [sol_rawZ_eq f hdeg hle5c] at hzc ⊢
  have hK_eq :
      (Finset.powersetCard 3 ((Finset.univ.erase i).erase j)).filter
        (fun t => (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ insert i (insert j t), if x a then (-1 : ℤ) else 1)) / 1024 ≠ 0) =
      (Finset.powersetCard 3 ((Finset.univ.erase i).erase j)).filter (fun t => zCoeff f (insert i (insert j t)) ≠ 0) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    have hle5 : t.card = 3 → (insert i (insert j t)).card ≤ 5 := fun h3 => by
      have h1' := Finset.card_insert_le i (insert j t)
      have h2' := Finset.card_insert_le j t; omega
    exact ⟨fun ⟨⟨hs, h3⟩, hne⟩ => ⟨⟨hs, h3⟩, by rwa [← sol_rawZ_eq f hdeg (hle5 h3)]⟩,
           fun ⟨⟨hs, h3⟩, hne⟩ => ⟨⟨hs, h3⟩, by rwa [sol_rawZ_eq f hdeg (hle5 h3)]⟩⟩
  rw [hK_eq]
  exact isolated_r2_deg3_anomaly_complex_structure_raw f hdeg h0 h1 hsd i j hij hi0 hj0 hr2 c hci hcj hzc

theorem d5_orbit41_unique_delta_no_deg5_boolean_lift :
    ∀ F0 : BooleanFun 11, polyDegree F0 ≤ 5 →
      F0 (fun _ => false) = false →
      (∀ k : Fin 11, F0 (fun m => decide (m = k)) = true) →
      (∀ i j : Fin 11, i ≠ j → F0 (fun m => decide (m = i ∨ m = j)) = true) →
      (∀ y : Fin 11 → Bool, F0 (fun k => !y k) = !(F0 y)) →
      let delta8 : (Fin 11 → Bool) → ℤ := fun y =>
        (-2 : ℤ) * (if y 0 then -1 else 1) +
        (-1 : ℤ) * (if y 3 then -1 else 1) +
        (-1 : ℤ) * (if y 4 then -1 else 1) +
        (-1 : ℤ) * (if y 5 then -1 else 1) +
        (-1 : ℤ) * (if y 6 then -1 else 1) +
        (-1 : ℤ) * (if y 7 then -1 else 1) +
        (-1 : ℤ) * (if y 8 then -1 else 1) +
        (-1 : ℤ) * (if y 9 then -1 else 1) +
        (-1 : ℤ) * (if y 10 then -1 else 1) +
        (-1 : ℤ) * ((if y 0 then -1 else 1) * (if y 1 then -1 else 1) * (if y 3 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 1 then -1 else 1) * (if y 4 then -1 else 1)) +
        (-1 : ℤ) * ((if y 0 then -1 else 1) * (if y 2 then -1 else 1) * (if y 3 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 2 then -1 else 1) * (if y 5 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 3 then -1 else 1) * (if y 6 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 3 then -1 else 1) * (if y 7 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 4 then -1 else 1) * (if y 5 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 6 then -1 else 1) * (if y 9 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 7 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 0 then -1 else 1) * (if y 9 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 2 then -1 else 1) * (if y 4 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 2 then -1 else 1) * (if y 5 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 3 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 1 then -1 else 1) * (if y 5 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 2 then -1 else 1) * (if y 3 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 2 then -1 else 1) * (if y 4 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 3 then -1 else 1) * (if y 6 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 3 then -1 else 1) * (if y 7 then -1 else 1) * (if y 9 then -1 else 1)) +
        (1 : ℤ) * ((if y 3 then -1 else 1) * (if y 9 then -1 else 1) * (if y 10 then -1 else 1)) +
        (1 : ℤ) * ((if y 4 then -1 else 1) * (if y 5 then -1 else 1) * (if y 8 then -1 else 1)) +
        (1 : ℤ) * ((if y 6 then -1 else 1) * (if y 7 then -1 else 1) * (if y 9 then -1 else 1)) +
        (1 : ℤ) * ((if y 6 then -1 else 1) * (if y 7 then -1 else 1) * (if y 10 then -1 else 1))
      (∀ y : Fin 11 → Bool, delta8 y = 8 → F0 y = false) →
      (∀ y : Fin 11 → Bool, delta8 y = -8 → F0 y = true) →
      False := by
  intro F0 hdeg h0 h1 h2 hsd
  dsimp only
  intro hpos hneg
  exact d5_orbit41_unique_delta_no_deg5_boolean_lift_raw F0 hdeg h0 h1 h2 hsd hpos hneg

theorem s2_eq_90_branchB_fac_weight10_capacity_obstruction :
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
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      let rawDefDeg : Fin 14 → ℤ := fun u =>
        ∑ m ∈ Finset.univ.erase u, if f (fun r => decide (r = u ∨ r = m)) = false then (1 : ℤ) else 0
      (∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
        rawDefDeg i = 0 → rawDefDeg j = 0 → rawDefDeg k = 0 →
        ¬ (rawPS i j = 0 ∧ rawPS i k = 0)) →
      (∀ v : Fin 14, ∃ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5),
        rawCS T ≠ 0 ∧ v ∈ T) →
      let N : Finset (Finset (Fin 14)) :=
        (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => rawZ T = -1)
      let U10 : Finset (Finset (Fin 14)) := Finset.powersetCard 10 (Finset.univ : Finset (Fin 14))
      let D : Finset (Fin 14) := Finset.univ.filter (fun v => rawDefDeg v ≠ 0)
      let mU : Finset (Fin 14) → ℕ := fun U => (N.filter (fun A => A ⊆ U)).card
      let PU : Finset (Fin 14) → ℕ := fun U =>
        ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
          ∃ A B, P = {A, B} ∧ Disjoint A B ∧ rawZ A = 1 ∧ rawZ B = 1)).card
      let NU : Finset (Fin 14) → ℕ := fun U =>
        ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
          ∃ A B, P = {A, B} ∧ Disjoint A B ∧ rawZ A = -1 ∧ rawZ B = -1)).card
      let MU : Finset (Fin 14) → ℕ := fun U =>
        ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
          ∃ A B, P = {A, B} ∧ Disjoint A B ∧
            ((rawZ A = 1 ∧ rawZ B = -1) ∨ (rawZ A = -1 ∧ rawZ B = 1)))).card
      (∀ U ∈ U10, mU U ≤ 4) ∧
      (∀ U ∈ U10, (U ∩ D).Nonempty → mU U ≤ 3) ∧
      (∑ U ∈ U10, mU U) = 1008 ∧
      38 ≤ (∑ v : Fin 14, Nat.choose (N.filter (fun A => v ∈ A)).card 2) ∧
      240 ≤ (∑ U ∈ U10, Nat.choose (mU U) 2) ∧
      117 ≤ (U10.filter (fun U => mU U = 0)).card ∧
      (∀ U ∈ U10, PU U + NU U = MU U ∧ 2 * NU U + MU U ≤ mU U ∧ PU U + 3 * NU U ≤ mU U) ∧
      (∀ A ∈ N, ∀ B ∈ N, Disjoint A B → ∃ C ∈ N, C ≠ A ∧ C ≠ B ∧ C ⊆ A ∪ B) ∧
      (∀ A ∈ N, ∀ B ∈ N, Disjoint A B → ((A ∪ B) ∩ D).Nonempty → mU (A ∪ B) = 3 ∧ PU (A ∪ B) = 0) ∧
      (∀ A ∈ N, ∀ B ∈ N, Disjoint A B → mU (A ∪ B) = 3 →
        ∀ C ∈ N, C ≠ A → C ≠ B → C ⊆ A ∪ B → rawZ ((A ∪ B) \ C) = 1) := by
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  intro hbranchB hfac
  have hbranchB' : ∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
      defectDeg f i = 0 → defectDeg f j = 0 → defectDeg f k = 0 →
      ¬ (pairSlack f i j = 0 ∧ pairSlack f i k = 0) := by
    intro i j k hij hik hjk hi hj hk hcl
    apply hbranchB i j k hij hik hjk hi hj hk
    rw [sol_rawPS_eq f hdeg i j, sol_rawPS_eq f hdeg i k]; exact hcl
  have hfac' : ∀ v : Fin 14, ∃ T ∈ subsetsLe5, coeffSlack f T ≠ 0 ∧ v ∈ T := by
    intro v; obtain ⟨T, hTm, hcs, hv⟩ := hfac v
    have hT5 : T.card ≤ 5 := (Finset.mem_filter.mp hTm).2
    refine ⟨T, hTm, ?_, hv⟩
    rwa [sol_rawCS_eq f hdeg hT5] at hcs
  have hmain := s2_eq_90_branchB_fac_weight10_capacity_obstruction_raw f hdeg h0 h1 hsd hs2 hbranchB' hfac'
  dsimp only at hmain
  have hNeq : (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter
      (fun T => (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = -1) =
      (Finset.powersetCard 5 (Finset.univ : Finset (Fin 14))).filter (fun T => zCoeff f T = -1) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs, h5⟩, hz⟩ => ⟨⟨hs, h5⟩, by rwa [← sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩,
           fun ⟨⟨hs, h5⟩, hz⟩ => ⟨⟨hs, h5⟩, by rwa [sol_rawZ_eq f hdeg (by omega : T.card ≤ 5)]⟩⟩
  have hPU_eq : ∀ U : Finset (Fin 14),
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ A, if x a then (-1 : ℤ) else 1)) / 1024 = 1 ∧
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ B, if x a then (-1 : ℤ) else 1)) / 1024 = 1)) =
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧ zCoeff f A = 1 ∧ zCoeff f B = 1)) := by
    intro U; ext P; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hA1, hB1⟩
      have hA5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_self A {B}))).2
      have hB5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))).2
      exact ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, by rwa [← sol_rawZ_eq f hdeg (by omega : A.card ≤ 5)],
        by rwa [← sol_rawZ_eq f hdeg (by omega : B.card ≤ 5)]⟩
    · rintro ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hA1, hB1⟩
      have hA5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_self A {B}))).2
      have hB5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))).2
      exact ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, by rwa [sol_rawZ_eq f hdeg (by omega : A.card ≤ 5)],
        by rwa [sol_rawZ_eq f hdeg (by omega : B.card ≤ 5)]⟩
  have hNU_eq : ∀ U : Finset (Fin 14),
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ A, if x a then (-1 : ℤ) else 1)) / 1024 = -1 ∧
          (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ B, if x a then (-1 : ℤ) else 1)) / 1024 = -1)) =
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧ zCoeff f A = -1 ∧ zCoeff f B = -1)) := by
    intro U; ext P; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hA1, hB1⟩
      have hA5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_self A {B}))).2
      have hB5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))).2
      exact ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, by rwa [← sol_rawZ_eq f hdeg (by omega : A.card ≤ 5)],
        by rwa [← sol_rawZ_eq f hdeg (by omega : B.card ≤ 5)]⟩
    · rintro ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hA1, hB1⟩
      have hA5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_self A {B}))).2
      have hB5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))).2
      exact ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, by rwa [sol_rawZ_eq f hdeg (by omega : A.card ≤ 5)],
        by rwa [sol_rawZ_eq f hdeg (by omega : B.card ≤ 5)]⟩
  have hMU_eq : ∀ U : Finset (Fin 14),
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧
          (((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ A, if x a then (-1 : ℤ) else 1)) / 1024 = 1 ∧
            (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ B, if x a then (-1 : ℤ) else 1)) / 1024 = -1) ∨
           ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ A, if x a then (-1 : ℤ) else 1)) / 1024 = -1 ∧
            (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ B, if x a then (-1 : ℤ) else 1)) / 1024 = 1)))) =
      ((Finset.powersetCard 2 (Finset.powersetCard 5 U)).filter (fun P =>
        ∃ A B, P = {A, B} ∧ Disjoint A B ∧
          ((zCoeff f A = 1 ∧ zCoeff f B = -1) ∨ (zCoeff f A = -1 ∧ zCoeff f B = 1)))) := by
    intro U; ext P; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hor⟩
      have hA5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_self A {B}))).2
      have hB5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))).2
      rw [sol_rawZ_eq f hdeg (by omega : A.card ≤ 5), sol_rawZ_eq f hdeg (by omega : B.card ≤ 5)] at hor
      exact ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hor⟩
    · rintro ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hor⟩
      have hA5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_self A {B}))).2
      have hB5 := (Finset.mem_powersetCard.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))).2
      rw [← sol_rawZ_eq f hdeg (by omega : A.card ≤ 5), ← sol_rawZ_eq f hdeg (by omega : B.card ≤ 5)] at hor
      exact ⟨⟨hPsub, hP2⟩, A, B, rfl, hdj, hor⟩
  rw [hNeq]
  simp_rw [hPU_eq, hNU_eq, hMU_eq]
  rcases hmain with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
  refine ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', ?_⟩
  intro A hA B hB hdj hm3 C hC hCA hCB hCsub
  have hA5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  have hB5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  have hC5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).2
  have hsd5 : ((A ∪ B) \ C).card ≤ 5 := by
    rw [Finset.card_sdiff_of_subset hCsub, Finset.card_union_of_disjoint hdj, hA5, hB5, hC5]
  rw [sol_rawZ_eq f hdeg hsd5]
  exact h10' A hA B hB hdj hm3 C hC hCA hCB hCsub

theorem s2_eq_91_no_clean_pair_full_anomaly_bounds :
    ∀ f : BooleanFun 14, polyDegree f ≤ 5 →
      f (fun _ => false) = false →
      (∀ k : Fin 14, f (fun m => decide (m = k)) = true) →
      (∀ x : Fin 14 → Bool, f (fun k => !x k) = !(f x)) →
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        (Finset.univ.filter (fun i : Fin 14 => x i = true)).card = 2 ∧ f x = true)).card = 91 →
      let rawZ : Finset (Fin 14) → ℤ := fun T =>
        (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024
      let rawCS : Finset (Fin 14) → ℤ := fun T =>
        if T.card = 1 then (rawZ T - 1) * (rawZ T - 2)
        else if T.card = 2 ∨ T.card = 3 then rawZ T * (rawZ T + 1)
        else if T.card = 4 ∨ T.card = 5 then rawZ T * (rawZ T - 1)
        else 0
      let rawPS : Fin 14 → Fin 14 → ℤ := fun u v =>
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5 ∧ u ∈ T ∧ v ∈ T), rawCS T
      (∀ i j : Fin 14, i ≠ j → rawPS i j ≠ 0) →
      let Sle5 := (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)
      let p : ℕ := (Sle5.filter (fun T => T.card = 5 ∧ rawZ T = 2)).card
      let n3 : ℕ := (Sle5.filter (fun T => T.card = 3 ∧ rawCS T = 2)).card
      let n1 : ℕ := (Sle5.filter (fun T => T.card = 1 ∧ rawCS T = 2)).card
      let h5 : ℕ := (Sle5.filter (fun T => T.card = 5 ∧ 6 ≤ rawCS T)).card
      let h3 : ℕ := (Sle5.filter (fun T => T.card = 3 ∧ 6 ≤ rawCS T)).card
      let h1c : ℕ := (Sle5.filter (fun T => T.card = 1 ∧ 6 ≤ rawCS T)).card
      5 * p + 7 * n3 + 10 * n1 + 20 * h5 + 27 * h3 + 30 * h1c ≤ 49 ∧
      p ≤ 9 ∧ n3 ≤ 7 ∧ n1 ≤ 4 ∧ h1c + h3 + h5 ≤ 2 := by
  intro f hdeg h0 h1 hsd hs2
  dsimp only
  intro hno_clean
  have hno_clean' : ∀ i j : Fin 14, i ≠ j → pairSlack f i j ≠ 0 := by
    intro i j hij; have h := hno_clean i j hij; rwa [sol_rawPS_eq f hdeg i j] at h
  have hmain := s2_eq_91_no_clean_pair_full_anomaly_bounds_raw f hdeg h0 h1 hsd hs2 hno_clean'
  dsimp only at hmain
  have heq_p : ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
      (fun T => T.card = 5 ∧ (∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 = 2) =
      subsetsLe5.filter (fun T => T.card = 5 ∧ zCoeff f T = 2) := by
    ext T; simp only [subsetsLe5, Finset.mem_filter]; constructor
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [← sol_rawZ_eq f hdeg hT.2]⟩
    · rintro ⟨hT, h5, hz⟩; exact ⟨hT, h5, by rwa [sol_rawZ_eq f hdeg hT.2]⟩
  have heq_cs_eq : ∀ k : ℕ,
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => T.card = k ∧
          (if T.card = 1 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 - 1) * ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 - 2)
           else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) * ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 + 1)
           else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) * ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 - 1)
           else 0) = 2) =
      subsetsLe5.filter (fun T => T.card = k ∧ coeffSlack f T = 2) := by
    intro k; ext T; simp only [subsetsLe5, Finset.mem_filter]; constructor
    · rintro ⟨hT, hk, hcs⟩; exact ⟨hT, hk, by rwa [← sol_rawCS_eq f hdeg hT.2]⟩
    · rintro ⟨hT, hk, hcs⟩; exact ⟨hT, hk, by rwa [sol_rawCS_eq f hdeg hT.2]⟩
  have heq_cs_ge : ∀ k : ℕ,
      ((Finset.univ : Finset (Finset (Fin 14))).filter (fun T => T.card ≤ 5)).filter
        (fun T => T.card = k ∧
          6 ≤ (if T.card = 1 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 - 1) * ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 - 2)
           else if T.card = 2 ∨ T.card = 3 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) * ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 + 1)
           else if T.card = 4 ∨ T.card = 5 then ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024) * ((∑ x : Fin 14 → Bool, (if f x then (-1 : ℤ) else 1) * (∏ a ∈ T, if x a then (-1 : ℤ) else 1)) / 1024 - 1)
           else 0)) =
      subsetsLe5.filter (fun T => T.card = k ∧ 6 ≤ coeffSlack f T) := by
    intro k; ext T; simp only [subsetsLe5, Finset.mem_filter]; constructor
    · rintro ⟨hT, hk, hcs⟩; exact ⟨hT, hk, by rwa [← sol_rawCS_eq f hdeg hT.2]⟩
    · rintro ⟨hT, hk, hcs⟩; exact ⟨hT, hk, by rwa [sol_rawCS_eq f hdeg hT.2]⟩
  rw [heq_p, heq_cs_eq 3, heq_cs_eq 1, heq_cs_ge 5, heq_cs_ge 3, heq_cs_ge 1]
  exact hmain

end DegreeSensitivity
