"""
Generate lean-m4/DegreeSensitivity/WeightedD12No3x5_2x9.lean from
work/tier11-d12/d12_3x5_2x9_exact_4duals.json with zero transcription errors.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT_PATH = ROOT / "work" / "tier11-d12" / "d12_3x5_2x9_exact_4duals.json"
OUT_LEAN = ROOT / "lean-m4" / "DegreeSensitivity" / "WeightedD12No3x5_2x9.lean"


def fmt_weight_fn(name: str, wdict: dict[str, int]) -> str:
    lines = [f"private def {name} : ℕ → ℕ → ℤ"]
    for kl, val in sorted(wdict.items(), key=lambda kv: tuple(map(int, kv[0].split(",")))):
        k, l = map(int, kl.split(","))
        lines.append(f"  | {k}, {l} => {val}")
    lines.append("  | _, _ => 0")
    return "\n".join(lines)


def fmt_block_table(name_lam: str, name_k: str, blocks: list, D_lam: int) -> tuple[str, str, int]:
    lines_lam = [f"private def {name_lam} : ℕ → ℕ → ℤ"]
    lines_k = [f"private def {name_k} : ℕ → ℕ → ℕ"]
    tot_cost_scaled = 0
    for a, b, step, N_ab, _S_ab, lam_str, k_int, cost_str in blocks:
        lam = Fraction(lam_str)
        lam_num_f = lam * D_lam
        assert lam_num_f.denominator == 1, f"{name_lam} ({a},{b}): {lam} * {D_lam} not int"
        lam_num = int(lam_num_f)
        # Verify exact integer band condition:
        # (2*k - 1) * step * D_lam <= |lam_num| <= (2*k + 1) * step * D_lam
        lo_band = (2 * k_int - 1) * step * D_lam if k_int > 0 else 0
        hi_band = (2 * k_int + 1) * step * D_lam
        assert lo_band <= abs(lam_num) <= hi_band
        cost_scaled = N_ab * step * (k_int * abs(lam_num) - step * D_lam * k_int * k_int)
        assert Fraction(cost_scaled, D_lam) == Fraction(cost_str)
        tot_cost_scaled += cost_scaled
        lines_lam.append(f"  | {a}, {b} => {lam_num}")
        lines_k.append(f"  | {a}, {b} => {k_int}")
    lines_lam.append("  | _, _ => 0")
    lines_k.append("  | _, _ => 0")
    return "\n".join(lines_lam), "\n".join(lines_k), tot_cost_scaled


def main() -> None:
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    d1 = data["dual1_S30_le_9"]
    d2 = data["dual2_S02_le_35"]
    d3 = data["dual3_S19_le_2"]
    d4 = data["dual4_final_kill"]

    w1_code = fmt_weight_fn("dual1W", d1["c_L_weights"])
    w2_code = fmt_weight_fn("dual2W", d2["W_int"])
    w3_code = fmt_weight_fn("dual3W", d3["W_int"])
    w4_code = fmt_weight_fn("dual4W", d4["W_int"])

    lam2_code, k2_code, cost2 = fmt_block_table("dual2Lam", "dual2K", d2["blocks"], 128)
    lam3_code, k3_code, cost3 = fmt_block_table("dual3Lam", "dual3K", d3["blocks"], 1024)
    lam4_code, k4_code, cost4 = fmt_block_table("dual4Lam", "dual4K", d4["blocks"], 256)

    # Verify exact integer contradictions!
    # Dual 2: M_W=16, D_lam=128 => Q=8; lhs_lb=19796; Q*lhs_lb - cost2 > 128 * 1024
    assert 8 * d2["lhs_lb_scaled"] - cost2 > 128 * 1024
    # Dual 3: M_W=32, D_lam=1024 => Q=32; lhs_lb=38511; Q*lhs_lb - cost3 > 1024 * 1024
    assert 32 * d3["lhs_lb_scaled"] - cost3 > 1024 * 1024
    # Dual 4: M_W=32, D_lam=256 => Q=8; lhs_lb=41376; Q*lhs_lb - cost4 > 256 * 1024
    assert 8 * d4["lhs_lb_scaled"] - cost4 > 256 * 1024
    # Double check krawD12 identity matching Lean's `krawD12 n a k = sum_r (-1)^r C(a,r) C(n-a, k-r)`!
    def krawD12(n: int, a: int, k: int) -> int:
        return sum(((-1) ** r) * math.comb(a, r) * math.comb(n - a, k - r) for r in range(a + 1) if r <= k)
    for label, cert, Q_val, D_val in [("d2", d2, 8, 128), ("d3", d3, 32, 1024), ("d4", d4, 8, 256)]:
        W = {tuple(map(int, k.split(","))): v for k, v in cert["W_int"].items()}
        blks = {(b[0], b[1]): int(Fraction(b[5]) * D_val) for b in cert["blocks"]}
        for (a, b), ln in blks.items():
            s = sum(W.get((k, l), 0) * krawD12(5, a, k) * krawD12(9, b, l) for k in range(6) for l in range(10))
            assert Q_val * s == 32 * ln, f"{label} mismatch at ({a},{b}): {Q_val}*{s} != 32*{ln}"
    W1 = {tuple(map(int, k.split(","))): v for k, v in d1["c_L_weights"].items()}
    for a in range(5):
        for b in range(7):
            if 3 * a + 2 * b <= 12:
                s = sum(W1.get((k, l), 0) * krawD12(5, a, k) * krawD12(9, b, l) for k in range(6) for l in range(10))
                assert s == 0, f"d1 mismatch at ({a},{b}): {s}"
    print("ALL 4 Lean krawD12 identities verified 100% exact!")
    print(f"Dual 2 exact integer check: {8 * d2['lhs_lb_scaled']} - {cost2} = {8 * d2['lhs_lb_scaled'] - cost2} > {128 * 1024}")
    print(f"Dual 3 exact integer check: {32 * d3['lhs_lb_scaled']} - {cost3} = {32 * d3['lhs_lb_scaled'] - cost3} > {1024 * 1024}")
    print(f"Dual 4 exact integer check: {8 * d4['lhs_lb_scaled']} - {cost4} = {8 * d4['lhs_lb_scaled'] - cost4} > {256 * 1024}")

    lean_src = r'''module

public import DegreeSensitivity.SupportExtensionAndD8Reduction

@[expose] public section

/-!
# Unconditional Pure-Integer Lean 4 No-Go for `D = 12, w = (3^a, 2^b)` (`a ≥ 5, b ≥ 9`) (`M1 → M4` Upgrade)

Self-contained, solver-free, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) upgrading the **last remaining
`M1` two-block configuration** `D = 12, w = (3^5, 2^9)` (and by coordinate restriction the entire
infinite parametric family `w = (3^a, 2^b)` for all `a ≥ 5, b ≥ 9`) to 3-kernel `M4`:

Proof chain (ONLY 4 compact pure-integer duals, `nnz ∈ {{18, 19, 20}}`, zero MILP, zero SAT):
1. **Dual 1 (Plain bi-graded Krawtchouk–Farkas, `nnz = 20`)**:
   Forces `3095660 * L(3, 0) ≥ -28498620`, i.e., `S_(3,0) ≤ 2972761 / 309566 < 10`, hence
   `S_(3,0) ≤ 9` (`L(3, 0) ≥ -8`).
2. **Dual 2 (Support-Extension Granular Parseval, `nnz = 19`, `D = 128`)**:
   Under `S_(0,2) ≤ 35` (`L(0, 2) ≥ -34`), yields `128 * 1024 = 131072 ≥ __D2_LB__`,
   contradiction! Hence `S_(0,2) = 36` (`L(0, 2) = -36`).
3. **Dual 3 (Support-Extension Granular Parseval, `nnz = 18`, `D = 1024`)**:
   Under `S_(1,9) ≤ 2` (`L(1, 9) ≥ 1`), yields `1024 * 1024 = 1048576 ≥ __D3_LB__`,
   contradiction! Hence `S_(1,9) ≥ 3` (`L(1, 9) ≤ -1`).
4. **Dual 4 (Support-Extension Granular Parseval, `nnz = 18`, `D = 256`)**:
   Combining `L(3, 0) ≥ -8`, `L(0, 2) = -36`, and `L(1, 9) ≤ -1`, yields
   `256 * 1024 = 262144 ≥ __D4_LB__`, contradiction!
-/

namespace DegreeSensitivity

open scoped BigOperators
open MvPolynomial

/-! ### Part 1: Bi-Graded `(5, 9)` Coordinates, Weighted Degree `≤ 12`, and Granular Walsh Coefficients -/

private def heavyCard14 (U : Finset (Fin 14)) : ℕ :=
  (U.filter (fun i : Fin 14 => i.val < 5)).card

private def lightCard14 (U : Finset (Fin 14)) : ℕ :=
  (U.filter (fun i : Fin 14 => 5 ≤ i.val)).card

private def wdeg14D12 (U : Finset (Fin 14)) : ℕ :=
  3 * heavyCard14 U + 2 * lightCard14 U

private lemma heavyCard14_add_lightCard14 (U : Finset (Fin 14)) :
    heavyCard14 U + lightCard14 U = U.card := by
  unfold heavyCard14 lightCard14
  have hpart : U = (U.filter (fun i : Fin 14 => i.val < 5)) ∪
      (U.filter (fun i : Fin 14 => 5 ≤ i.val)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hi; by_cases h : i.val < 5 <;> [left; right] <;> exact ⟨hi, by omega⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint (U.filter (fun i : Fin 14 => i.val < 5))
      (U.filter (fun i : Fin 14 => 5 ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2; omega
  conv_rhs => rw [hpart]
  exact (Finset.card_union_of_disjoint hdisj).symm

private lemma heavyCard14_le_five (U : Finset (Fin 14)) : heavyCard14 U ≤ 5 := by
  have hsub : U.filter (fun i : Fin 14 => i.val < 5) ⊆
      (Finset.univ : Finset (Fin 14)).filter (fun i : Fin 14 => i.val < 5) :=
    Finset.filter_subset_filter _ (Finset.subset_univ U)
  have hc : ((Finset.univ : Finset (Fin 14)).filter (fun i : Fin 14 => i.val < 5)).card = 5 := by decide
  calc heavyCard14 U ≤ _ := Finset.card_le_card hsub
    _ = 5 := hc

private lemma lightCard14_le_nine (U : Finset (Fin 14)) : lightCard14 U ≤ 9 := by
  have hsub : U.filter (fun i : Fin 14 => 5 ≤ i.val) ⊆
      (Finset.univ : Finset (Fin 14)).filter (fun i : Fin 14 => 5 ≤ i.val) :=
    Finset.filter_subset_filter _ (Finset.subset_univ U)
  have hc : ((Finset.univ : Finset (Fin 14)).filter (fun i : Fin 14 => 5 ≤ i.val)).card = 9 := by decide
  calc lightCard14 U ≤ _ := Finset.card_le_card hsub
    _ = 9 := hc

private lemma card_le_six_of_wdeg14D12_le (U : Finset (Fin 14)) (hU : wdeg14D12 U ≤ 12) :
    U.card ≤ 6 := by
  have h1 := heavyCard14_add_lightCard14 U
  unfold wdeg14D12 at hU; omega

/-- Exact support-extension step `2^(6 - m_max(a, b))` for `(3^5, 2^9)` at `D = 12`. -/
private def stepD12 (a b : ℕ) : ℤ :=
  if a = 0 then 1
  else if a ≤ 2 then 2
  else 4

private lemma stepD12_pos (a b : ℕ) : 0 < stepD12 a b := by
  unfold stepD12; split_ifs <;> omega

private lemma card_le_of_superset_wdeg12 (T U : Finset (Fin 14)) (hTU : T ⊆ U) (hU : wdeg14D12 U ≤ 12) :
    (stepD12 (heavyCard14 T) (lightCard14 T) : ℤ) ∣ (2 : ℤ) ^ (6 - U.card) := by
  have ha : heavyCard14 T ≤ heavyCard14 U := Finset.card_le_card (Finset.filter_subset_filter _ hTU)
  have hsum := heavyCard14_add_lightCard14 U
  unfold wdeg14D12 at hU
  unfold stepD12
  split_ifs with h0 h2
  · exact one_dvd _
  · have hU5 : U.card ≤ 5 := by omega
    have : (2 : ℤ) ^ 1 ∣ (2 : ℤ) ^ (6 - U.card) := pow_dvd_pow (2 : ℤ) (by omega)
    simpa using this
  · have hU4 : U.card ≤ 4 := by omega
    have : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ (6 - U.card) := pow_dvd_pow (2 : ℤ) (by omega)
    simpa using this

private def subsetsD12 : Finset (Finset (Fin 14)) :=
  (Finset.univ : Finset (Finset (Fin 14))).filter (fun T => wdeg14D12 T ≤ 12)

/-- Exact integer scaled Walsh coefficient `z_T = 32 * ĥ(T)` for `D = 12, w = (3^5, 2^9)`. -/
private def zCoeff14D12 (F : BooleanFun 14) (T : Finset (Fin 14)) : ℤ :=
  (if T = ∅ then (32 : ℤ) else 0) -
    (-1 : ℤ) ^ T.card *
      ∑ U ∈ subsetsD12.filter (fun U => T ⊆ U),
        (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U

/-- **Support-Extension Granularity for `D = 12, w = (3^5, 2^9)`**:
`stepD12 (|T_H|, |T_L|) ∣ zCoeff14D12 F T`. -/
private lemma stepD12_dvd_zCoeff14D12 (F : BooleanFun 14) {T : Finset (Fin 14)}
    (hT : T ∈ subsetsD12) :
    stepD12 (heavyCard14 T) (lightCard14 T) ∣ zCoeff14D12 F T := by
  by_cases hTe : T = ∅
  · subst hTe; simp [stepD12, heavyCard14]
  · unfold zCoeff14D12; rw [if_neg hTe, zero_sub]
    apply dvd_neg.mpr
    apply dvd_mul_of_dvd_right
    apply Finset.dvd_sum
    intro U hU
    have hUW : wdeg14D12 U ≤ 12 := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
    have hTU : T ⊆ U := (Finset.mem_filter.mp hU).2
    exact dvd_mul_of_dvd_left (card_le_of_superset_wdeg12 T U hTU hUW) _

private lemma sum_mobiusCoeff_wdeg12 (F : BooleanFun 14)
    (hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0)
    (x : Fin 14 → Bool) :
    ∑ U ∈ subsetsD12, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U =
      boolToInt (F x) := by
  have hrep := representsPoly_mobius F x
  change MvPolynomial.eval (fun i => boolToReal (x i))
    (multilinearPoly (fun S => (mobiusCoeff F S : ℝ))) = boolToReal (F x) at hrep
  rw [eval_multilinearPoly, boolToReal_eq_cast] at hrep
  have hR : ((∑ U ∈ subsetsD12, (if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U : ℤ) : ℝ) =
      (boolToInt (F x) : ℝ) := by
    rw [← hrep]; push_cast
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter (s := subsetsD12) (p := fun U => U ⊆ supportOf x)]
    have hsplit :
        ∑ U ∈ (supportOf x).powerset, (mobiusCoeff F U : ℝ) =
          ∑ U ∈ (supportOf x).powerset.filter (fun U => wdeg14D12 U ≤ 12), (mobiusCoeff F U : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro U hU hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      simp [hzero U (hnot hU)]
    rw [hsplit]
    apply Finset.sum_congr _ (fun U _ => by simp)
    ext U; simp [subsetsD12, Finset.mem_powerset, and_comm]
  exact Int.cast_injective hR

private lemma walsh_expansion_wdeg12 (F : BooleanFun 14)
    (hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0)
    (x : Fin 14 → Bool) :
    32 * hInt F x = ∑ T ∈ subsetsD12, zCoeff14D12 F T * walshSign T x := by
  have h1 : 32 * hInt F x = 32 - 64 * boolToInt (F x) := by unfold hInt; ring
  rw [h1, ← sum_mobiusCoeff_wdeg12 F hzero x, Finset.mul_sum]
  have h64 :
      ∑ U ∈ subsetsD12, 64 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U) =
      ∑ U ∈ subsetsD12,
        (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U *
          (∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * walshSign T x) := by
    apply Finset.sum_congr rfl; intro U hU
    have hwle : wdeg14D12 U ≤ 12 := (Finset.mem_filter.mp hU).2
    have hle : U.card ≤ 6 := card_le_six_of_wdeg14D12_le U hwle
    rw [← prod_one_sub_walsh_eq_sum, prod_one_sub_walsh_eq_indicator]
    have hp : (2 : ℤ) ^ (6 - U.card) * (2 : ℤ) ^ U.card = 64 := by
      rw [← pow_add, Nat.sub_add_cancel hle]; norm_num
    calc 64 * ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U)
        = ((2 : ℤ) ^ (6 - U.card) * (2 : ℤ) ^ U.card) *
          ((if U ⊆ supportOf x then (1 : ℤ) else 0) * mobiusCoeff F U) := by rw [hp]
      _ = (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U *
          ((2 : ℤ) ^ U.card * if U ⊆ supportOf x then (1 : ℤ) else 0) := by ring
  rw [h64]
  have hswap :
      ∑ U ∈ subsetsD12,
        (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U *
          (∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card * walshSign T x) =
      ∑ T ∈ subsetsD12,
        ((-1 : ℤ) ^ T.card *
          ∑ U ∈ subsetsD12.filter (fun U => T ⊆ U),
            (2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U) * walshSign T x := by
    calc
      _ = ∑ U ∈ subsetsD12, ∑ T ∈ subsetsD12,
            if T ⊆ U then
              ((2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U) * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := by
          apply Finset.sum_congr rfl; intro U hU
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext T; simp only [Finset.mem_powerset, Finset.mem_filter, subsetsD12, Finset.mem_univ, true_and]
          constructor
          · intro hTU
            have hUW : wdeg14D12 U ≤ 12 := (Finset.mem_filter.mp hU).2
            have ha : heavyCard14 T ≤ heavyCard14 U :=
              Finset.card_le_card (Finset.filter_subset_filter _ hTU)
            have hb : lightCard14 T ≤ lightCard14 U :=
              Finset.card_le_card (Finset.filter_subset_filter _ hTU)
            unfold wdeg14D12 at hUW ⊢; exact ⟨by omega, hTU⟩
          · exact fun ⟨_, hTU⟩ => hTU
      _ = ∑ T ∈ subsetsD12, ∑ U ∈ subsetsD12,
            if T ⊆ U then
              ((2 : ℤ) ^ (6 - U.card) * mobiusCoeff F U) * ((-1 : ℤ) ^ T.card * walshSign T x)
            else 0 := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro T _
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro U _; ring
  rw [hswap]
  have hemp : (∅ : Finset (Fin 14)) ∈ subsetsD12 := by
    simp [subsetsD12, wdeg14D12, heavyCard14, lightCard14]
  have hconst : (32 : ℤ) = ∑ T ∈ subsetsD12, (if T = ∅ then (32 : ℤ) else 0) * walshSign T x := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin 14))]
    · simp [walshSign]
    · intro T _ hne; simp [hne]
    · intro hnot; exact absurd hemp hnot
  conv_lhs => rw [hconst]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro T _; unfold zCoeff14D12; ring

private lemma parseval_wdeg12 (F : BooleanFun 14)
    (hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0) :
    ∑ T ∈ subsetsD12, (zCoeff14D12 F T) ^ 2 = 1024 := by
  have hlhs : ∑ x : Fin 14 → Bool, (32 * hInt F x) ^ 2 = 1024 * (2 : ℤ) ^ 14 := by
    have hsq : ∀ x : Fin 14 → Bool, (32 * hInt F x) ^ 2 = 1024 := by
      intro x; unfold hInt; cases F x <;> norm_num [boolToInt]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hrhs : ∑ x : Fin 14 → Bool, (32 * hInt F x) ^ 2 =
      (2 : ℤ) ^ 14 * ∑ T ∈ subsetsD12, (zCoeff14D12 F T) ^ 2 := by
    simp_rw [walsh_expansion_wdeg12 F hzero, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := subsetsD12)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T hT
    rw [Finset.sum_eq_single T]
    · have h1 : ∀ x : Fin 14 → Bool,
          zCoeff14D12 F T * walshSign T x * (zCoeff14D12 F T * walshSign T x) =
          zCoeff14D12 F T * zCoeff14D12 F T := by
        intro x
        have hws : walshSign T x * walshSign T x = 1 := by
          unfold walshSign; rw [← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one; intro i _; split_ifs <;> norm_num
        calc zCoeff14D12 F T * walshSign T x * (zCoeff14D12 F T * walshSign T x)
            = zCoeff14D12 F T * zCoeff14D12 F T * (walshSign T x * walshSign T x) := by ring
          _ = zCoeff14D12 F T * zCoeff14D12 F T := by rw [hws, mul_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; ring
    · intro U _ hUT
      have hfactor : ∀ x : Fin 14 → Bool,
          zCoeff14D12 F T * walshSign T x * (zCoeff14D12 F U * walshSign U x) =
          (zCoeff14D12 F T * zCoeff14D12 F U) * (walshSign T x * walshSign U x) := by intro x; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have horth := sum_walshSign_mul_eq_zero (n := 14) T U hUT.symm
      rw [horth, mul_zero]
    · intro hnot; exact absurd hT hnot
  linarith

/-! ### Part 2: Bi-Graded `(5, 9)` Krawtchouk Reciprocity & Layer-Sum Decomposition -/

private def krawD12 (n a k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (a + 1),
    (-1 : ℤ) ^ r * (Nat.choose a r : ℤ) * (Nat.choose (n - a) (k - r) : ℤ) *
      (if r ≤ k then (1 : ℤ) else 0)

private def layerSumD12 (F : BooleanFun 14) (k l : ℕ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin 14 → Bool =>
      heavyCard14 (supportOf x) = k ∧ lightCard14 (supportOf x) = l),
    hInt F x

private def blockSumD12 (F : BooleanFun 14) (a b : ℕ) : ℤ :=
  ∑ T ∈ subsetsD12.filter (fun T => heavyCard14 T = a ∧ lightCard14 T = b),
    zCoeff14D12 F T

private def blockEnergyD12 (F : BooleanFun 14) (a b : ℕ) : ℤ :=
  ∑ T ∈ subsetsD12.filter (fun T => heavyCard14 T = a ∧ lightCard14 T = b),
    (zCoeff14D12 F T) ^ 2

private lemma sum_layer_walshSign_d12 {n : ℕ} (T : Finset (Fin n)) (k : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (supportOf x).card = k), walshSign T x =
      krawD12 n T.card k := by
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
  rw [hpart]; unfold krawD12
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

private def splitH14 (x : Fin 14 → Bool) : Fin 5 → Bool := fun i => x ⟨i.val, by omega⟩
private def splitL14 (x : Fin 14 → Bool) : Fin 9 → Bool := fun j => x ⟨5 + j.val, by omega⟩
private def join14 (xh : Fin 5 → Bool) (xl : Fin 9 → Bool) : Fin 14 → Bool :=
  fun i => if h : i.val < 5 then xh ⟨i.val, h⟩ else xl ⟨i.val - 5, by omega⟩

private def projH14 (T : Finset (Fin 14)) : Finset (Fin 5) :=
  Finset.univ.filter (fun i : Fin 5 => (⟨i.val, by omega⟩ : Fin 14) ∈ T)

private def projL14 (T : Finset (Fin 14)) : Finset (Fin 9) :=
  Finset.univ.filter (fun j : Fin 9 => (⟨5 + j.val, by omega⟩ : Fin 14) ∈ T)

private lemma projH14_card (T : Finset (Fin 14)) : (projH14 T).card = heavyCard14 T := by
  unfold projH14 heavyCard14
  refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin 14)) ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
  · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg Fin.val hEq)
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huT, hult⟩
    exact ⟨⟨u.val, hult⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩, rfl⟩

private lemma projL14_card (T : Finset (Fin 14)) : (projL14 T).card = lightCard14 T := by
  unfold projL14 lightCard14
  refine Finset.card_bij (fun j _ => (⟨5 + j.val, by omega⟩ : Fin 14)) ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp hj).2, by omega⟩
  · intro j₁ _ j₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huT, huge⟩
    refine ⟨⟨u.val - 5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · convert huT using 1; ext; dsimp; omega
    · ext; dsimp; omega

private lemma walshSign_split14 (T : Finset (Fin 14)) (xh : Fin 5 → Bool) (xl : Fin 9 → Bool) :
    walshSign T (join14 xh xl) = walshSign (projH14 T) xh * walshSign (projL14 T) xl := by
  unfold walshSign
  have hpart : T = (T.filter (fun i : Fin 14 => i.val < 5)) ∪ (T.filter (fun i : Fin 14 => 5 ≤ i.val)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hi; by_cases h : i.val < 5 <;> [left; right] <;> exact ⟨hi, by omega⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint (T.filter (fun i : Fin 14 => i.val < 5)) (T.filter (fun i : Fin 14 => 5 ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj]
  congr 1
  · symm
    refine Finset.prod_bij (fun i _ => (⟨i.val, by omega⟩ : Fin 14)) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg Fin.val hEq)
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huT, hult⟩
      exact ⟨⟨u.val, hult⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩, rfl⟩
    · intro i _; simp [join14, i.isLt]
  · symm
    refine Finset.prod_bij (fun j _ => (⟨5 + j.val, by omega⟩ : Fin 14)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp hj).2, by omega⟩
    · intro j₁ _ j₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huT, huge⟩
      refine ⟨⟨u.val - 5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · convert huT using 1; ext; dsimp; omega
      · ext; dsimp; omega
    · intro j _; simp [join14]

private lemma sum_bi_layer_walshSign_14 (T : Finset (Fin 14)) (k l : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 14 → Bool =>
        heavyCard14 (supportOf x) = k ∧ lightCard14 (supportOf x) = l),
      walshSign T x =
    krawD12 5 (heavyCard14 T) k * krawD12 9 (lightCard14 T) l := by
  have hbij :
      ∑ x ∈ Finset.univ.filter (fun x : Fin 14 → Bool =>
          heavyCard14 (supportOf x) = k ∧ lightCard14 (supportOf x) = l),
        walshSign T x =
      ∑ p ∈ (Finset.univ.filter (fun xh : Fin 5 → Bool => (supportOf xh).card = k)) ×ˢ
            (Finset.univ.filter (fun xl : Fin 9 → Bool => (supportOf xl).card = l)),
        walshSign (projH14 T) p.1 * walshSign (projL14 T) p.2 := by
    refine Finset.sum_bij (fun x _ => (splitH14 x, splitL14 x)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hk, hl⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
      · have : supportOf (splitH14 x) = projH14 (supportOf x) := by ext i; simp [supportOf, splitH14, projH14]
        rw [this, projH14_card, hk]
      · have : supportOf (splitL14 x) = projL14 (supportOf x) := by ext j; simp [supportOf, splitL14, projL14]
        rw [this, projL14_card, hl]
    · intro x₁ _ x₂ _ hEq
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      funext i
      by_cases hi : i.val < 5
      · exact congrFun h1 ⟨i.val, hi⟩
      · have h := congrFun h2 ⟨i.val - 5, by omega⟩
        have heq : (⟨5 + (i.val - 5), by omega⟩ : Fin 14) = i := by ext; dsimp; omega
        simpa [splitL14, heq] using h
    · rintro ⟨xh, xl⟩ hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      refine ⟨join14 xh xl, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · have h1 : projH14 (supportOf (join14 xh xl)) = supportOf xh := by
            ext i; simp [projH14, supportOf, join14, i.isLt]
          rw [← projH14_card, h1, hp.1.2]
        · have h2 : projL14 (supportOf (join14 xh xl)) = supportOf xl := by
            ext j; simp [projL14, supportOf, join14]
          rw [← projL14_card, h2, hp.2.2]
      · ext i
        · simp [splitH14, join14, i.isLt]
        · simp [splitL14, join14]
    · intro x _
      have hrec : join14 (splitH14 x) (splitL14 x) = x := by
        funext i; unfold join14 splitH14 splitL14
        split_ifs with h
        · rfl
        · congr 1; ext; dsimp; omega
      conv_lhs => rw [← hrec]
      exact walshSign_split14 T (splitH14 x) (splitL14 x)
  rw [hbij, Finset.sum_product, ← Finset.sum_mul_sum]
  rw [sum_layer_walshSign_d12, sum_layer_walshSign_d12, projH14_card, projL14_card]

private lemma card_bi_layer_14 (k l : ℕ) :
    (Finset.univ.filter (fun x : Fin 14 → Bool =>
      heavyCard14 (supportOf x) = k ∧ lightCard14 (supportOf x) = l)).card =
    Nat.choose 5 k * Nat.choose 9 l := by
  have h := sum_bi_layer_walshSign_14 (∅ : Finset (Fin 14)) k l
  have hws : ∀ x : Fin 14 → Bool, walshSign (∅ : Finset (Fin 14)) x = 1 := fun _ => by simp [walshSign]
  simp_rw [hws, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hk0 : krawD12 5 (heavyCard14 ∅) k = (Nat.choose 5 k : ℤ) := by simp [krawD12, heavyCard14]
  have hl0 : krawD12 9 (lightCard14 ∅) l = (Nat.choose 9 l : ℤ) := by simp [krawD12, lightCard14]
  rw [hk0, hl0] at h
  exact_mod_cast h

private lemma card_block_d12 (a b : ℕ) (hab : 3 * a + 2 * b ≤ 12) :
    (subsetsD12.filter (fun T => heavyCard14 T = a ∧ lightCard14 T = b)).card =
    Nat.choose 5 a * Nat.choose 9 b := by
  have hbij :
      (subsetsD12.filter (fun T => heavyCard14 T = a ∧ lightCard14 T = b)).card =
      (Finset.univ.filter (fun x : Fin 14 → Bool =>
        heavyCard14 (supportOf x) = a ∧ lightCard14 (supportOf x) = b)).card := by
    refine Finset.card_bij (fun T _ => indicator T) ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨_, ha, hb⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [supportOf_indicator]; exact ⟨ha, hb⟩⟩
    · intro T₁ _ T₂ _ hEq
      have := congrArg supportOf hEq; simpa only [supportOf_indicator] using this
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨ha, hb⟩
      refine ⟨supportOf x, ?_, indicator_supportOf x⟩
      rw [Finset.mem_filter, subsetsD12, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, by unfold wdeg14D12; omega⟩, ha, hb⟩
  rw [hbij, card_bi_layer_14]

/-- Exact bi-graded Krawtchouk expansion of `32 * L(k, l)` in terms of `blockSumD12 F a b`. -/
private lemma thirtytwo_mul_layerSumD12 (F : BooleanFun 14)
    (hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0)
    (k l : ℕ) :
    32 * layerSumD12 F k l =
      ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
        if 3 * a + 2 * b ≤ 12 then
          krawD12 5 a k * krawD12 9 b l * blockSumD12 F a b
        else 0 := by
  unfold layerSumD12
  rw [Finset.mul_sum]
  simp_rw [walsh_expansion_wdeg12 F hzero]
  rw [Finset.sum_comm]
  have hT : ∀ T ∈ subsetsD12,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 14 → Bool =>
          heavyCard14 (supportOf x) = k ∧ lightCard14 (supportOf x) = l),
        zCoeff14D12 F T * walshSign T x =
      krawD12 5 (heavyCard14 T) k * krawD12 9 (lightCard14 T) l * zCoeff14D12 F T := by
    intro T _
    rw [← Finset.mul_sum, sum_bi_layer_walshSign_14]; ring
  rw [Finset.sum_congr rfl hT]
  -- Partition `subsetsD12` by `(heavyCard14 T, lightCard14 T)`
  have hpart :
      ∑ T ∈ subsetsD12, krawD12 5 (heavyCard14 T) k * krawD12 9 (lightCard14 T) l * zCoeff14D12 F T =
      ∑ p ∈ (Finset.range 5) ×ˢ (Finset.range 7),
        ∑ T ∈ subsetsD12.filter (fun T => (heavyCard14 T, lightCard14 T) = p),
          krawD12 5 p.1 k * krawD12 9 p.2 l * zCoeff14D12 F T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (heavyCard14 T, lightCard14 T))
      (t := (Finset.range 5) ×ˢ (Finset.range 7))]
    · apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro T hT
      have hp := (Finset.mem_filter.mp hT).2
      have h1 : heavyCard14 T = p.1 := congrArg Prod.fst hp
      have h2 : lightCard14 T = p.2 := congrArg Prod.snd hp
      rw [h1, h2]
    · intro T hT
      have hW : wdeg14D12 T ≤ 12 := (Finset.mem_filter.mp hT).2
      unfold wdeg14D12 at hW
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
  rw [hpart, Finset.sum_product]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hab : 3 * a + 2 * b ≤ 12
  · rw [if_pos hab, ← Finset.mul_sum]
    congr 1; unfold blockSumD12
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T; simp [Prod.mk.injEq]
  · rw [if_neg hab]
    have hemp : subsetsD12.filter (fun T => (heavyCard14 T, lightCard14 T) = (a, b)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro T hT hEq
      have hW : wdeg14D12 T ≤ 12 := (Finset.mem_filter.mp hT).2
      have h1 : heavyCard14 T = a := congrArg Prod.fst hEq
      have h2 : lightCard14 T = b := congrArg Prod.snd hEq
      unfold wdeg14D12 at hW; omega
    rw [hemp, Finset.sum_empty]

/-- Exact Krawtchouk reciprocity identity `C(n,a) * K_k(a) = C(n,k) * K_a(k)` for `n ∈ {{5, 9}}`. -/
private lemma kraw_recip_5 (a k : ℕ) (ha : a ≤ 5) (hk : k ≤ 5) :
    (Nat.choose 5 a : ℤ) * krawD12 5 a k = (Nat.choose 5 k : ℤ) * krawD12 5 k a := by
  revert a k; decide

private lemma kraw_recip_9 (a k : ℕ) (ha : a ≤ 9) (hk : k ≤ 9) :
    (Nat.choose 9 a : ℤ) * krawD12 9 a k = (Nat.choose 9 k : ℤ) * krawD12 9 k a := by
  revert a k; decide

private lemma layerSumD12_bounds (F : BooleanFun 14) (k l : ℕ) :
    -((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ) ≤ layerSumD12 F k l ∧
    layerSumD12 F k l ≤ ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ) := by
  unfold layerSumD12
  set S := Finset.univ.filter (fun x : Fin 14 → Bool =>
    heavyCard14 (supportOf x) = k ∧ lightCard14 (supportOf x) = l)
  have hcard : (S.card : ℤ) = ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ) := by
    exact_mod_cast card_bi_layer_14 k l
  constructor
  · have hlb : ∑ _x ∈ S, (-1 : ℤ) ≤ ∑ x ∈ S, hInt F x := by
      apply Finset.sum_le_sum; intro x _; unfold hInt; cases F x <;> norm_num [boolToInt]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at hlb; linarith
  · have hub : ∑ x ∈ S, hInt F x ≤ ∑ _x ∈ S, (1 : ℤ) := by
      apply Finset.sum_le_sum; intro x _; unfold hInt; cases F x <;> norm_num [boolToInt]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hub; linarith

private lemma layerSumD12_even_parity (F : BooleanFun 14) (k l : ℕ) :
    ∃ s : ℤ, 0 ≤ s ∧ s ≤ ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ) ∧
      layerSumD12 F k l = ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ) - 2 * s := by
  set S := Finset.univ.filter (fun x : Fin 14 → Bool =>
    heavyCard14 (supportOf x) = k ∧ lightCard14 (supportOf x) = l)
  refine ⟨((S.filter (fun x => F x = true)).card : ℤ), Nat.cast_nonneg _, ?_, ?_⟩
  · have hle : (S.filter (fun x => F x = true)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hc := card_bi_layer_14 k l
    exact_mod_cast le_trans hle (le_of_eq hc)
  · unfold layerSumD12
    have hrew : ∀ x : Fin 14 → Bool, hInt F x = 1 - 2 * (if F x = true then (1 : ℤ) else 0) := by
      intro x; unfold hInt; cases F x <;> rfl
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : (S.card : ℤ) = ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ) := by
      exact_mod_cast card_bi_layer_14 k l
    rw [hc]

private lemma layerSumD12_base_locks (F : BooleanFun 14)
    (hF0 : F (fun _ => false) = false)
    (hF1 : ∀ i : Fin 14, F (fun j => decide (j = i)) = true) :
    layerSumD12 F 0 0 = 1 ∧ layerSumD12 F 1 0 = -5 ∧ layerSumD12 F 0 1 = -9 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold layerSumD12
    have hflt : Finset.univ.filter (fun x : Fin 14 → Bool =>
        heavyCard14 (supportOf x) = 0 ∧ lightCard14 (supportOf x) = 0) = {{fun _ => false}} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have hc : (supportOf x).card = 0 := by have := heavyCard14_add_lightCard14 (supportOf x); omega
        have he : supportOf x = ∅ := Finset.card_eq_zero.mp hc
        funext i; cases hxi : x i
        · rfl
        · exfalso; have : i ∈ supportOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          rw [he] at this; exact Finset.notMem_empty i this
      · rintro rfl; have he : supportOf (fun _ : Fin 14 => false) = ∅ := by ext i; simp [supportOf]
        rw [he]; simp [heavyCard14, lightCard14]
    rw [hflt, Finset.sum_singleton, hInt, hF0]; rfl
  · unfold layerSumD12
    have hall : ∀ x ∈ Finset.univ.filter (fun x : Fin 14 → Bool =>
        heavyCard14 (supportOf x) = 1 ∧ lightCard14 (supportOf x) = 0), hInt F x = -1 := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hc : (supportOf x).card = 1 := by have := heavyCard14_add_lightCard14 (supportOf x); omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      have hx_eq : x = fun j => decide (j = i) := by
        funext j; have hm : j ∈ supportOf x ↔ j = i := by rw [hi, Finset.mem_singleton]
        simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        cases hxj : x j <;> simp_all
      rw [hx_eq, hInt, hF1 i]; rfl
    rw [Finset.sum_congr rfl hall, Finset.sum_const, card_bi_layer_14 1 0]; norm_num
  · unfold layerSumD12
    have hall : ∀ x ∈ Finset.univ.filter (fun x : Fin 14 → Bool =>
        heavyCard14 (supportOf x) = 0 ∧ lightCard14 (supportOf x) = 1), hInt F x = -1 := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hc : (supportOf x).card = 1 := by have := heavyCard14_add_lightCard14 (supportOf x); omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      have hx_eq : x = fun j => decide (j = i) := by
        funext j; have hm : j ∈ supportOf x ↔ j = i := by rw [hi, Finset.mem_singleton]
        simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        cases hxj : x j <;> simp_all
      rw [hx_eq, hInt, hF1 i]; rfl
    rw [Finset.sum_congr rfl hall, Finset.sum_const, card_bi_layer_14 0 1]; norm_num

/-! ### Part 3: Universal Integer Quadratic Granular Energy Lemma & Dual Evaluator -/

/-- For any integer multiple `z = step * m` (`step > 0`), `D > 0`, `lam : ℤ`, and `k : ℕ`
satisfying `(2k - 1) * step * D ≤ |lam| ≤ (2k + 1) * step * D`:
`D * z^2 ≥ lam * z - step * (k * |lam| - step * D * k^2)`. -/
private lemma granular_quad_lb (step D : ℤ) (hstep : 0 < step) (hD : 0 < D)
    (lam : ℤ) (k : ℕ)
    (hlo : (2 * (k : ℤ) - 1) * step * D ≤ |lam|)
    (hhi : |lam| ≤ (2 * (k : ℤ) + 1) * step * D)
    (m : ℤ) :
    lam * (step * m) - step * ((k : ℤ) * |lam| - step * D * (k : ℤ) ^ 2) ≤ D * (step * m) ^ 2 := by
  by_cases hsign : 0 ≤ lam
  · rw [abs_of_nonneg hsign] at hlo hhi ⊢
    have hfac :
        D * (step * m) ^ 2 - (lam * (step * m) - step * ((k : ℤ) * lam - step * D * (k : ℤ) ^ 2)) =
        step * ((m - (k : ℤ)) * (D * step * (m + (k : ℤ)) - lam)) := by ring
    have hnn : 0 ≤ (m - (k : ℤ)) * (D * step * (m + (k : ℤ)) - lam) := by
      rcases lt_trichotomy m (k : ℤ) with hlt | rfl | hgt
      · have h1 : m - (k : ℤ) ≤ -1 := by omega
        have h2 : m + (k : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
        have h3 : D * step * (m + (k : ℤ)) ≤ D * step * (2 * (k : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith)
        nlinarith
      · simp
      · have h1 : 1 ≤ m - (k : ℤ) := by omega
        have h2 : 2 * (k : ℤ) + 1 ≤ m + (k : ℤ) := by omega
        have h3 : D * step * (2 * (k : ℤ) + 1) ≤ D * step * (m + (k : ℤ)) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith)
        nlinarith
    nlinarith
  · push Not at hsign
    rw [abs_of_neg hsign] at hlo hhi ⊢
    have hfac :
        D * (step * m) ^ 2 - (lam * (step * m) - step * ((k : ℤ) * (-lam) - step * D * (k : ℤ) ^ 2)) =
        step * (((-m) - (k : ℤ)) * (D * step * ((-m) + (k : ℤ)) - (-lam))) := by ring
    have hnn : 0 ≤ ((-m) - (k : ℤ)) * (D * step * ((-m) + (k : ℤ)) - (-lam)) := by
      rcases lt_trichotomy (-m) (k : ℤ) with hlt | heq | hgt
      · have h1 : (-m) - (k : ℤ) ≤ -1 := by omega
        have h2 : (-m) + (k : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
        have h3 : D * step * ((-m) + (k : ℤ)) ≤ D * step * (2 * (k : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith)
        nlinarith
      · rw [heq]; simp
      · have h1 : 1 ≤ (-m) - (k : ℤ) := by omega
        have h2 : 2 * (k : ℤ) + 1 ≤ (-m) + (k : ℤ) := by omega
        have h3 : D * step * (2 * (k : ℤ) + 1) ≤ D * step * ((-m) + (k : ℤ)) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith)
        nlinarith
    nlinarith

private lemma parseval_partition_blocks (F : BooleanFun 14)
    (hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0) :
    ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
      (if 3 * a + 2 * b ≤ 12 then blockEnergyD12 F a b else 0) = 1024 := by
  rw [← parseval_wdeg12 F hzero]
  symm
  have hpart :
      ∑ T ∈ subsetsD12, (zCoeff14D12 F T) ^ 2 =
      ∑ p ∈ (Finset.range 5) ×ˢ (Finset.range 7),
        ∑ T ∈ subsetsD12.filter (fun T => (heavyCard14 T, lightCard14 T) = p),
          (zCoeff14D12 F T) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (heavyCard14 T, lightCard14 T))
      (t := (Finset.range 5) ×ˢ (Finset.range 7))]
    intro T hT
    have hW : wdeg14D12 T ≤ 12 := (Finset.mem_filter.mp hT).2
    unfold wdeg14D12 at hW
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  rw [hpart, Finset.sum_product]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hab : 3 * a + 2 * b ≤ 12
  · rw [if_pos hab]; unfold blockEnergyD12
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T; simp [Prod.mk.injEq]
  · rw [if_neg hab]
    have hemp : subsetsD12.filter (fun T => (heavyCard14 T, lightCard14 T) = (a, b)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro T hT hEq
      have hW : wdeg14D12 T ≤ 12 := (Finset.mem_filter.mp hT).2
      have h1 : heavyCard14 T = a := congrArg Prod.fst hEq
      have h2 : lightCard14 T = b := congrArg Prod.snd hEq
      unfold wdeg14D12 at hW; omega
    rw [hemp, Finset.sum_empty]

private lemma linear_dual_to_blocks (F : BooleanFun 14)
    (hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0)
    (W : ℕ → ℕ → ℤ) (Q : ℤ) (lamNum : ℕ → ℕ → ℤ)
    (hmatch : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      Q * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
            W k l * krawD12 5 a k * krawD12 9 b l) = 32 * lamNum a b) :
    Q * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * layerSumD12 F k l) =
      ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
        if 3 * a + 2 * b ≤ 12 then lamNum a b * blockSumD12 F a b else 0 := by
  have h32 : 32 * (Q * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * layerSumD12 F k l)) =
      32 * (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
        if 3 * a + 2 * b ≤ 12 then lamNum a b * blockSumD12 F a b else 0) := by
    have hlhs :
        32 * (Q * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * layerSumD12 F k l)) =
        Q * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * (32 * layerSumD12 F k l)) := by
      rw [show 32 * (Q * ∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * layerSumD12 F k l) =
          Q * (32 * ∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * layerSumD12 F k l) by ring]
      congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    rw [hlhs]
    simp_rw [thirtytwo_mul_layerSumD12 F hzero]
    -- Swap sums `(k, l)` and `(a, b)`
    have hswap :
        ∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
          W k l * (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
            if 3 * a + 2 * b ≤ 12 then krawD12 5 a k * krawD12 9 b l * blockSumD12 F a b else 0) =
        ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
          if 3 * a + 2 * b ≤ 12 then
            (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * krawD12 5 a k * krawD12 9 b l) *
              blockSumD12 F a b
          else 0 := by
      have h1 : ∀ k l,
          W k l * (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
            if 3 * a + 2 * b ≤ 12 then krawD12 5 a k * krawD12 9 b l * blockSumD12 F a b else 0) =
          ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
            if 3 * a + 2 * b ≤ 12 then W k l * krawD12 5 a k * krawD12 9 b l * blockSumD12 F a b else 0 := by
        intro k l; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      -- Pull `∑ b` out of `∑ k, ∑ l`
      have h2 : ∀ k,
          ∑ l ∈ Finset.range 10, ∑ b ∈ Finset.range 7,
            (if 3 * a + 2 * b ≤ 12 then W k l * krawD12 5 a k * krawD12 9 b l * blockSumD12 F a b else 0) =
          ∑ b ∈ Finset.range 7, ∑ l ∈ Finset.range 10,
            (if 3 * a + 2 * b ≤ 12 then W k l * krawD12 5 a k * krawD12 9 b l * blockSumD12 F a b else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : 3 * a + 2 * b ≤ 12
      · simp only [if_pos hab, Finset.sum_mul]
      · simp [if_neg hab]
    rw [hswap, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b hb
    by_cases hab : 3 * a + 2 * b ≤ 12
    · rw [if_pos hab, if_pos hab]
      have hm := hmatch a ha b hb hab
      calc Q * ((∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * krawD12 5 a k * krawD12 9 b l) *
            blockSumD12 F a b)
          = (Q * ∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * krawD12 5 a k * krawD12 9 b l) *
            blockSumD12 F a b := by ring
        _ = 32 * lamNum a b * blockSumD12 F a b := by rw [hm]
        _ = 32 * (lamNum a b * blockSumD12 F a b) := by ring
    · simp [if_neg hab]
  linarith

private lemma eval_granular_dual (F : BooleanFun 14)
    (hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0)
    (W : ℕ → ℕ → ℤ) (D_lam Q : ℤ) (hD : 0 < D_lam)
    (lamNum : ℕ → ℕ → ℤ) (kVal : ℕ → ℕ → ℕ)
    (hmatch : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      Q * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
            W k l * krawD12 5 a k * krawD12 9 b l) = 32 * lamNum a b)
    (hband : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (2 * (kVal a b : ℤ) - 1) * stepD12 a b * D_lam ≤ |lamNum a b| ∧
      |lamNum a b| ≤ (2 * (kVal a b : ℤ) + 1) * stepD12 a b * D_lam) :
    Q * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * layerSumD12 F k l) -
      (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
        if 3 * a + 2 * b ≤ 12 then
          ((Nat.choose 5 a * Nat.choose 9 b : ℕ) : ℤ) * stepD12 a b *
            ((kVal a b : ℤ) * |lamNum a b| - stepD12 a b * D_lam * (kVal a b : ℤ) ^ 2)
        else 0) ≤
    D_lam * 1024 := by
  rw [linear_dual_to_blocks F hzero W Q lamNum hmatch]
  rw [← parseval_partition_blocks F hzero, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro a ha
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro b hb
  by_cases hab : 3 * a + 2 * b ≤ 12
  · rw [if_pos hab, if_pos hab, if_pos hab]
    unfold blockSumD12 blockEnergyD12
    set B := subsetsD12.filter (fun T => heavyCard14 T = a ∧ lightCard14 T = b)
    have hcard : (B.card : ℤ) = ((Nat.choose 5 a * Nat.choose 9 b : ℕ) : ℤ) := by
      exact_mod_cast card_block_d12 a b hab
    have hsum_cost :
        ((Nat.choose 5 a * Nat.choose 9 b : ℕ) : ℤ) * stepD12 a b *
          ((kVal a b : ℤ) * |lamNum a b| - stepD12 a b * D_lam * (kVal a b : ℤ) ^ 2) =
        ∑ _T ∈ B, stepD12 a b * ((kVal a b : ℤ) * |lamNum a b| - stepD12 a b * D_lam * (kVal a b : ℤ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    rw [hsum_cost, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTsub, hTa, hTb⟩
    have hdvd := stepD12_dvd_zCoeff14D12 F hTsub
    rw [hTa, hTb] at hdvd
    rcases hdvd with ⟨m, hm⟩
    rw [hm]
    rcases hband a ha b hb hab with ⟨hlo, hhi⟩
    exact granular_quad_lb (stepD12 a b) D_lam (stepD12_pos a b) hD (lamNum a b) (kVal a b) hlo hhi m
  · simp [if_neg hab]

/-! ### Part 4: Exact Pure-Integer Dual Tables (`Dual 1` .. `Dual 4`) -/

__W1__

__W2__

__LAM2__

__K2__

__W3__

__LAM3__

__K3__

__W4__

__LAM4__

__K4__

private lemma dual1_orth :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (1 : ℤ) * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
        dual1W k l * krawD12 5 a k * krawD12 9 b l) = 32 * (0 : ℤ) := by
  decide

private lemma dual2_match :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (8 : ℤ) * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
        dual2W k l * krawD12 5 a k * krawD12 9 b l) = 32 * dual2Lam a b := by
  decide

private lemma dual2_band :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (2 * (dual2K a b : ℤ) - 1) * stepD12 a b * 128 ≤ |dual2Lam a b| ∧
      |dual2Lam a b| ≤ (2 * (dual2K a b : ℤ) + 1) * stepD12 a b * 128 := by
  decide

private lemma dual3_match :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (32 : ℤ) * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
        dual3W k l * krawD12 5 a k * krawD12 9 b l) = 32 * dual3Lam a b := by
  decide

private lemma dual3_band :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (2 * (dual3K a b : ℤ) - 1) * stepD12 a b * 1024 ≤ |dual3Lam a b| ∧
      |dual3Lam a b| ≤ (2 * (dual3K a b : ℤ) + 1) * stepD12 a b * 1024 := by
  decide

private lemma dual4_match :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (8 : ℤ) * (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
        dual4W k l * krawD12 5 a k * krawD12 9 b l) = 32 * dual4Lam a b := by
  decide

private lemma dual4_band :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 7, 3 * a + 2 * b ≤ 12 →
      (2 * (dual4K a b : ℤ) - 1) * stepD12 a b * 256 ≤ |dual4Lam a b| ∧
      |dual4Lam a b| ≤ (2 * (dual4K a b : ℤ) + 1) * stepD12 a b * 256 := by
  decide

private lemma dual2_cost_eval :
    (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
      if 3 * a + 2 * b ≤ 12 then
        ((Nat.choose 5 a * Nat.choose 9 b : ℕ) : ℤ) * stepD12 a b *
          ((dual2K a b : ℤ) * |dual2Lam a b| - stepD12 a b * 128 * (dual2K a b : ℤ) ^ 2)
      else 0) = __COST2__ := by
  decide

private lemma dual3_cost_eval :
    (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
      if 3 * a + 2 * b ≤ 12 then
        ((Nat.choose 5 a * Nat.choose 9 b : ℕ) : ℤ) * stepD12 a b *
          ((dual3K a b : ℤ) * |dual3Lam a b| - stepD12 a b * 1024 * (dual3K a b : ℤ) ^ 2)
      else 0) = __COST3__ := by
  decide

private lemma dual4_cost_eval :
    (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 7,
      if 3 * a + 2 * b ≤ 12 then
        ((Nat.choose 5 a * Nat.choose 9 b : ℕ) : ℤ) * stepD12 a b *
          ((dual4K a b : ℤ) * |dual4Lam a b| - stepD12 a b * 256 * (dual4K a b : ℤ) ^ 2)
      else 0) = __COST4__ := by
  decide

private lemma weighted_sum_lb (F : BooleanFun 14) (W : ℕ → ℕ → ℤ) (lo hi : ℕ → ℕ → ℤ)
    (hlo : ∀ k ∈ Finset.range 6, ∀ l ∈ Finset.range 10, lo k l ≤ layerSumD12 F k l)
    (hhi : ∀ k ∈ Finset.range 6, ∀ l ∈ Finset.range 10, layerSumD12 F k l ≤ hi k l) :
    (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
      if 0 ≤ W k l then W k l * lo k l else W k l * hi k l) ≤
    ∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, W k l * layerSumD12 F k l := by
  apply Finset.sum_le_sum; intro k hk
  apply Finset.sum_le_sum; intro l hl
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_left (hlo k hk l hl) hw
  · push Not at hw
    exact mul_le_mul_of_nonpos_left (hhi k hk l hl) (le_of_lt hw)

/-! ### Part 5: End-to-End No-Go Theorems (`D = 12, w = (3^5, 2^9)` and `w = (3^a, 2^b)`) -/

/-- **Unconditional Pure-Integer `M4` No-Go for `D = 12, w = (3^5, 2^9)`**:
No normalized, origin-sensitive Boolean function `F : {{0,1}}^14 → {{0,1}}` admits a real
multivariate polynomial representation of weighted degree `≤ 12` under weights `(3^5, 2^9)`. -/
theorem weighted_d12_no_3_5_2_9_poly_raw :
    ¬ ∃ (F : BooleanFun 14) (P : MvPolynomial (Fin 14) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin 14, (if i.val < 5 then 3 else 2) * m i) ≤ 12) ∧
      (∀ x : Fin 14 → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) ∧
      F (fun _ => false) = false ∧
      (∀ i : Fin 14, F (fun j => decide (j = i)) = true) := by
  rintro ⟨F, P, hwdeg, hrep, hF0, hF1⟩
  have hrep' : ∀ x : Fin 14 → Bool,
      MvPolynomial.eval (fun i => boolToReal (x i)) P = boolToReal (F x) := by
    intro x; simpa only [boolToReal] using hrep x
  have hzero : ∀ U : Finset (Fin 14), 12 < wdeg14D12 U → mobiusCoeff F U = 0 := by
    intro U hU
    have hU' : 12 < ∑ i ∈ U, (if i.val < 5 then 3 else 2) := by
      have hpart : U = (U.filter (fun i : Fin 14 => i.val < 5)) ∪
          (U.filter (fun i : Fin 14 => 5 ≤ i.val)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hi; by_cases h : i.val < 5 <;> [left; right] <;> exact ⟨hi, by omega⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hdisj : Disjoint (U.filter (fun i : Fin 14 => i.val < 5))
          (U.filter (fun i : Fin 14 => 5 ≤ i.val)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      conv_rhs => rw [hpart]
      rw [Finset.sum_union hdisj]
      have h1 : ∑ i ∈ U.filter (fun i : Fin 14 => i.val < 5), (if i.val < 5 then 3 else 2) =
          3 * heavyCard14 U := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_filter.mp hi).2]),
          Finset.sum_const, smul_eq_mul, heavyCard14]; ring
      have h2 : ∑ i ∈ U.filter (fun i : Fin 14 => 5 ≤ i.val), (if i.val < 5 then 3 else 2) =
          2 * lightCard14 U := by
        rw [Finset.sum_congr rfl (fun i hi => by have := (Finset.mem_filter.mp hi).2; rw [if_neg (by omega)]),
          Finset.sum_const, smul_eq_mul, lightCard14]; ring
      rw [h1, h2]; exact hU
    exact mobiusCoeff_eq_zero_of_wdeg_gt (fun i : Fin 14 => if i.val < 5 then 3 else 2) F P hwdeg hrep' hU'
  rcases layerSumD12_base_locks F hF0 hF1 with ⟨hL00, hL10, hL01⟩
  -- Step 1: Dual 1 proves `L(3, 0) ≥ -8` (i.e., `S_(3,0) ≤ 9`).
  have hL30 : -8 ≤ layerSumD12 F 3 0 := by
    have hsum0 := linear_dual_to_blocks F hzero dual1W 1 (fun _ _ => 0) dual1_orth
    simp only [one_mul, zero_mul, ite_self, Finset.sum_const_zero] at hsum0
    -- Write `3095660 * L(3, 0) = ∑_{{(k,l) ≠ (3,0)}} dual1W k l * L(k, l)`
    let lo1 : ℕ → ℕ → ℤ := fun k l =>
      if k = 0 ∧ l = 0 then 1
      else if k = 1 ∧ l = 0 then -5
      else if k = 0 ∧ l = 1 then -9
      else -((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
    let hi1 : ℕ → ℕ → ℤ := fun k l =>
      if k = 0 ∧ l = 0 then 1
      else if k = 1 ∧ l = 0 then -5
      else if k = 0 ∧ l = 1 then -9
      else ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
    let dual1W' : ℕ → ℕ → ℤ := fun k l => if k = 3 ∧ l = 0 then 0 else dual1W k l
    have hsplit :
        ∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, dual1W' k l * layerSumD12 F k l =
        3095660 * layerSumD12 F 3 0 := by
      have hdiff :
          (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, dual1W k l * layerSumD12 F k l) -
          (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10, dual1W' k l * layerSumD12 F k l) =
          -3095660 * layerSumD12 F 3 0 := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 3]
        · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
          · simp [dual1W', dual1W]
          · intro l _ hl0; simp [dual1W', hl0]
          · intro h0; simp at h0
        · intro k _ hk3; rw [← Finset.sum_sub_distrib]; apply Finset.sum_eq_zero; intro l _; simp [dual1W', hk3]
        · intro h3; simp at h3
      linarith
    have hlb := weighted_sum_lb F dual1W' lo1 hi1
      (fun k _ l _ => by
        dsimp only [lo1]; split_ifs with h1 h2 h3
        · rw [h1.1, h1.2, hL00]
        · rw [h2.1, h2.2, hL10]
        · rw [h3.1, h3.2, hL01]
        · exact (layerSumD12_bounds F k l).1)
      (fun k _ l _ => by
        dsimp only [hi1]; split_ifs with h1 h2 h3
        · rw [h1.1, h1.2, hL00]
        · rw [h2.1, h2.2, hL10]
        · rw [h3.1, h3.2, hL01]
        · exact (layerSumD12_bounds F k l).2)
    have heval1 : (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
        if 0 ≤ dual1W' k l then dual1W' k l * lo1 k l else dual1W' k l * hi1 k l) = -28498620 := by
      decide
    rw [heval1, hsplit] at hlb
    rcases layerSumD12_even_parity F 3 0 with ⟨s, hs0, hs10, hsEq⟩
    norm_num at hs10 hsEq
    omega
  -- Step 2: Dual 2 proves `L(0, 2) = -36` (i.e., `S_(0,2) = 36`).
  have hL02 : layerSumD12 F 0 2 = -36 := by
    rcases layerSumD12_even_parity F 0 2 with ⟨s, hs0, hs36, hsEq⟩
    norm_num at hs36 hsEq
    by_contra hne
    have hge : -34 ≤ layerSumD12 F 0 2 := by omega
    have hg := eval_granular_dual F hzero dual2W 128 8 (by norm_num) dual2Lam dual2K dual2_match dual2_band
    rw [dual2_cost_eval] at hg
    let lo2 : ℕ → ℕ → ℤ := fun k l =>
      if k = 0 ∧ l = 0 then 1
      else if k = 1 ∧ l = 0 then -5
      else if k = 0 ∧ l = 1 then -9
      else if k = 0 ∧ l = 2 then -34
      else -((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
    let hi2 : ℕ → ℕ → ℤ := fun k l =>
      if k = 0 ∧ l = 0 then 1
      else if k = 1 ∧ l = 0 then -5
      else if k = 0 ∧ l = 1 then -9
      else ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
    have hlb := weighted_sum_lb F dual2W lo2 hi2
      (fun k _ l _ => by
        dsimp only [lo2]; split_ifs with h1 h2 h3 h4
        · rw [h1.1, h1.2, hL00]
        · rw [h2.1, h2.2, hL10]
        · rw [h3.1, h3.2, hL01]
        · rw [h4.1, h4.2]; exact hge
        · exact (layerSumD12_bounds F k l).1)
      (fun k _ l _ => by
        dsimp only [hi2]; split_ifs with h1 h2 h3
        · rw [h1.1, h1.2, hL00]
        · rw [h2.1, h2.2, hL10]
        · rw [h3.1, h3.2, hL01]
        · exact (layerSumD12_bounds F k l).2)
    have heval2 : (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
        if 0 ≤ dual2W k l then dual2W k l * lo2 k l else dual2W k l * hi2 k l) = __LHS2__ := by
      decide
    rw [heval2] at hlb
    linarith
  -- Step 3: Dual 3 proves `L(1, 9) ≤ -1` (i.e., `S_(1,9) ≥ 3`).
  have hL19 : layerSumD12 F 1 9 ≤ -1 := by
    rcases layerSumD12_even_parity F 1 9 with ⟨s, hs0, hs5, hsEq⟩
    norm_num at hs5 hsEq
    by_contra hlt
    have hge : 1 ≤ layerSumD12 F 1 9 := by omega
    have hg := eval_granular_dual F hzero dual3W 1024 32 (by norm_num) dual3Lam dual3K dual3_match dual3_band
    rw [dual3_cost_eval] at hg
    let lo3 : ℕ → ℕ → ℤ := fun k l =>
      if k = 0 ∧ l = 0 then 1
      else if k = 1 ∧ l = 0 then -5
      else if k = 0 ∧ l = 1 then -9
      else if k = 1 ∧ l = 9 then 1
      else -((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
    let hi3 : ℕ → ℕ → ℤ := fun k l =>
      if k = 0 ∧ l = 0 then 1
      else if k = 1 ∧ l = 0 then -5
      else if k = 0 ∧ l = 1 then -9
      else ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
    have hlb := weighted_sum_lb F dual3W lo3 hi3
      (fun k _ l _ => by
        dsimp only [lo3]; split_ifs with h1 h2 h3 h4
        · rw [h1.1, h1.2, hL00]
        · rw [h2.1, h2.2, hL10]
        · rw [h3.1, h3.2, hL01]
        · rw [h4.1, h4.2]; exact hge
        · exact (layerSumD12_bounds F k l).1)
      (fun k _ l _ => by
        dsimp only [hi3]; split_ifs with h1 h2 h3
        · rw [h1.1, h1.2, hL00]
        · rw [h2.1, h2.2, hL10]
        · rw [h3.1, h3.2, hL01]
        · exact (layerSumD12_bounds F k l).2)
    have heval3 : (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
        if 0 ≤ dual3W k l then dual3W k l * lo3 k l else dual3W k l * hi3 k l) = __LHS3__ := by
      decide
    rw [heval3] at hlb
    linarith
  -- Step 4: Dual 4 closes the contradiction (`262144 ≥ __D4_LB__`)!
  have hg4 := eval_granular_dual F hzero dual4W 256 8 (by norm_num) dual4Lam dual4K dual4_match dual4_band
  rw [dual4_cost_eval] at hg4
  let lo4 : ℕ → ℕ → ℤ := fun k l =>
    if k = 0 ∧ l = 0 then 1
    else if k = 1 ∧ l = 0 then -5
    else if k = 0 ∧ l = 1 then -9
    else if k = 3 ∧ l = 0 then -8
    else if k = 0 ∧ l = 2 then -36
    else -((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
  let hi4 : ℕ → ℕ → ℤ := fun k l =>
    if k = 0 ∧ l = 0 then 1
    else if k = 1 ∧ l = 0 then -5
    else if k = 0 ∧ l = 1 then -9
    else if k = 0 ∧ l = 2 then -36
    else if k = 1 ∧ l = 9 then -1
    else ((Nat.choose 5 k * Nat.choose 9 l : ℕ) : ℤ)
  have hlb4 := weighted_sum_lb F dual4W lo4 hi4
    (fun k _ l _ => by
      dsimp only [lo4]; split_ifs with h1 h2 h3 h4 h5
      · rw [h1.1, h1.2, hL00]
      · rw [h2.1, h2.2, hL10]
      · rw [h3.1, h3.2, hL01]
      · rw [h4.1, h4.2]; exact hL30
      · rw [h5.1, h5.2, hL02]
      · exact (layerSumD12_bounds F k l).1)
    (fun k _ l _ => by
      dsimp only [hi4]; split_ifs with h1 h2 h3 h4 h5
      · rw [h1.1, h1.2, hL00]
      · rw [h2.1, h2.2, hL10]
      · rw [h3.1, h3.2, hL01]
      · rw [h4.1, h4.2, hL02]
      · rw [h5.1, h5.2]; exact hL19
      · exact (layerSumD12_bounds F k l).2)
  have heval4 : (∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 10,
      if 0 ≤ dual4W k l then dual4W k l * lo4 k l else dual4W k l * hi4 k l) = __LHS4__ := by
    decide
  rw [heval4] at hlb4
  linarith

/-- **Parametric Infinite-Family `M4` No-Go for `D = 12, w = (3^a, 2^b)` (`a ≥ 5, b ≥ 9`)**:
By coordinate restriction (setting `a - 5` heavy and `b - 9` light coordinates to `false`),
NO normalized, origin-sensitive Boolean function `F : {{0,1}}^{{a + b}} → {{0,1}}` admits a real
multivariate polynomial representation of weighted degree `≤ 12` under weights `(3^a, 2^b)`. -/
theorem weighted_d12_no_3_a_2_b_poly_raw (a b : ℕ) (ha : 5 ≤ a) (hb : 9 ≤ b) :
    ¬ ∃ (F : BooleanFun (a + b)) (P : MvPolynomial (Fin (a + b)) ℝ),
      (∀ m ∈ P.support, (∑ i : Fin (a + b), (if i.val < a then 3 else 2) * m i) ≤ 12) ∧
      (∀ x : Fin (a + b) → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if F x then 1 else 0) ∧
      F (fun _ => false) = false ∧
      (∀ i : Fin (a + b), F (fun j => decide (j = i)) = true) := by
  classical
  rintro ⟨F, P, hwdeg, hrep, hF0, hF1⟩
  let ι : Fin 14 ↪ Fin (a + b) :=
    ⟨fun i => if i.val < 5 then ⟨i.val, by omega⟩ else ⟨a + (i.val - 5), by omega⟩, by
      intro i₁ i₂ hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      split_ifs at hv <;> (ext; omega)⟩
  let F14 : BooleanFun 14 := fun x =>
    F (fun j => if h : ∃ i : Fin 14, ι i = j then x (Classical.choose h) else false)
  let φ : Fin (a + b) → MvPolynomial (Fin 14) ℝ := fun j =>
    if h : ∃ i : Fin 14, ι i = j then MvPolynomial.X (Classical.choose h) else 0
  let Q : MvPolynomial (Fin 14) ℝ := MvPolynomial.bind₁ φ P
  apply weighted_d12_no_3_5_2_9_poly_raw
  refine ⟨F14, Q, ?_, ?_, ?_, ?_⟩
  · -- Weighted degree of `Q` under `(3^5, 2^9)` is `≤ 12`
    intro mon hmon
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
    have hmem := Finset.mem_biUnion.mp (MvPolynomial.support_sum (s := P.support) (f := fun m₀ =>
      MvPolynomial.C (P.coeff m₀) * ∏ j ∈ m₀.support, (φ j) ^ (m₀ j)) hmon)
    rcases hmem with ⟨m₀, hm₀, hmon_m₀⟩
    -- Notice: if any `j ∈ m₀.support` has `φ j = 0`, the product is 0 so `hmon_m₀` is impossible!
    have hall_img : ∀ j ∈ m₀.support, ∃ i : Fin 14, ι i = j := by
      intro j hj
      by_contra hnot
      have hφ0 : φ j = 0 := by simp [φ, hnot]
      have hpos : m₀ j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hp0 : (φ j) ^ (m₀ j) = 0 := by rw [hφ0, zero_pow hpos]
      have hprod0 : ∏ k ∈ m₀.support, (φ k) ^ (m₀ k) = 0 := Finset.prod_eq_zero hj hp0
      rw [hprod0, mul_zero] at hmon_m₀
      simp at hmon_m₀
    -- When all `j ∈ m₀.support` lie in `range ι`, `C (P.coeff m₀) * ∏ (X (ι⁻¹ j))^(m₀ j)` is a single monomial!
    have hmono_eq :
        MvPolynomial.C (P.coeff m₀) * ∏ j ∈ m₀.support, (φ j) ^ (m₀ j) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 14 => m₀ (ι i))) (P.coeff m₀) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      congr 1
      refine Finset.prod_bij (fun j hj => Classical.choose (hall_img j hj)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finsupp.mem_support_iff]
        have hspec := Classical.choose_spec (hall_img j hj)
        simpa [Finsupp.equivFunOnFinite, hspec] using Finsupp.mem_support_iff.mp hj
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := Classical.choose_spec (hall_img j₁ hj₁)
        have h2 := Classical.choose_spec (hall_img j₂ hj₂)
        rw [← h1, ← h2, hEq]
      · intro i hi
        rw [Finsupp.mem_support_iff] at hi
        have hmi : m₀ (ι i) ≠ 0 := by simpa [Finsupp.equivFunOnFinite] using hi
        refine ⟨ι i, Finsupp.mem_support_iff.mpr hmi, ?_⟩
        exact ι.injective (Classical.choose_spec (hall_img (ι i) (Finsupp.mem_support_iff.mpr hmi)))
      · intro j hj
        have hex := hall_img j hj
        have hspec := Classical.choose_spec hex
        simp only [φ, dif_pos hex, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk, hspec]
    rw [hmono_eq] at hmon_m₀
    have hmon_eq : mon = Finsupp.equivFunOnFinite.symm (fun i : Fin 14 => m₀ (ι i)) := by
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmon_m₀)
    rw [hmon_eq]
    have hwt : ∀ i : Fin 14, (if i.val < 5 then 3 else 2) = (if (ι i).val < a then 3 else 2) := by
      intro i; dsimp only [ι]; split_ifs <;> omega
    have hsum_eq :
        ∑ i : Fin 14, (if i.val < 5 then 3 else 2) *
          (Finsupp.equivFunOnFinite.symm (fun i : Fin 14 => m₀ (ι i))) i =
        ∑ j ∈ Finset.univ.map ι, (if j.val < a then 3 else 2) * m₀ j := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl; intro i _
      simp only [Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk, hwt i]
    rw [hsum_eq]
    exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (hwdeg m₀ hm₀)
  · intro x
    dsimp only [Q, F14]
    rw [MvPolynomial.eval_bind₁]
    have hfun : (fun j : Fin (a + b) => MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) (φ j)) =
        (fun j : Fin (a + b) =>
          if (if h : ∃ i : Fin 14, ι i = j then x (Classical.choose h) else false) then (1 : ℝ) else 0) := by
      funext j; dsimp only [φ]; split_ifs <;> simp
    rw [hfun]; exact hrep _
  · dsimp only [F14]
    have h0 : (fun j : Fin (a + b) => if h : ∃ i : Fin 14, ι i = j then false else false) = fun _ => false := by
      funext j; simp
    rw [h0, hF0]
  · intro i
    dsimp only [F14]
    have h1 : (fun j : Fin (a + b) =>
        if h : ∃ k : Fin 14, ι k = j then decide (Classical.choose h = i) else false) =
        fun j => decide (j = ι i) := by
      funext j
      by_cases h : ∃ k : Fin 14, ι k = j
      · rw [dif_pos h]
        have hspec := Classical.choose_spec h
        by_cases hc : Classical.choose h = i
        · subst hc; simp [hspec]
        · have hne : j ≠ ι i := fun heq => hc (ι.injective (hspec.trans heq))
          simp [hc, hne]
      · rw [dif_neg h]
        have hne : j ≠ ι i := fun heq => h ⟨i, heq.symm⟩
        simp [hne]
    rw [h1, hF1 (ι i)]

end DegreeSensitivity
'''
    lean_src = lean_src.replace("{{", "{").replace("}}", "}")
    for k, v in [
        ("__D2_LB__", str(8 * d2["lhs_lb_scaled"] - cost2)),
        ("__D3_LB__", str(32 * d3["lhs_lb_scaled"] - cost3)),
        ("__D4_LB__", str(8 * d4["lhs_lb_scaled"] - cost4)),
        ("__W1__", w1_code),
        ("__W2__", w2_code),
        ("__LAM2__", lam2_code),
        ("__K2__", k2_code),
        ("__W3__", w3_code),
        ("__LAM3__", lam3_code),
        ("__K3__", k3_code),
        ("__W4__", w4_code),
        ("__LAM4__", lam4_code),
        ("__K4__", k4_code),
        ("__COST2__", str(cost2)),
        ("__COST3__", str(cost3)),
        ("__COST4__", str(cost4)),
        ("__LHS2__", str(d2["lhs_lb_scaled"])),
        ("__LHS3__", str(d3["lhs_lb_scaled"])),
        ("__LHS4__", str(d4["lhs_lb_scaled"])),
    ]:
        lean_src = lean_src.replace(k, v)
    OUT_LEAN.write_text(lean_src, encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(lean_src.splitlines())} lines)")


if __name__ == "__main__":
    main()
