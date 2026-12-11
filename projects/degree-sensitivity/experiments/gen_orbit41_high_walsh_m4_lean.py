"""Generate `lean-m4/DegreeSensitivity/Orbit41HighWalshNoLift.lean` (Tier-12 M4):

Upgrades the Orbit #41 High-Walsh Farkas lift impossibility (formerly M2 in Tier-7)
to an end-to-end 3-kernel Lean 4 M4 theorem (`d5_orbit41_unique_delta_no_deg5_boolean_lift`):
  - No normalized, origin-sensitive, empty-defect, self-dual degree-<=5 Boolean function
    `F0 : BooleanFun 11` can be compatible with the unique Orbit #41 ternary cubic `Delta*`
    (i.e. `F0(y) + Delta*(y) in {0, 1}` for all `y in {0, 1}^11`).
  - Uses O(n 2^n) stage-by-stage butterfly witnesses (`fwhtStep`) so Lean 4, `nanoda`,
    and `con-ron` each verify all 11 FWHT stages in milliseconds with zero exponential
    let-expansion blowup, zero `sorry`, zero `native_decide`, and standard axioms only.
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT_PATH = ROOT / "work" / "tier7-delta" / "orbit41_unique_delta_farkas_cert.json"
OUT_LEAN = ROOT / "lean-m4" / "DegreeSensitivity" / "Orbit41HighWalshNoLift.lean"


def fwht_step(arr: list[int], k: int) -> list[int]:
    """Exact array mirror of `BitTree.fwhtStep k` on a depth-n bit-tree (0 = top bit, n-1 = bottom bit)."""
    n = len(arr)
    block = n >> k
    half = block >> 1
    out = [0] * n
    for base in range(0, n, block):
        for j in range(half):
            a = arr[base + j]
            b = arr[base + half + j]
            out[base + j] = a + b
            out[base + half + j] = a - b
    return out


def fwht(arr: list[int]) -> list[int]:
    cur = list(arr)
    depth = (len(arr)).bit_length() - 1
    for k in range(depth - 1, -1, -1):
        cur = fwht_step(cur, k)
    return cur


def subset_to_idx(S: list[int], n: int = 11) -> int:
    idx = 0
    for i in S:
        idx |= 1 << (n - 1 - i)
    return idx


def format_bittree(arr: list[int], depth: int, collapse_zero: bool = True) -> str:
    if len(arr) == 1:
        v = arr[0]
        return f"L ({v})" if v < 0 else f"L {v}"
    if collapse_zero and all(v == 0 for v in arr):
        return f"Z {depth}"
    mid = len(arr) // 2
    left = format_bittree(arr[:mid], depth - 1, collapse_zero=collapse_zero)
    right = format_bittree(arr[mid:], depth - 1, collapse_zero=collapse_zero)
    return f"N ({left}) ({right})"


def simulate_tree_step(tree: tuple, k: int):
    """Exact mirror of `BitTree.fwhtStep k` preserving `Z` compression."""
    tag = tree[0]
    if tag in ("Z", "L"):
        return tree
    _, l, r = tree
    if k == 0:
        return ("N", tree_add(l, r), tree_sub(l, r))
    return ("N", simulate_tree_step(l, k - 1), simulate_tree_step(r, k - 1))


def tree_add(t1: tuple, t2: tuple) -> tuple:
    if t1[0] == "Z":
        return t2
    if t2[0] == "Z":
        return t1
    if t1[0] == "L" and t2[0] == "L":
        return ("L", t1[1] + t2[1])
    return ("N", tree_add(t1[1], t2[1]), tree_add(t1[2], t2[2]))


def tree_sub(t1: tuple, t2: tuple) -> tuple:
    if t2[0] == "Z":
        return t1
    if t1[0] == "Z":
        if t2[0] == "L":
            return ("L", -t2[1])
        d = t1[1] - 1
        return ("N", tree_sub(("Z", d), t2[1]), tree_sub(("Z", d), t2[2]))
    if t1[0] == "L" and t2[0] == "L":
        return ("L", t1[1] - t2[1])
    return ("N", tree_sub(t1[1], t2[1]), tree_sub(t1[2], t2[2]))


def build_tree(arr: list[int], depth: int) -> tuple:
    if len(arr) == 1:
        return ("L", arr[0])
    if all(v == 0 for v in arr):
        return ("Z", depth)
    mid = len(arr) // 2
    return ("N", build_tree(arr[:mid], depth - 1), build_tree(arr[mid:], depth - 1))


def render_tree(tree: tuple) -> str:
    tag = tree[0]
    if tag == "Z":
        return f"Z {tree[1]}"
    if tag == "L":
        v = tree[1]
        return f"L ({v})" if v < 0 else f"L {v}"
    return f"N ({render_tree(tree[1])}) ({render_tree(tree[2])})"


def main() -> None:
    d = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    u1: list[int] = d["u1"]
    u3_nz: list[tuple[list[int], int]] = d["u3_nonzero"]
    c_hi_nz: list[tuple[list[int], int]] = d["high_walsh_coeffs_nz"]

    u_arr = [0] * 2048
    for i, val in enumerate(u1):
        u_arr[subset_to_idx([i])] = val
    for S, val in u3_nz:
        u_arr[subset_to_idx(S)] = val
    delta8 = fwht(u_arr)
    assert all(v in (-8, 0, 8) for v in delta8)

    c_arr = [0] * 2048
    for S, val in c_hi_nz:
        assert len(S) in (7, 9, 11)
        c_arr[subset_to_idx(S)] = val
    Y = fwht(c_arr)

    fixed_sum = 0
    free_abs_sum = 0
    for y in range(2048):
        w = y.bit_count()
        forced_h = None
        if w in (0, 9, 10):
            forced_h = 1
        elif w in (1, 2, 11):
            forced_h = -1
        if delta8[y] == 8:
            assert forced_h in (None, 1)
            forced_h = 1
        elif delta8[y] == -8:
            assert forced_h in (None, -1)
            forced_h = -1
        if forced_h is not None:
            fixed_sum += Y[y] * forced_h
        else:
            free_abs_sum += abs(Y[y])

    if fixed_sum < 0:
        c_arr = [-v for v in c_arr]
        Y = [-v for v in Y]
        fixed_sum = -fixed_sum
    assert fixed_sum == 8136 and free_abs_sum == 5080

    # Simulate exact BitTree.fwhtStep stages (k = 10, 9, ..., 0) so each stage is verified by `rfl`!
    u_stages = [build_tree(u_arr, 11)]
    for k in range(10, -1, -1):
        u_stages.append(simulate_tree_step(u_stages[-1], k))

    c_stages = [build_tree(c_arr, 11)]
    for k in range(10, -1, -1):
        c_stages.append(simulate_tree_step(c_stages[-1], k))

    # Build explicit stage definitions for U (only stages 0, 4, 8, 11 -> 3-stage groups? No, 1-step `rfl` is O(2048)!)
    # Let's emit all 11 single-step definitions (each rfl takes < 0.02s in Lean, nanoda, AND con-ron!).
    u_stage_defs = []
    u_stage_lemmas = []
    for idx in range(1, 12):
        k = 11 - idx
        prev_name = "orbit41UTree" if idx == 1 else f"orbit41U_s{idx - 1}"
        cur_name = "orbit41Delta8Tree" if idx == 11 else f"orbit41U_s{idx}"
        u_stage_defs.append(
            f"private def {cur_name} : BitTree 11 :=\n  open BitTree in\n  {render_tree(u_stages[idx])}"
        )
        u_stage_lemmas.append(
            f"private lemma orbit41U_step{idx} : BitTree.fwhtStep {k} {prev_name} = {cur_name} := rfl"
        )

    c_stage_defs = []
    c_stage_lemmas = []
    for idx in range(1, 12):
        k = 11 - idx
        prev_name = "orbit41CHiTree" if idx == 1 else f"orbit41C_s{idx - 1}"
        cur_name = "orbit41YTree" if idx == 11 else f"orbit41C_s{idx}"
        c_stage_defs.append(
            f"private def {cur_name} : BitTree 11 :=\n  open BitTree in\n  {render_tree(c_stages[idx])}"
        )
        c_stage_lemmas.append(
            f"private lemma orbit41C_step{idx} : BitTree.fwhtStep {k} {prev_name} = {cur_name} := rfl"
        )

    u1_terms = []
    for i, val in enumerate(u1):
        if val != 0:
            u1_terms.append(f"({val} : ℤ) * (if y {i} then -1 else 1)")
    u3_terms = []
    for (a, b, c), val in u3_nz:
        u3_terms.append(
            f"({val} : ℤ) * ((if y {a} then -1 else 1) * (if y {b} then -1 else 1) * (if y {c} then -1 else 1))"
        )
    delta8_formula = " +\n    ".join(u1_terms + u3_terms)

    u_tree_str = render_tree(u_stages[0])
    c_tree_str = render_tree(c_stages[0])
    u_defs_block = "\n\n".join(u_stage_defs)
    u_lemmas_block = "\n".join(u_stage_lemmas)
    c_defs_block = "\n\n".join(c_stage_defs)
    c_lemmas_block = "\n".join(c_stage_lemmas)

    lean_code = f"""module

public import DegreeSensitivity.AntipodalSpectralRigidity

@[expose] public section

/-!
# Orbit #41 High-Walsh Farkas Lift Impossibility (`D = 5, w = (2^1, 1^{{11}})`, Tier-12 `M4`)

Self-contained, pure-integer Lean 4 formalization (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) upgrading the Orbit #41
High-Walsh Farkas lift impossibility (`8136 > 5080`, i.e., `4068 > 2540` on the `y₀ = 0`
half-cube) from `M2` to 3-kernel Lean 4 `M4`.

Architecture:
1. Perfect binary trees `BitTree n` with structural Fast Walsh–Hadamard Transform `BitTree.fwht`,
   stage-by-stage linear butterfly `BitTree.fwhtStep` (proving `fwht t = fwhtAux n t`),
   direct sparse evaluation `BitTree.walshSum`, and exact algebraic evaluation `BitTree.fwht_eval`.
2. General Walsh orthogonality (`sum_hInt_mul_walshSign_eq_zero_of_lt`): for any `F : BooleanFun n`
   with `polyDegree F ≤ d` and any `T` with `d < T.card`, `∑ y, hInt F y * walshSign T y = 0`.
3. Exact 11-bit High-Walsh coefficient tree `orbit41CHiTree` (`382` nonzero odd coefficients of
   degrees `7, 9, 11`, `max |c| = 26`) and exact Orbit #41 cubic Fourier tree `orbit41UTree`
   (`31` nonzero coefficients), verified via 11 O(2048) `rfl` butterfly stages (zero kernel blowup)
   to give `fixedSum = 8136 > 5080 = freeAbsSum`, contradicting `∑ y, Y(y) * hInt F0 y = 0`.
-/

namespace DegreeSensitivity

open scoped BigOperators

/-! ### Part 1: Perfect Binary Trees & O(n 2^n) Structural Fast Walsh–Hadamard Transform -/

inductive BitTree : ℕ → Type
  | Z : (n : ℕ) → BitTree n
  | L : ℤ → BitTree 0
  | N : {{n : ℕ}} → BitTree n → BitTree n → BitTree (n + 1)

namespace BitTree

def eval : {{n : ℕ}} → BitTree n → (Fin n → Bool) → ℤ
  | _, Z _, _ => 0
  | _, L a, _ => a
  | _, N l r, y => if y 0 then r.eval (fun i => y i.succ) else l.eval (fun i => y i.succ)

def add : {{n : ℕ}} → BitTree n → BitTree n → BitTree n
  | _, Z _, t => t
  | _, t, Z _ => t
  | _, L a, L b => L (a + b)
  | _, N l1 r1, N l2 r2 => N (add l1 l2) (add r1 r2)

def sub : {{n : ℕ}} → BitTree n → BitTree n → BitTree n
  | _, t, Z _ => t
  | _, Z _, L b => L (-b)
  | n + 1, Z _, N l r => N (sub (Z n) l) (sub (Z n) r)
  | _, L a, L b => L (a - b)
  | _, N l1 r1, N l2 r2 => N (sub l1 l2) (sub r1 r2)

def fwht : {{n : ℕ}} → BitTree n → BitTree n
  | n, Z _ => Z n
  | _, L a => L a
  | _, N l r =>
    let fl := fwht l
    let fr := fwht r
    N (add fl fr) (sub fl fr)

/-- Single butterfly pass at bit depth `k` (`0` = root, `n - 1` = leaf level). -/
def fwhtStep : {{n : ℕ}} → ℕ → BitTree n → BitTree n
  | n, _, Z _ => Z n
  | _, _, L a => L a
  | _, 0, N l r => N (add l r) (sub l r)
  | _, k + 1, N l r => N (fwhtStep k l) (fwhtStep k r)

/-- Apply butterfly passes `k - 1, k - 2, ..., 0` sequentially. -/
def fwhtAux : {{n : ℕ}} → ℕ → BitTree n → BitTree n
  | _, 0, t => t
  | _, k + 1, t => fwhtAux k (fwhtStep k t)

private lemma fwhtAux_Z : ∀ {{n : ℕ}} (k : ℕ), fwhtAux k (Z n) = Z n
  | _, 0 => rfl
  | _, k + 1 => by simp only [fwhtAux, fwhtStep]; exact fwhtAux_Z k

private lemma fwhtAux_succ_N : ∀ {{n : ℕ}} (k : ℕ) (l r : BitTree n),
    fwhtAux (k + 1) (N l r) = fwhtStep 0 (N (fwhtAux k l) (fwhtAux k r))
  | _, 0, l, r => rfl
  | _, k + 1, l, r => by
    simp only [fwhtAux, fwhtStep]
    exact fwhtAux_succ_N k (fwhtStep k l) (fwhtStep k r)

lemma fwht_eq_fwhtAux : ∀ {{n : ℕ}} (t : BitTree n), fwht t = fwhtAux n t
  | n, Z _ => by simp [fwht, fwhtAux_Z]
  | 0, L a => rfl
  | n + 1, N l r => by
    rw [fwhtAux_succ_N, ← fwht_eq_fwhtAux l, ← fwht_eq_fwhtAux r]
    rfl

/-- Sparse direct Walsh evaluation (skips `Z` subtrees cleanly!). -/
def walshSum : {{n : ℕ}} → BitTree n → (Fin n → Bool) → ℤ
  | _, Z _, _ => 0
  | _, L a, _ => a
  | _, N l r, y => l.walshSum (fun i => y i.succ) + (if y 0 then (-1 : ℤ) else 1) * r.walshSum (fun i => y i.succ)

lemma eval_add : ∀ {{n : ℕ}} (t1 t2 : BitTree n) (y : Fin n → Bool),
    (add t1 t2).eval y = t1.eval y + t2.eval y
  | _, Z _, t, y => by simp [add, eval]
  | _, L a, Z _, y => by simp [add, eval]
  | _, N l r, Z _, y => by simp [add, eval]
  | _, L a, L b, y => by simp [add, eval]
  | _, N l1 r1, N l2 r2, y => by
    simp only [add, eval]
    cases y 0 <;> simp [eval_add]

lemma eval_sub : ∀ {{n : ℕ}} (t1 t2 : BitTree n) (y : Fin n → Bool),
    (sub t1 t2).eval y = t1.eval y - t2.eval y
  | _, Z _, Z _, y => by simp [sub, eval]
  | _, L a, Z _, y => by simp [sub, eval]
  | _, N l r, Z _, y => by simp [sub, eval]
  | _, Z _, L b, y => by simp [sub, eval]
  | n + 1, Z _, N l r, y => by
    simp only [sub, eval]
    cases hy : y 0
    · simp [eval_sub (Z n) l, eval]
    · simp [eval_sub (Z n) r, eval]
  | _, L a, L b, y => by simp [sub, eval]
  | _, N l1 r1, N l2 r2, y => by
    simp only [sub, eval]
    cases y 0 <;> simp [eval_sub]

lemma eval_fwht_eq_walshSum : ∀ {{n : ℕ}} (c : BitTree n) (y : Fin n → Bool),
    (fwht c).eval y = c.walshSum y
  | _, Z _, y => by simp [fwht, eval, walshSum]
  | 0, L a, y => by simp [fwht, eval, walshSum]
  | _ + 1, N l r, y => by
    simp only [fwht, eval, walshSum]
    cases hy0 : y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, eval_add, eval_fwht_eq_walshSum]
    · simp only [↓reduceIte, neg_mul, one_mul, eval_sub, eval_fwht_eq_walshSum, sub_eq_add_neg]

private def equiv_fin_succ_bool (n : ℕ) :
    (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    cases p; simp

private lemma sum_fin_succ_bool {{n : ℕ}} (g : (Fin (n + 1) → Bool) → ℤ) :
    ∑ v : Fin (n + 1) → Bool, g v =
      (∑ v : Fin n → Bool, g (Fin.cons false v)) +
      (∑ v : Fin n → Bool, g (Fin.cons true v)) := by
  rw [Fintype.sum_equiv (equiv_fin_succ_bool n) g (fun p => g (Fin.cons p.1 p.2))]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  · intro f
    have : Fin.cons (f 0) (fun i => f i.succ) = f := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    simp [equiv_fin_succ_bool, this]

lemma fwht_eval : ∀ {{n : ℕ}} (c : BitTree n) (y : Fin n → Bool),
    (fwht c).eval y =
      ∑ T : Fin n → Bool, c.eval T * (∏ i : Fin n, if T i && y i then (-1 : ℤ) else 1)
  | 0, Z _, y => by simp [fwht, eval]
  | _ + 1, Z _, y => by simp [fwht, eval]
  | 0, L a, y => by simp [fwht, eval]
  | n + 1, N l r, y => by
    simp only [fwht]
    rw [sum_fin_succ_bool]
    have hprod_f : ∀ T : Fin n → Bool,
        (∏ i : Fin (n + 1), if (Fin.cons (α := fun _ => Bool) false T i) && y i then (-1 : ℤ) else 1) =
          (∏ i : Fin n, if T i && y i.succ then (-1 : ℤ) else 1) := by
      intro T; rw [Fin.prod_univ_succ]; simp
    have hprod_t : ∀ T : Fin n → Bool,
        (∏ i : Fin (n + 1), if (Fin.cons (α := fun _ => Bool) true T i) && y i then (-1 : ℤ) else 1) =
          (if y 0 then (-1 : ℤ) else 1) * (∏ i : Fin n, if T i && y i.succ then (-1 : ℤ) else 1) := by
      intro T; rw [Fin.prod_univ_succ]; simp
    have hev_f : ∀ T : Fin n → Bool, (N l r).eval (Fin.cons (α := fun _ => Bool) false T) = l.eval T := by
      intro T; simp [eval]
    have hev_t : ∀ T : Fin n → Bool, (N l r).eval (Fin.cons (α := fun _ => Bool) true T) = r.eval T := by
      intro T; simp [eval]
    simp_rw [hev_f, hev_t, hprod_f, hprod_t]
    cases hy0 : y 0
    · simp only [eval, hy0, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [eval_add, fwht_eval l, fwht_eval r]
    · simp only [eval, hy0, ↓reduceIte, neg_mul, one_mul, mul_neg, Finset.sum_neg_distrib]
      rw [eval_sub, fwht_eval l, fwht_eval r, sub_eq_add_neg]

/-- Check that every nonzero leaf of `c` has Hamming weight (depth-`k` true count) `> d`. -/
def checkHighDeg (d : ℕ) : {{n : ℕ}} → ℕ → BitTree n → Bool
  | _, _, Z _ => true
  | _, w, L a => decide (a = 0 ∨ d < w)
  | _, w, N l r => checkHighDeg d w l && checkHighDeg d (w + 1) r

def popcount : {{n : ℕ}} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + popcount (fun i => v i.succ)

lemma popcount_eq_card : ∀ {{n : ℕ}} (v : Fin n → Bool),
    popcount v = (Finset.univ.filter (fun i : Fin n => v i = true)).card
  | 0, _ => by simp [popcount]
  | _ + 1, v => by
    simp only [popcount]
    rw [popcount_eq_card (fun i => v i.succ), Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

lemma checkHighDeg_sound (d : ℕ) : ∀ {{n : ℕ}} (w : ℕ) (c : BitTree n),
    checkHighDeg d w c = true →
    ∀ T : Fin n → Bool, c.eval T ≠ 0 → d < w + popcount T
  | _, w, Z _, _, T, hne => by simp [eval] at hne
  | 0, w, L a, hchk, T, hne => by
    simp only [checkHighDeg, decide_eq_true_eq] at hchk
    simp only [eval] at hne
    rcases hchk with rfl | hlt
    · exact absurd rfl hne
    · simpa [popcount] using hlt
  | n + 1, w, N l r, hchk, T, hne => by
    simp only [checkHighDeg, Bool.and_eq_true] at hchk
    simp only [eval, popcount] at hne ⊢
    cases hT0 : T 0
    · simp only [hT0, Bool.false_eq_true, ↓reduceIte, zero_add] at hne ⊢
      exact checkHighDeg_sound d w l hchk.1 (fun i => T i.succ) hne
    · simp only [hT0, ↓reduceIte] at hne ⊢
      have := checkHighDeg_sound d (w + 1) r hchk.2 (fun i => T i.succ) hne
      omega

/-- Exact tree-level accumulator for `(fixedSum, freeAbsSum)` of `Y` against Orbit #41 `delta8`
and weight-`≤ 2` / `≥ 9` locked inputs of a self-dual empty-defect `F0 : BooleanFun 11`. -/
def scorePair : {{n : ℕ}} → ℕ → BitTree n → BitTree n → ℤ × ℤ
  | _, _, Z _, _ => (0, 0)
  | _, w, L yv, L d8 =>
    if w = 0 || w = 9 || w = 10 || d8 = 8 then (yv, 0)
    else if w = 1 || w = 2 || w = 11 || d8 = -8 then (-yv, 0)
    else (0, |yv|)
  | _, w, L yv, Z 0 =>
    if w = 0 || w = 9 || w = 10 then (yv, 0)
    else if w = 1 || w = 2 || w = 11 then (-yv, 0)
    else (0, |yv|)
  | n + 1, w, N yl yr, Z _ =>
    let p0 := scorePair w yl (Z n)
    let p1 := scorePair (w + 1) yr (Z n)
    (p0.1 + p1.1, p0.2 + p1.2)
  | _, w, N yl yr, N dl dr =>
    let p0 := scorePair w yl dl
    let p1 := scorePair (w + 1) yr dr
    (p0.1 + p1.1, p0.2 + p1.2)

/-- Soundness of `scorePair`: for ANY `h : (Fin n → Bool) → ℤ` taking values in `{{-1, 1}}`
that agrees with the forced sign (`+1` when `w+popcount ∈ {{0,9,10}}` or `d8 = 8`; `-1` when
`w+popcount ∈ {{1,2,11}}` or `d8 = -8`), we have:
  `(scorePair w Y D).1 - (scorePair w Y D).2 ≤ ∑ y, Y.eval y * h y`. -/
lemma scorePair_lower_bound : ∀ {{n : ℕ}} (w : ℕ) (Y D : BitTree n) (h : (Fin n → Bool) → ℤ),
    (∀ y, h y = 1 ∨ h y = -1) →
    (∀ y, (w + popcount y = 0 ∨ w + popcount y = 9 ∨ w + popcount y = 10 ∨ D.eval y = 8) → h y = 1) →
    (∀ y, (w + popcount y = 1 ∨ w + popcount y = 2 ∨ w + popcount y = 11 ∨ D.eval y = -8) → h y = -1) →
    (scorePair w Y D).1 - (scorePair w Y D).2 ≤ ∑ y : Fin n → Bool, Y.eval y * h y
  | _, w, Z _, D, h, _, _, _ => by
    simp [scorePair, eval]
  | 0, w, L yv, L d8, h, hpm, hpos, hneg => by
    have hsum : ∑ y : Fin 0 → Bool, (L yv).eval y * h y = yv * h Fin.elim0 := by
      have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {{Fin.elim0}} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [hu, Finset.sum_singleton]; rfl
    rw [hsum]
    have h0 := hpm Fin.elim0
    have hp := hpos Fin.elim0
    have hn := hneg Fin.elim0
    simp only [popcount, add_zero, eval] at hp hn
    dsimp only [scorePair]
    split_ifs with h1 h2
    · have hp' : h Fin.elim0 = 1 := hp (by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; tauto)
      simp [hp']
    · have hn' : h Fin.elim0 = -1 := hn (by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2; tauto)
      simp [hn']
    · simp only [zero_sub]
      rcases h0 with hval | hval <;> rw [hval]
      · have := neg_abs_le yv; linarith
      · have := le_abs_self yv; linarith
  | 0, w, L yv, Z _, h, hpm, hpos, hneg => by
    have hsum : ∑ y : Fin 0 → Bool, (L yv).eval y * h y = yv * h Fin.elim0 := by
      have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {{Fin.elim0}} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [hu, Finset.sum_singleton]; rfl
    rw [hsum]
    have h0 := hpm Fin.elim0
    have hp := hpos Fin.elim0
    have hn := hneg Fin.elim0
    simp only [popcount, add_zero, eval] at hp hn
    dsimp only [scorePair]
    split_ifs with h1 h2
    · have hp' : h Fin.elim0 = 1 := hp (by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; tauto)
      simp [hp']
    · have hn' : h Fin.elim0 = -1 := hn (by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2; tauto)
      simp [hn']
    · simp only [zero_sub]
      rcases h0 with hval | hval <;> rw [hval]
      · have := neg_abs_le yv; linarith
      · have := le_abs_self yv; linarith
  | n + 1, w, N yl yr, Z _, h, hpm, hpos, hneg => by
    rw [sum_fin_succ_bool]
    have hl := scorePair_lower_bound w yl (Z n) (fun v => h (Fin.cons false v))
      (fun v => hpm _)
      (fun v hv => hpos (Fin.cons false v) (by simpa [popcount, eval] using hv))
      (fun v hv => hneg (Fin.cons false v) (by simpa [popcount, eval] using hv))
    have hr := scorePair_lower_bound (w + 1) yr (Z n) (fun v => h (Fin.cons true v))
      (fun v => hpm _)
      (fun v hv => hpos (Fin.cons true v) (by
        have hpop : popcount (Fin.cons true v) = 1 + popcount v := by simp [popcount]
        have hadd : w + (1 + popcount v) = (w + 1) + popcount v := by omega
        simpa [hpop, hadd, eval] using hv))
      (fun v hv => hneg (Fin.cons true v) (by
        have hpop : popcount (Fin.cons true v) = 1 + popcount v := by simp [popcount]
        have hadd : w + (1 + popcount v) = (w + 1) + popcount v := by omega
        simpa [hpop, hadd, eval] using hv))
    have hevl : ∀ v : Fin n → Bool, (N yl yr).eval (Fin.cons false v) = yl.eval v := fun _ => by simp [eval]
    have hevr : ∀ v : Fin n → Bool, (N yl yr).eval (Fin.cons true v) = yr.eval v := fun _ => by simp [eval]
    simp_rw [hevl, hevr]
    simp only [scorePair]
    linarith
  | n + 1, w, N yl yr, N dl dr, h, hpm, hpos, hneg => by
    rw [sum_fin_succ_bool]
    have hl := scorePair_lower_bound w yl dl (fun v => h (Fin.cons false v))
      (fun v => hpm _)
      (fun v hv => hpos (Fin.cons false v) (by simpa [popcount, eval] using hv))
      (fun v hv => hneg (Fin.cons false v) (by simpa [popcount, eval] using hv))
    have hr := scorePair_lower_bound (w + 1) yr dr (fun v => h (Fin.cons true v))
      (fun v => hpm _)
      (fun v hv => hpos (Fin.cons true v) (by
        have hpop : popcount (Fin.cons true v) = 1 + popcount v := by simp [popcount]
        have hadd : w + (1 + popcount v) = (w + 1) + popcount v := by omega
        simpa [hpop, hadd, eval] using hv))
      (fun v hv => hneg (Fin.cons true v) (by
        have hpop : popcount (Fin.cons true v) = 1 + popcount v := by simp [popcount]
        have hadd : w + (1 + popcount v) = (w + 1) + popcount v := by omega
        simpa [hpop, hadd, eval] using hv))
    have hevl : ∀ v : Fin n → Bool, (N yl yr).eval (Fin.cons false v) = yl.eval v := fun _ => by simp [eval]
    have hevr : ∀ v : Fin n → Bool, (N yl yr).eval (Fin.cons true v) = yr.eval v := fun _ => by simp [eval]
    simp_rw [hevl, hevr]
    simp only [scorePair]
    linarith

end BitTree

/-! ### Part 2: General Walsh Orthogonality for Any `(n, d)` Boolean Function -/

private lemma sum_hInt_mul_walshSign_eq_zero_of_lt {{n d : ℕ}} (F : BooleanFun n)
    (hdeg : polyDegree F ≤ d) (T : Finset (Fin n)) (hT : d < T.card) :
    ∑ y : Fin n → Bool, hInt F y * walshSign T y = 0 := by
  classical
  let subsetsLed : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card ≤ d)
  have hmob : ∀ y : Fin n → Bool,
      ∑ U ∈ subsetsLed, (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff F U =
        boolToInt (F y) := by
    intro y
    have hrep := representsPoly_mobius F y
    change MvPolynomial.eval (fun i => boolToReal (y i))
      (multilinearPoly (fun S => (mobiusCoeff F S : ℝ))) = boolToReal (F y) at hrep
    rw [eval_multilinearPoly, boolToReal_eq_cast] at hrep
    have hR : ((∑ U ∈ subsetsLed, (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff F U : ℤ) : ℝ) =
        (boolToInt (F y) : ℝ) := by
      rw [← hrep]; push_cast
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter (s := subsetsLed) (p := fun U => U ⊆ supportOf y)]
      have hsplit :
          ∑ U ∈ (supportOf y).powerset, (mobiusCoeff F U : ℝ) =
            ∑ U ∈ (supportOf y).powerset.filter (fun U => U.card ≤ d), (mobiusCoeff F U : ℝ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro U hU hnot
        simp only [Finset.mem_filter, not_and, not_le] at hnot
        exact by simp [mobiusCoeff_eq_zero_of_polyDegree_lt (lt_of_le_of_lt hdeg (hnot hU))]
      rw [hsplit]
      apply Finset.sum_congr _ (fun U _ => by simp)
      ext U; simp [subsetsLed, Finset.mem_powerset, and_comm]
    exact Int.cast_injective hR
  have hTne : T ≠ ∅ := by intro h; subst h; simp at hT
  have hscaled : (2 : ℤ) ^ d * ∑ y : Fin n → Bool, hInt F y * walshSign T y = 0 := by
    rw [Finset.mul_sum]
    have hrew : ∀ y : Fin n → Bool,
        (2 : ℤ) ^ d * (hInt F y * walshSign T y) =
          (2 : ℤ) ^ d * walshSign T y -
          2 * ∑ U ∈ subsetsLed, (2 : ℤ) ^ (d - U.card) * mobiusCoeff F U *
            (∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card * (walshSign S y * walshSign T y)) := by
      intro y
      unfold hInt
      rw [← hmob y]
      have hterm : ∀ U ∈ subsetsLed,
          (2 : ℤ) ^ d * ((if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff F U) =
            (2 : ℤ) ^ (d - U.card) * mobiusCoeff F U *
              ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card * walshSign S y := by
        intro U hU
        have hUd : U.card ≤ d := (Finset.mem_filter.mp hU).2
        rw [← prod_one_sub_walsh_eq_sum, prod_one_sub_walsh_eq_indicator]
        have hpow : (2 : ℤ) ^ d = (2 : ℤ) ^ (d - U.card) * (2 : ℤ) ^ U.card := by
          rw [← pow_add, Nat.sub_add_cancel hUd]
        rw [hpow]; ring
      have hsumU : (2 : ℤ) ^ d * ∑ U ∈ subsetsLed,
            (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff F U =
          ∑ U ∈ subsetsLed, (2 : ℤ) ^ (d - U.card) * mobiusCoeff F U *
            ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card * walshSign S y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
      calc
        (2 : ℤ) ^ d * ((1 - 2 * ∑ U ∈ subsetsLed,
              (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff F U) * walshSign T y)
            = (2 : ℤ) ^ d * walshSign T y -
              2 * ((2 : ℤ) ^ d * ∑ U ∈ subsetsLed,
                (if U ⊆ supportOf y then (1 : ℤ) else 0) * mobiusCoeff F U) * walshSign T y := by ring
        _ = (2 : ℤ) ^ d * walshSign T y -
              2 * (∑ U ∈ subsetsLed, (2 : ℤ) ^ (d - U.card) * mobiusCoeff F U *
                ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card * walshSign S y) * walshSign T y := by rw [hsumU]
        _ = _ := by
          congr 1; rw [mul_assoc, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro U _
          rw [mul_assoc, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro S _; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_walshSign, if_neg hTne, mul_zero, zero_sub,
      ← Finset.mul_sum]
    have hzero : ∑ y : Fin n → Bool, ∑ U ∈ subsetsLed,
        (2 : ℤ) ^ (d - U.card) * mobiusCoeff F U *
          ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card * (walshSign S y * walshSign T y) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro U hU
      have hUd : U.card ≤ d := (Finset.mem_filter.mp hU).2
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro S hS
      rw [← Finset.mul_sum, sum_walshSign_mul]
      have hST : S ≠ T := by
        intro hEq; subst hEq
        have := Finset.card_le_card (Finset.mem_powerset.mp hS)
        omega
      simp [hST]
    rw [hzero, mul_zero, neg_zero]
  have h2ne : ((2 : ℤ) ^ d) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hscaled).resolve_left h2ne

private lemma fwht_highDeg_ortho {{n d : ℕ}} (c : BitTree n)
    (hhi : BitTree.checkHighDeg d 0 c = true) (F : BooleanFun n) (hdeg : polyDegree F ≤ d) :
    ∑ y : Fin n → Bool, (BitTree.fwht c).eval y * hInt F y = 0 := by
  classical
  simp_rw [BitTree.fwht_eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro T _
  by_cases hc0 : c.eval T = 0
  · simp [hc0]
  · have hlt : d < BitTree.popcount T := by
      simpa using BitTree.checkHighDeg_sound d 0 c hhi T hc0
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => T i = true)
    have hScard : d < S.card := by
      rw [← BitTree.popcount_eq_card]; exact hlt
    have hprod_eq : ∀ y : Fin n → Bool,
        (∏ i : Fin n, if T i && y i then (-1 : ℤ) else 1) = walshSign S y := by
      intro y
      rw [walshSign_eq_prod_univ]
      apply Finset.prod_congr rfl
      intro i _
      cases hTi : T i <;> cases hyi : y i <;> simp [S, hTi]
    have hsum : ∑ y : Fin n → Bool,
        c.eval T * (∏ i : Fin n, if T i && y i then (-1 : ℤ) else 1) * hInt F y =
        c.eval T * ∑ y : Fin n → Bool, hInt F y * walshSign S y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [hprod_eq y]; ring
    rw [hsum, sum_hInt_mul_walshSign_eq_zero_of_lt F hdeg S hScard, mul_zero]

/-! ### Part 3: Orbit #41 Exact Cubic Spectrum & O(n 2^n) Stage-Verified FWHT Certificates -/

/-- Exact scaled Orbit #41 cubic function `8 * Δ*(y)` on `{{0,1}}^{{11}}` (`u_1` + `22` triples `u_3`). -/
def orbit41Delta8 (y : Fin 11 → Bool) : ℤ :=
  {delta8_formula}

/-- Exact `BitTree 11` encoding the `31` nonzero Fourier coefficients `(u_1, u_3)` of `8 * Δ*`. -/
def orbit41UTree : BitTree 11 :=
  open BitTree in
  {u_tree_str}

/-- Exact `BitTree 11` encoding the `382` nonzero odd High-Walsh Farkas dual coefficients
(`|T| ∈ {{7, 9, 11}}`, `max |c| = 26`). -/
def orbit41CHiTree : BitTree 11 :=
  open BitTree in
  {c_tree_str}

{u_defs_block}

{u_lemmas_block}

private lemma orbit41U_fwht_eq : BitTree.fwht orbit41UTree = orbit41Delta8Tree := by
  rw [BitTree.fwht_eq_fwhtAux]
  dsimp only [BitTree.fwhtAux]
  rw [orbit41U_step1, orbit41U_step2, orbit41U_step3, orbit41U_step4, orbit41U_step5,
      orbit41U_step6, orbit41U_step7, orbit41U_step8, orbit41U_step9, orbit41U_step10,
      orbit41U_step11]

{c_defs_block}

{c_lemmas_block}

private lemma orbit41C_fwht_eq : BitTree.fwht orbit41CHiTree = orbit41YTree := by
  rw [BitTree.fwht_eq_fwhtAux]
  dsimp only [BitTree.fwhtAux]
  rw [orbit41C_step1, orbit41C_step2, orbit41C_step3, orbit41C_step4, orbit41C_step5,
      orbit41C_step6, orbit41C_step7, orbit41C_step8, orbit41C_step9, orbit41C_step10,
      orbit41C_step11]

private lemma orbit41CHiTree_highDeg :
    BitTree.checkHighDeg 5 0 orbit41CHiTree = true := rfl

private lemma orbit41_scorePair_cert :
    BitTree.scorePair 0 orbit41YTree orbit41Delta8Tree = (8136, 5080) := rfl

private lemma orbit41_fwht_u_eq_delta8 (y : Fin 11 → Bool) :
    orbit41Delta8Tree.eval y = orbit41Delta8 y := by
  rw [← orbit41U_fwht_eq, BitTree.eval_fwht_eq_walshSum]
  simp only [orbit41UTree, BitTree.walshSum, orbit41Delta8, Fin.succ, Fin.val_zero, Nat.zero_add,
    Nat.reduceAdd]
  have h1 : ∀ h, (⟨1, h⟩ : Fin 11) = 1 := fun _ => rfl
  have h2 : ∀ h, (⟨2, h⟩ : Fin 11) = 2 := fun _ => rfl
  have h3 : ∀ h, (⟨3, h⟩ : Fin 11) = 3 := fun _ => rfl
  have h4 : ∀ h, (⟨4, h⟩ : Fin 11) = 4 := fun _ => rfl
  have h5 : ∀ h, (⟨5, h⟩ : Fin 11) = 5 := fun _ => rfl
  have h6 : ∀ h, (⟨6, h⟩ : Fin 11) = 6 := fun _ => rfl
  have h7 : ∀ h, (⟨7, h⟩ : Fin 11) = 7 := fun _ => rfl
  have h8 : ∀ h, (⟨8, h⟩ : Fin 11) = 8 := fun _ => rfl
  have h9 : ∀ h, (⟨9, h⟩ : Fin 11) = 9 := fun _ => rfl
  have h10 : ∀ h, (⟨10, h⟩ : Fin 11) = 10 := fun _ => rfl
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

/-! ### Part 4: Main `M4` Theorem (`d5_orbit41_unique_delta_no_deg5_boolean_lift`) -/

/-- **Orbit #41 High-Walsh Farkas Lift Impossibility (`M4`)**:
No normalized, origin-sensitive, empty-defect (`|y| = 2 ⇒ F₀(y) = true`), pointwise self-dual
degree-`≤ 5` Boolean function `F₀ : {{0,1}}^{{11}} → {{0,1}}` can be compatible with the unique
Orbit #41 ternary cubic difference `Δ*(y) = orbit41Delta8 y / 8`
(i.e. `orbit41Delta8 y = 8 ⇒ F₀ y = false` and `orbit41Delta8 y = -8 ⇒ F₀ y = true`). -/
theorem d5_orbit41_unique_delta_no_deg5_boolean_lift_raw
    (F0 : BooleanFun 11) (hdeg : polyDegree F0 ≤ 5)
    (h0 : F0 (fun _ => false) = false)
    (h1 : ∀ k : Fin 11, F0 (fun m => decide (m = k)) = true)
    (h2 : ∀ i j : Fin 11, i ≠ j → F0 (fun m => decide (m = i ∨ m = j)) = true)
    (hsd : ∀ y : Fin 11 → Bool, F0 (fun k => !y k) = !(F0 y))
    (hcompat_pos : ∀ y : Fin 11 → Bool, orbit41Delta8 y = 8 → F0 y = false)
    (hcompat_neg : ∀ y : Fin 11 → Bool, orbit41Delta8 y = -8 → F0 y = true) :
    False := by
  have hwt_card : ∀ y : Fin 11 → Bool,
      BitTree.popcount y = (Finset.univ.filter (fun i : Fin 11 => y i = true)).card :=
    BitTree.popcount_eq_card
  have hF0_wt0 : ∀ y : Fin 11 → Bool, BitTree.popcount y = 0 → F0 y = false := by
    intro y hw
    rw [hwt_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw
    have hy : y = (fun _ => false) := by
      funext i; cases h : y i
      · rfl
      · exact absurd h (hw (Finset.mem_univ i))
    rw [hy, h0]
  have hF0_wt1 : ∀ y : Fin 11 → Bool, BitTree.popcount y = 1 → F0 y = true := by
    intro y hw
    rw [hwt_card, Finset.card_eq_one] at hw
    obtain ⟨k, hk⟩ := hw
    have hy : y = (fun m => decide (m = k)) := by
      funext m
      have hmem : m ∈ Finset.univ.filter (fun i : Fin 11 => y i = true) ↔ m = k := by
        rw [hk, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hm : y m
      · have hne : m ≠ k := fun h => by rw [← hmem] at h; rw [hm] at h; cases h
        simp [hne]
      · have heq : m = k := hmem.mp hm
        simp [heq]
    rw [hy, h1 k]
  have hF0_wt2 : ∀ y : Fin 11 → Bool, BitTree.popcount y = 2 → F0 y = true := by
    intro y hw
    rw [hwt_card, Finset.card_eq_two] at hw
    obtain ⟨i, j, hij, hset⟩ := hw
    have hy : y = (fun m => decide (m = i ∨ m = j)) := by
      funext m
      have hmem : m ∈ Finset.univ.filter (fun t : Fin 11 => y t = true) ↔ m = i ∨ m = j := by
        rw [hset, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hm : y m
      · have hnot : ¬ (m = i ∨ m = j) := fun h => by rw [← hmem] at h; rw [hm] at h; cases h
        simp [hnot]
      · have hor : m = i ∨ m = j := hmem.mp hm
        simp [hor]
    rw [hy, h2 i j hij]
  have hcomp_wt : ∀ y : Fin 11 → Bool,
      BitTree.popcount (fun k => !y k) + BitTree.popcount y = 11 := by
    intro y
    rw [hwt_card, hwt_card]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin 11 => (!y i) = true))
        (Finset.univ.filter (fun i : Fin 11 => y i = true)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      rw [b] at a; cases a
    have hunion : (Finset.univ.filter (fun i : Fin 11 => (!y i) = true)) ∪
        (Finset.univ.filter (fun i : Fin 11 => y i = true)) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases y i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpos : ∀ y : Fin 11 → Bool,
      (0 + BitTree.popcount y = 0 ∨ 0 + BitTree.popcount y = 9 ∨
        0 + BitTree.popcount y = 10 ∨ orbit41Delta8Tree.eval y = 8) →
      hInt F0 y = 1 := by
    intro y hy
    have hfalse : F0 y = false := by
      rcases hy with hw0 | hw9 | hw10 | hd8
      · exact hF0_wt0 y (by omega)
      · have hc := hcomp_wt y
        have hcomp : F0 (fun k => !y k) = true := hF0_wt2 _ (by omega)
        rw [hsd y] at hcomp; cases hFy : F0 y <;> simp [hFy] at hcomp ⊢
      · have hc := hcomp_wt y
        have hcomp : F0 (fun k => !y k) = true := hF0_wt1 _ (by omega)
        rw [hsd y] at hcomp; cases hFy : F0 y <;> simp [hFy] at hcomp ⊢
      · rw [orbit41_fwht_u_eq_delta8] at hd8; exact hcompat_pos y hd8
    simp [hInt, boolToInt, hfalse]
  have hneg : ∀ y : Fin 11 → Bool,
      (0 + BitTree.popcount y = 1 ∨ 0 + BitTree.popcount y = 2 ∨
        0 + BitTree.popcount y = 11 ∨ orbit41Delta8Tree.eval y = -8) →
      hInt F0 y = -1 := by
    intro y hy
    have htrue : F0 y = true := by
      rcases hy with hw1 | hw2 | hw11 | hd8
      · exact hF0_wt1 y (by omega)
      · exact hF0_wt2 y (by omega)
      · have hc := hcomp_wt y
        have hcomp : F0 (fun k => !y k) = false := hF0_wt0 _ (by omega)
        rw [hsd y] at hcomp; cases hFy : F0 y <;> simp [hFy] at hcomp ⊢
      · rw [orbit41_fwht_u_eq_delta8] at hd8; exact hcompat_neg y hd8
    simp [hInt, boolToInt, htrue]
  have hpm : ∀ y : Fin 11 → Bool, hInt F0 y = 1 ∨ hInt F0 y = -1 := by
    intro y; cases hFy : F0 y <;> simp [hInt, boolToInt, hFy]
  have hlb := BitTree.scorePair_lower_bound 0 orbit41YTree orbit41Delta8Tree (hInt F0) hpm hpos hneg
  rw [orbit41_scorePair_cert] at hlb
  have hortho := fwht_highDeg_ortho orbit41CHiTree orbit41CHiTree_highDeg F0 hdeg
  rw [orbit41C_fwht_eq] at hortho
  linarith

end DegreeSensitivity
"""
    OUT_LEAN.write_text(lean_code, encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(lean_code)} bytes)")


if __name__ == "__main__":
    main()
