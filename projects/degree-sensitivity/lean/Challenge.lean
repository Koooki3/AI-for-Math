/-
Independent Trusted Challenge Specification for Project A (DegreeSensitivity).

Frozen Problem Statement (Contract v1.0.0, 2026-12-10):
  - Domain: Boolean cube Fin n -> Bool.
  - Sensitivity s(f, x) = #{ i : Fin n | f (flip x i) != f x }.
  - Real multilinear degree deg(f) <= d iff f equals a real multilinear polynomial
    sum_{S : Finset (Fin n), S.card <= d} c_S * prod_{i in S} (if x i then 1 else 0).
  - Target breakthrough: exhibit n, d >= 2, f with deg(f) <= d, s(f) = n, and
    log n / log d > log 6 / log 3 (equivalently n^(log 3) > d^(log 6)).

Note: Zero `sorry`, zero `admit`, zero custom axioms. Static hygiene audited by mri/lean_gate.py.
End-to-end kernel verification (`lake build` + `#print axioms`) is currently BLOCKED pending
user-authorized installation of Lean 4 (`elan`/`lake`).
-/
namespace DegreeSensitivity.Challenge

/-- Bit-flip of coordinate `i` on a Boolean input `x : Fin n -> Bool`. -/
def flipBit {n : Nat} (x : Fin n -> Bool) (i : Fin n) : Fin n -> Bool :=
  fun j => if j = i then !(x j) else x j

/-- Origin input `0^n`. -/
def zeroVec (n : Nat) : Fin n -> Bool := fun _ => false

/-- Indicator `1` if `b = true`, `0` if `b = false`. -/
def boolToInt (b : Bool) : Int := if b then 1 else 0

/-- Full origin sensitivity predicate: f(0^n) = false and f(e_i) = true for every i. -/
def HasFullOriginSensitivity {n : Nat} (f : (Fin n -> Bool) -> Bool) : Prop :=
  f (zeroVec n) = false ∧ ∀ i : Fin n, f (flipBit (zeroVec n) i) = true

/-- Exact integer multilinear polynomial representation of degree at most `d`.
    A monomial is encoded by a bitmask `m < 2^n` with popcount <= d. -/
def popcount : Nat -> Nat
  | 0 => 0
  | k + 1 => (k + 1) % 2 + popcount ((k + 1) / 2)

/-- Evaluation of a monomial mask `m` at `x : Fin n -> Bool` (1 iff all bits in `m` are true). -/
def evalMask {n : Nat} (m : Nat) (x : Fin n -> Bool) : Int :=
  let rec go : Nat -> Int
    | 0 => 1
    | i + 1 =>
      let bitOn := (m / (2 ^ i)) % 2 = 1
      let ok := if h : i < n then (!bitOn) || x ⟨i, h⟩ else true
      if ok then go i else 0
  go n

/-- Exact integer multilinear polynomial degree <= d certificate predicate. -/
def HasRealDegreeAtMost {n : Nat} (d : Nat) (f : (Fin n -> Bool) -> Bool) : Prop :=
  ∃ coeffs : List (Nat × Int),
    (∀ pair ∈ coeffs, popcount pair.1 ≤ d) ∧
    (∀ x : Fin n -> Bool,
      boolToInt (f x) = (coeffs.map (fun p => p.2 * evalMask p.1 x)).foldl (· + ·) 0)

/-- An `(n, d)` witness certifies B_d >= n (and by composition, alpha* >= log n / log d). -/
def IsWitness (n d : Nat) : Prop :=
  ∃ f : (Fin n -> Bool) -> Bool, HasFullOriginSensitivity f ∧ HasRealDegreeAtMost d f

end DegreeSensitivity.Challenge
