module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.BigOperators
public import DiophantineNP.HABVerified

@[expose] public section

/-!
# Bounded Diophantine representation on binary numerical inputs

The first theorem represents the set-bit inclusion relation by one polynomial
with two native integer inputs. The second compares two classes of subsets of
the natural numbers. It uses a deterministic, polynomial-time verifier on
finite-alphabet tapes and a polynomial bound on the total certificate length.
The proofs below use the corresponding theorems of the DiophantineNP development.
-/

namespace DiophantineNPRegistry

open Computability MvPolynomial
open scoped BigOperators

/-- Number of binary digits of a natural number, counting zero as one digit. -/
def bits (x : ℕ) : ℕ := x.log2 + 1

/-- Each set bit in the binary expansion of `a` is also set in `b`. -/
def BitIncl (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

/-- Total binary magnitude length of an integer tuple, plus one sign bit per entry. -/
def intCost {r : ℕ} (w : Fin r → ℤ) : ℕ := ∑ i, (bits (w i).natAbs + 1)

/-- The two Boolean input slots of `P` hold `a` and `b`; the remaining slots hold the witnesses. -/
noncomputable def value {r : ℕ} (P : MvPolynomial (Bool ⊕ Fin r) ℤ)
    (a b : ℕ) (w : Fin r → ℤ) : ℤ :=
  aeval (Sum.elim (fun t : Bool => if t then (b : ℤ) else (a : ℤ)) w) P

/-- For all input widths, bitwise inclusion has a root of one fixed polynomial
with polynomial total bit length. Every root certifies a true inclusion. -/
theorem nativeVerifier :
    ∃ r C : ℕ, 0 < r ∧ 0 < C ∧ ∃ P : MvPolynomial (Bool ⊕ Fin r) ℤ,
      ∀ n a b : ℕ, 1 ≤ n → a < 2 ^ n → b < 2 ^ n →
        (BitIncl a b → ∃ w, intCost w ≤ (n + 2) ^ C ∧ value P a b w = 0) ∧
        (∀ w, value P a b w = 0 → BitIncl a b) := by
  exact DiophantineNP.nativeVerifier

/-- Total binary magnitude length of a natural-number certificate tuple. -/
def natCost {r : ℕ} (w : Fin r → ℕ) : ℕ := ∑ i, bits (w i)

/-- Interpret the distinguished variable `none` as the input and the variables
`some i` as the nonnegative certificate coordinates. -/
noncomputable def polyValue {r : ℕ} (P : MvPolynomial (Option (Fin r)) ℤ)
    (x : ℕ) (w : Fin r → ℕ) : ℤ :=
  aeval (fun i => match i with | none => (x : ℤ) | some j => (w j : ℤ)) P

/-- Numerical languages with a fixed Diophantine equation and a fixed-arity
tuple of natural roots satisfying a polynomial total-bit cutoff. -/
def D : Set (Set ℕ) := {L | ∃ (r : ℕ) (q : Polynomial ℕ)
    (P : MvPolynomial (Option (Fin r)) ℤ), ∀ x, x ∈ L ↔
      ∃ w : Fin r → ℕ, natCost w ≤ q.eval (bits x) ∧ polyValue P x w = 0}

/-- One natural written least-significant bit first, followed by a delimiter.
Zero has an empty payload on tape and costs one digit in the length bound. -/
def field (n : ℕ) : List (Option Bool) := (encodeNat n).map some ++ [none]

/-- The input field, followed by the certificate fields in index order. -/
def tape {r : ℕ} (x : ℕ) (w : Fin r → ℕ) : List (Option Bool) :=
  field x ++ (List.ofFn (fun i => field (w i))).flatten

/-- A total polynomial-time mathlib TM2 machine on tapes agrees with `V` on
every correctly framed input. The Boolean output uses mathlib's one-bit encoding. -/
def PolytimePredicate {r : ℕ} (V : ℕ → (Fin r → ℕ) → Bool) : Prop :=
  ∃ f : List (Option Bool) → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime
      (id : List (Option Bool) → List (Option Bool)) encodeBool f) ∧
    ∀ x w, f (tape x w) = V x w

/-- Numerical languages accepted by a polynomial-time verifier with a
fixed-arity tuple of natural certificates of polynomial total bit length. -/
def NP : Set (Set ℕ) := {L | ∃ (r : ℕ) (q : Polynomial ℕ) (V : ℕ → (Fin r → ℕ) → Bool),
    PolytimePredicate V ∧ ∀ x, x ∈ L ↔
      ∃ w : Fin r → ℕ, natCost w ≤ q.eval (bits x) ∧ V x w = true}

/-- Bounded Diophantine languages coincide with the binary numerical
languages having polynomial-time verification and polynomial-bit certificates. -/
theorem classEquality : D = NP := by
  exact DiophantineNP.classEquality

end DiophantineNPRegistry
