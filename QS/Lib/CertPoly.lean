module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Int.Defs

/-! Evaluation of a certificate polynomial. A code is a natural number whose base-256 digits are the
exponents of a monomial in the variables `x 0, x 1, x 2, …`. A certificate polynomial is a list
of pairs of an integer coefficient and a code. Its value is the sum of its terms. -/

@[expose] public section

namespace QS.Cert

/-- A certificate polynomial: a list of terms (integer coefficient, monomial code). -/
abbrev CPoly := List (ℤ × ℕ)

/-- Digit `i` of the code `m` in base 256: the exponent of variable `i`. -/
def digit (m i : ℕ) : ℕ := m / 256 ^ i % 256

/-- The monomial with code `m` at the values `x`: the product of `x i ^ digit m i`. Every nonzero digit
of `m` has index below `m`, since `256 ^ i > m` for `i ≥ m`. -/
def mono {A : Type*} [CommMonoid A] (x : ℕ → A) (m : ℕ) : A :=
  ∏ i ∈ Finset.range m, x i ^ digit m i

/-- The value of a certificate polynomial at `x`: the sum of coefficient times monomial over its terms.
Order, repeated codes and zero coefficients do not matter. -/
def eval {A : Type*} [CommRing A] (x : ℕ → A) (p : CPoly) : A :=
  (p.map fun t => (t.1 : A) * mono x t.2).sum

/-- The code `B` with one factor of variable `j` removed if it has one (`B - 256 ^ j`, the monomial
`mono B / x j`), and `B` itself if digit `j` of `B` is `0`. -/
def dropVar (B j : ℕ) : ℕ := if digit B j = 0 then B else B - 256 ^ j

end QS.Cert
