module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Ring.Periodic

/-! Real transport amplitudes. See `statements/RadialTransport.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


/-- Indices are Taylor degree and positive angular frequency, in that order. -/
structure TransportPairs where
  a : ℕ → ℕ → ℝ → ℝ
  b : ℕ → ℕ → ℝ → ℝ

namespace TransportPairs

/-- Frequencies of a centered real homogeneous polynomial of degree j. -/
def slot (j m : ℕ) : Prop := 1 ≤ m ∧ m ≤ j ∧ j % 2 = m % 2

/-- Signed two-phase oscillator D(a + i b) = i m n (a + i b). -/
def OscillatesOn (c : TransportPairs) (n : ℝ) (J : Set ℝ) (j m : ℕ) : Prop :=
  ContDiffOn ℝ ∞ (c.a j m) J ∧ ContDiffOn ℝ ∞ (c.b j m) J ∧
  ∀ l ∈ J, deriv (c.a j m) l = -(m : ℝ) * n * c.b j m l ∧
    deriv (c.b j m) l = (m : ℝ) * n * c.a j m l

def AbsentOn (c : TransportPairs) (J : Set ℝ) (j m : ℕ) : Prop :=
  ∀ l ∈ J, c.a j m l = 0 ∧ c.b j m l = 0

/-- Suppress only the pairs of degree r, for terminal comparisons. -/
def without (c : TransportPairs) (r : ℕ) : TransportPairs where
  a j := if j = r then 0 else c.a j
  b j := if j = r then 0 else c.b j

/-- The global family for the closed core. -/
structure IsPeriodicFamily (c : TransportPairs) (n L : ℝ) : Prop where
  support : ∀ j m : ℕ, ¬slot j m → c.AbsentOn Set.univ j m
  transport : ∀ j m : ℕ, c.OscillatesOn n Set.univ j m
  periodic : ∀ j m : ℕ, Function.Periodic (c.a j m) L ∧ Function.Periodic (c.b j m) L
  amplitude : ∀ j m : ℕ, c.AbsentOn Set.univ j m ∨
    ∃ A : ℝ, 0 < A ∧ ∀ l : ℝ, c.a j m l ^ 2 + c.b j m l ^ 2 = A

end TransportPairs

/-- A signed nonzero rational value in lowest terms with denominator h. -/
def IsReducedSpeed (w : ℝ) (p : ℤ) (h : ℕ) : Prop :=
  p ≠ 0 ∧ 0 < h ∧ Nat.Coprime p.natAbs h ∧ w = (p : ℝ) / (h : ℝ)

end

end QS
