module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The two scalar moments in `statements/PeriodicMomentRigidity.md`.
Periodicity and the drift equations are imposed separately. -/

@[expose] public section

namespace QS

open scoped ContDiff

namespace Moments

noncomputable section

/-- Squared radius r, which may vanish. -/
def r (x y : ℝ → ℝ) (s : ℝ) : ℝ := x s ^ 2 + y s ^ 2

/-- The first moment S in the periodic moment equations. -/
def S (E : ℝ) (x y : ℝ → ℝ) (s : ℝ) : ℝ :=
  x s * deriv y s - y s * deriv x s + (E + r x y s) * y s

/-- The scalar G in the second moment, allowing an arbitrary g. -/
def G (E g lam : ℝ) (w x y : ℝ → ℝ) (s : ℝ) : ℝ :=
  g + w s ^ 2 / 16 - (deriv x s - 2 * y s ^ 2) ^ 2 -
    (deriv y s + 2 * x s * y s) ^ 2 - lam * S E x y s

/-- The second moment, including the term from the transported coordinate m. -/
def T (E g lam C : ℝ) (w x y m : ℝ → ℝ) (s : ℝ) : ℝ :=
  G E g lam w x y s / w s - C * y s - m s * deriv (S E x y) s

end

end Moments

/-- Smooth periodic data satisfying the two moment equations with both mean subtractions. -/
structure IsPeriodicMomentSolution (L E g lam C α β p₀ p₁ p₂ p₃ : ℝ)
    (w x y m : ℝ → ℝ) : Prop where
  period_pos : 0 < L
  w_periodic : Function.Periodic w L
  x_periodic : Function.Periodic x L
  y_periodic : Function.Periodic y L
  m_periodic : Function.Periodic m L
  w_smooth : ContDiff ℝ ∞ w
  x_smooth : ContDiff ℝ ∞ x
  y_smooth : ContDiff ℝ ∞ y
  m_smooth : ContDiff ℝ ∞ m
  w_pos : ∀ s, 0 < w s
  energy_pos : 0 < E
  w_deriv : ∀ s, deriv w s = 2 * w s * x s
  m_deriv : ∀ s, deriv m s = 2 * y s / w s
  energy : ∀ s, Moments.r x y s = E - w s / 4
  first : ∀ s, deriv (deriv (Moments.S E x y)) s =
    w s * (p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - α
  second : ∀ s, deriv (Moments.T E g lam C w x y m) s =
    w s * (p₀ + 2 * p₁ * m s + p₂ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - β

end QS
