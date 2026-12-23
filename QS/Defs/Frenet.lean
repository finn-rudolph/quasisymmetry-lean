module

public import QS.Defs.Curves
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Frenet data in arclength and constant-speed orbits on a circle.
See `statements/ClosedFrenetCircle.md`. -/

@[expose] public section

namespace QS

noncomputable section

namespace Frenet

/-- Curvature of a unit-speed curve. -/
def curvature (γ : ℝ → E3) (s : ℝ) : ℝ := ‖deriv (deriv γ) s‖

/-- Principal normal where the arclength curvature is positive. -/
def normal (γ : ℝ → E3) (s : ℝ) : E3 := (curvature γ s)⁻¹ • deriv (deriv γ) s

/-- Oriented binormal L = T × N. -/
def binormal (γ : ℝ → E3) (s : ℝ) : E3 := cross (deriv γ s) (normal γ s)

/-- Signed arclength torsion in the convention N' = -κ T + τ L. -/
def torsion (γ : ℝ → E3) (s : ℝ) : ℝ := inner ℝ (deriv (normal γ) s) (binormal γ s)

end Frenet

/-- Closed unit-speed curve with constant positive curvature and constant torsion.
The period P need not be primitive. -/
structure HasConstantFrenetData (γ : ℝ → E3) (P κ τ : ℝ) : Prop where
  period_pos : 0 < P
  periodic : Function.Periodic γ P
  regularity : ContDiff ℝ 3 γ
  unit_speed : ∀ s, ‖deriv γ s‖ = 1
  curvature_pos : 0 < κ
  curvature_eq : ∀ s, Frenet.curvature γ s = κ
  torsion_eq : ∀ s, Frenet.torsion γ s = τ

/-- A constant-speed orbit of K traversing Γ once in time 2π. -/
structure IsConstantSpeedOrbit (Γ : Set E3) (K : E3 → E3) (η : ℝ → E3) (c : ℝ) : Prop where
  curve : IsClosedCurve η (2 * Real.pi)
  image : Set.range η = Γ
  velocity : ∀ v, deriv η v = K (η v)
  speed : ∀ v, ‖deriv η v‖ = c

end

end QS
