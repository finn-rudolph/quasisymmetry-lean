module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.Interval.Set.Defs

/-! Interior trajectories and local flows. See `statements/MagneticTimeAnalytic.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- Smooth scalar-pressure equilibrium on an open set, allowing zeros of B. -/
structure IsScalarMHD (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  field_smooth : ContDiffOn ℝ ∞ B U
  pressure_smooth : ContDiffOn ℝ ∞ p U
  solenoidal : ∀ x ∈ U, divergence B x = 0
  balance : ∀ x ∈ U, cross (curl B x) (B x) = gradient p x

/-- The time variable is that of B itself. The entire curve on I stays inside U. -/
structure IsMagneticTrajectory (U : Set E3) (B : E3 → E3) (I : Set ℝ) (γ : ℝ → E3) : Prop where
  isOpen : IsOpen I
  interval : Set.OrdConnected I
  nonempty : I.Nonempty
  interior : Set.MapsTo γ I U
  velocity : IsIntegralCurveOn γ (fun _ => B) I

/-- Times available at a particular initial point in a local flow domain. -/
def magneticTimes (D : Set (ℝ × E3)) (x : E3) : Set ℝ := {t | (t, x) ∈ D}

/-- A smooth flow on an open time-space domain. Each nonempty time fiber is an
interval containing zero. The local law only compares defined evaluations. -/
structure IsLocalMagneticFlow (U : Set E3) (B : E3 → E3)
    (D : Set (ℝ × E3)) (Φ : ℝ → E3 → E3) : Prop where
  isOpen : IsOpen D
  smooth : ContDiffOn ℝ ∞ (Function.uncurry Φ) D
  initial : ∀ x, (magneticTimes D x).Nonempty → (0, x) ∈ D ∧ Φ 0 x = x
  trajectory : ∀ x, (magneticTimes D x).Nonempty →
    IsMagneticTrajectory U B (magneticTimes D x) (fun t => Φ t x)
  add : ∀ (x : E3) (s t : ℝ), (s, x) ∈ D → (t, Φ s x) ∈ D → (t + s, x) ∈ D →
    Φ (t + s) x = Φ t (Φ s x)

end QS
