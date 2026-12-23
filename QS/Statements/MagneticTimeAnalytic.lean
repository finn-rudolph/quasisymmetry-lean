module

public import QS.Defs.MagneticTime
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace QS

/-- In a smooth scalar-pressure equilibrium, interior trajectories and the full
derivative of a local flow in its initial point are real analytic in magnetic time.
See `statements/MagneticTimeAnalytic.md`. -/
def MagneticTimeAnalytic : Prop :=
  ∀ (U : Set E3) (B : E3 → E3) (p : E3 → ℝ), IsScalarMHD U B p →
    (∀ (I : Set ℝ) (γ : ℝ → E3), IsMagneticTrajectory U B I γ →
      AnalyticOnNhd ℝ γ I) ∧
    (∀ (D : Set (ℝ × E3)) (Φ : ℝ → E3 → E3), IsLocalMagneticFlow U B D Φ →
      ∀ x : E3, (magneticTimes D x).Nonempty →
        AnalyticOnNhd ℝ (fun t => fderiv ℝ (Φ t) x) (magneticTimes D x))

end QS
