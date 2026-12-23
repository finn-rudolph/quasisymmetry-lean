module

public import QS.Defs.MagneticTime

@[expose] public section

namespace QS

open scoped ContDiff

/-- Shear flows from `statements/MagneticTimeAnalytic.md`.
Two smooth profiles give all-time trajectories and a transverse first variation. -/
def MagneticTimeAnalytic_witness : Prop :=
  ∀ (f g : ℝ → ℝ) (p₀ : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    let B : E3 → E3 := fun x => !₂[f (x 1), 0, g (x 1)]
    let p : E3 → ℝ := fun x => p₀ - (f (x 1) ^ 2 + g (x 1) ^ 2) / 2
    let Φ : ℝ → E3 → E3 := fun t x => !₂[x 0 + t * f (x 1), x 1, x 2 + t * g (x 1)]
    IsScalarMHD Set.univ B p ∧
    IsLocalMagneticFlow Set.univ B Set.univ Φ ∧
    ∀ x : E3, IsMagneticTrajectory Set.univ B Set.univ (fun t => Φ t x) ∧
      ∀ t : ℝ, fderiv ℝ (Φ t) x !₂[0, 1, 0] = !₂[t * deriv f (x 1), 1, t * deriv g (x 1)]

end QS
