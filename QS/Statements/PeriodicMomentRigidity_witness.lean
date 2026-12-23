module

public import QS.Defs.Moments

@[expose] public section

namespace QS

/-- Arbitrary forcing coefficients admit stationary data when both means are
chosen accordingly.
See `statements/PeriodicMomentRigidity.md`. -/
def PeriodicMomentRigidity_witness : Prop :=
  ∀ (L E g lam C p₀ p₁ p₂ p₃ h : ℝ), 0 < L → 0 < E →
    let W := 4 * E
    let α := W * (p₁ + 2 * p₂ * h + p₃ * (h ^ 2 + W⁻¹ ^ 2))
    let β := W * (p₀ + 2 * p₁ * h + p₂ * (h ^ 2 + W⁻¹ ^ 2))
    IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃
      (fun _ => W) (fun _ => 0) (fun _ => 0) (fun _ => h)

end QS
