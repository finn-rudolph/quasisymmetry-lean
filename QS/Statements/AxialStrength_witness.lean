module

public import QS.Defs.AxialData
public import QS.Defs.FillingExamples
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- The two examples give an action with zero speed and another with
nonzero pressure differential throughout the punctured solid.
See `statements/AxialStrength.md`. -/
def AxialStrength_witness : Prop :=
  ∀ p₀ : ℝ,
    IsAngularFilling U Γ resonant (fun _ => p₀) s I ∧
    IsRegularAngularAction (U \ Γ) resonant s I
      (rotatePoint 0 north) (cross north) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
    HasAxialStrength Γ resonant (fun _ => p₀) 1 ∧
    IsAngularFilling U Γ varying (pressure p₀) s I ∧
    IsRegularAngularAction (U \ Γ) varying s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 1) (fun _ => -1) ∧
    HasAxialStrength Γ varying (pressure p₀) 1 ∧
    (∀ x ∈ U \ Γ, fderiv ℝ (pressure p₀) x ≠ 0) ∧
    ∀ x ∈ Γ, fieldCurvature resonant x = -x ∧ fieldCurvature varying x = -x

end QS
