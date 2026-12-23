module

public import QS.Defs.CoreAction
public import QS.Defs.FillingExamples
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- The given normal is opposite to the direction of rotation in two fillings,
one with speed zero and the other with speed minus one.
See `statements/CircleRotation.md`. -/
def CircleRotation_witness : Prop :=
  ∀ p₀ : ℝ,
    IsAxisCircle Γ 0 (-north) 1 ∧
    IsAngularFilling U Γ resonant (fun _ => p₀) s I ∧
    HasCoreData U Γ resonant (fun _ => p₀) s I
      (rotatePoint 0 north) (cross north) (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 1 0 ∧
    IsAngularFilling U Γ varying (pressure p₀) s I ∧
    HasCoreData U Γ varying (pressure p₀) s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 1) (fun _ => -1) 1 1 0

end QS
