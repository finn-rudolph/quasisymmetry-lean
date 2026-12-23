module

public import QS.Defs.AngularAction
public import QS.Defs.FillingExamples
public import QS.Defs.RotationMatch

@[expose] public section

namespace QS

open FillingExample

/-- An interior shell with the purely poloidal action or the oppositely
oriented resonant action.
See `statements/PropagateRotation.md`. -/
def PropagateRotation_witness : Prop :=
  ∀ p₀ : ℝ,
    let D := Set.Ioo (1 / 16 : ℝ) (3 / 16)
    IsBandInterval I D ∧
    IsRegularBand (U \ Γ) (varying - resonant) (pressure p₀) s I ∧
    HasAngularLeaves (U \ Γ) (varying - resonant) s I ∧
    IsRegularAngularAction (U \ Γ) (varying - resonant) s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 0) (fun _ => -1) ∧
    ‖north‖ = 1 ∧ MatchesRotationOn (U \ Γ) s D (cross north) 0 north ∧
    IsRegularBand (U \ Γ) resonant (fun _ => p₀) s I ∧
    HasAngularLeaves (U \ Γ) resonant s I ∧
    IsRegularAngularAction (U \ Γ) resonant s I
      (fun v => rotatePoint 0 north (-v)) (-(cross north))
      (fun _ => 0) (fun _ => -1) (fun _ => 0) ∧
    ‖-north‖ = 1 ∧ MatchesRotationOn (U \ Γ) s D (-(cross north)) 0 (-north)

end QS
