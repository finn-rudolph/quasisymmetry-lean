module

public import QS.Defs.AngularAction
public import QS.Defs.FillingExamples
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- The difference of the two fields in `FillingExample` is purely poloidal.
On the punctured band it has zero pairing and speed −1.
See `statements/RegularAngularAction.md`. -/
def RegularAngularAction_witness : Prop :=
  ∀ p₀ : ℝ,
    IsRegularBand (U \ Γ) (varying - resonant) (pressure p₀) s I ∧
    HasAngularLeaves (U \ Γ) (varying - resonant) s I ∧
    (∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0) ∧
    IsRegularAngularAction (U \ Γ) (varying - resonant) s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 0) (fun _ => -1)

end QS
