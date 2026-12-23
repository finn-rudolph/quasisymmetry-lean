module

public import QS.Defs.AngularAction
public import QS.Defs.FillingExamples
public import QS.Defs.RotationMatch

@[expose] public section

namespace QS

open FillingExample

/-- The two bands of statements/NonzeroPairingJoin.md. The reversed resonant action
gives the lower side and the varying-pressure action gives the upper side at each label. -/
def NonzeroPairingJoin_witness : Prop :=
  ∀ p₀ : ℝ,
    IsBandInterval I I ∧
    IsRegularBand (U \ Γ) resonant (fun _ => p₀) s I ∧
    HasAngularLeaves (U \ Γ) resonant s I ∧
    IsRegularAngularAction (U \ Γ) resonant s I
      (fun v => rotatePoint 0 north (-v)) (-(cross north))
      (fun _ => 0) (fun _ => -1) (fun _ => 0) ∧
    ‖-north‖ = 1 ∧
    (∀ t₀ ∈ I, MatchesRotationOn (U \ Γ) s (I ∩ Set.Iio t₀) (-(cross north)) 0 (-north)) ∧
    IsRegularBand (U \ Γ) varying (pressure p₀) s I ∧
    HasAngularLeaves (U \ Γ) varying s I ∧
    IsRegularAngularAction (U \ Γ) varying s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 1) (fun _ => -1) ∧
    (∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0) ∧
    ‖north‖ = 1 ∧
    ∀ t₀ ∈ I, MatchesRotationOn (U \ Γ) s (I ∩ Set.Ioi t₀) (cross north) 0 north

end QS
