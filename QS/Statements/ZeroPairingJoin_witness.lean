module

public import QS.Defs.AngularAction
public import QS.Defs.FillingExamples
public import QS.Defs.RotationJets

@[expose] public section

namespace QS

open FillingExample

/-- In the poloidal example the pairing vanishes identically and every
regular torus has flat agreement.
See `statements/ZeroPairingJoin.md`. -/
def ZeroPairingJoin_witness : Prop :=
  ∀ p₀ : ℝ,
    IsRegularBand (U \ Γ) (varying - resonant) (pressure p₀) s I ∧
    HasAngularLeaves (U \ Γ) (varying - resonant) s I ∧
    (∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0) ∧
    IsRegularAngularAction (U \ Γ) (varying - resonant) s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 0) (fun _ => -1) ∧
    ‖north‖ = 1 ∧ IsBandInterval I I ∧
    ∀ t₀ ∈ I, MatchesRotationToAllOrders (leaf (U \ Γ) s t₀) (cross north) 0 north

end QS
