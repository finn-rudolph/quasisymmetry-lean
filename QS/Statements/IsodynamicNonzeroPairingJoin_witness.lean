module

public import QS.Defs.IsodynamicJoin

@[expose] public section

namespace QS

/-- The pairing can be one throughout a vacuum collar with a join of order one.
See `statements/IsodynamicNonzeroPairingJoin.md`. -/
def IsodynamicNonzeroPairingJoin_witness : Prop :=
  ∃ (d : IsoJoin) (X : ℝ → ℝ × ℝ → E3),
    d.Vacuum 1 ∧ IsBandInterval d.I d.I ∧ d.t₀ ∈ d.I ∧
    IsFamilyTranslation d.V d.B d.s d.I X 1 0 d.Φ d.K ∧
    HasFluxStrengthJet d.B X d.t₀ 0 ∧ ¬ HasFluxStrengthJet d.B X d.t₀ 1

end QS
