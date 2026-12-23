module

public import QS.Defs.RankExamples
public import QS.Defs.RotationJets

@[expose] public section

namespace QS

open FillingExample

/-- The definite example and the vertical rank-one example have nonzero
binormal entries of opposite signs.
See `statements/BinormalTraceRotation.md`. -/
def BinormalTraceRotation_witness : Prop :=
  ∀ p₀ : ℝ,
    IsAxisCircle Γ 0 north 1 ∧ MatchesRotationToAllOrders Γ (cross north) 0 north ∧
    IsAngularFilling U Γ varying (pressure p₀) s I ∧
    HasCoreData U Γ varying (pressure p₀) s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 1) (fun _ => -1) 1 1 0 ∧
    HasRankOneFilling verticalPrimitive (fun _ => north) p₀ ∧
    ∀ x ∈ Γ, primitiveRank (-s) x = 2 ∧
      inner ℝ north (primitiveHessian (-s) x north) = -2 ∧
      inner ℝ north (primitiveHessian verticalPrimitive x north) = 1

end QS
