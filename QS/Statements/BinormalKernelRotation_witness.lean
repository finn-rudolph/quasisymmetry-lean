module

public import QS.Defs.RankExamples
public import QS.Defs.RotationJets

@[expose] public section

namespace QS

open FillingExample

/-- In the radial example the primitive Hessian has rank one and kills
the vertical binormal.
See `statements/BinormalKernelRotation.md`. -/
def BinormalKernelRotation_witness : Prop :=
  ∀ p₀ : ℝ,
    IsAxisCircle Γ 0 north 1 ∧ MatchesRotationToAllOrders Γ (cross north) 0 north ∧
    HasRankOneFilling radialPrimitive id p₀ ∧
    ∀ x ∈ Γ, primitiveRank radialPrimitive x = 1 ∧ primitiveHessian radialPrimitive x north = 0

end QS
