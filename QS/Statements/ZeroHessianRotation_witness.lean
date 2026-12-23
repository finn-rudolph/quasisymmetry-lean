module

public import QS.Defs.CoreAction
public import QS.Defs.FillingExamples
public import QS.Defs.NormalJets
public import QS.Defs.RotationJets

@[expose] public section

namespace QS

open FillingExample

/-- The resonant family permits formal agreement with a constant primitive
at every positive field scale.
See `statements/ZeroHessianRotation.md`. -/
def ZeroHessianRotation_witness : Prop :=
  ∀ b p₀ c : ℝ, 0 < b →
    IsAngularFilling U Γ (b • resonant) (fun _ => p₀) s I ∧
    HasCoreData U Γ (b • resonant) (fun _ => p₀) s I (rotatePoint 0 north) (cross north)
      (fun _ => c) (fun _ => b) (fun _ => 0) (b ^ 2) b c ∧
    IsAxisCircle Γ 0 north 1 ∧ MatchesRotationToAllOrders Γ (cross north) 0 north ∧
    ∀ x ∈ Γ, primitiveRank (fun _ => c) x = 0

end QS
