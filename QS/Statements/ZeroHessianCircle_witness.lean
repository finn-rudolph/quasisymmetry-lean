module

public import QS.Defs.CoreAction
public import QS.Defs.FillingExamples
public import QS.Defs.NormalJets
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- In the resonant example a constant primitive and pressure allow every
positive axial field strength.
See `statements/ZeroHessianCircle.md`. -/
def ZeroHessianCircle_witness : Prop :=
  ∀ b p₀ c : ℝ, 0 < b →
    IsAngularFilling U Γ (b • resonant) (fun _ => p₀) s I ∧
    HasCoreData U Γ (b • resonant) (fun _ => p₀) s I (rotatePoint 0 north) (cross north)
      (fun _ => c) (fun _ => b) (fun _ => 0) (b ^ 2) b c ∧
    HasPrimitiveSignature Γ (cross north) (fun _ => c) 0 1

end QS
