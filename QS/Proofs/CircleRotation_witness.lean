module

public import QS.Statements.CircleRotation_witness
import QS.Proofs.CoreRotationBasics
import QS.Proofs.FillingExampleFillings
import QS.Proofs.RotationExampleCore

namespace QS

open FillingExample RotationExample

public theorem CircleRotation_witness.proof : CircleRotation_witness := fun p₀ =>
  ⟨isAxisCircle_Γ.neg, isAngularFilling_resonant p₀, hasCoreData_resonant p₀,
    isAngularFilling_varying p₀, hasCoreData_varying p₀⟩

end QS
