module

public import QS.Statements.AngularRigidity_witness_resonant
import QS.Proofs.FillingExampleFillings

/-! For the resonant example see `isAngularFilling_resonant` in `FillingExampleFillings.lean`. The
chart `resChart √t` of the level `s = t` is defined in `FillingExampleResonant.lean`. -/

namespace QS

open FillingExample

public theorem AngularRigidity_witness_resonant.proof : AngularRigidity_witness_resonant :=
  fun p₀ => ⟨isAngularFilling_resonant p₀, fun _ hx => curl_resonant hx, isAxisCircle_Γ,
    isRotationSymmetry_resonant, fun _ ht => resonant_leaf ht⟩

end QS
