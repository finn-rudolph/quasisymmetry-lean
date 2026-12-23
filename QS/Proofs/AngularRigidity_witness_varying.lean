module

public import QS.Statements.AngularRigidity_witness_varying
import QS.Proofs.FillingExampleFillings

/-! For the varying-pressure example see `isAngularFilling_varying` in `FillingExampleFillings.lean`.
The chart `varChart √t` of the level `s = t` is defined in `FillingExampleVaryingChart.lean`. -/

namespace QS

open FillingExample

public theorem AngularRigidity_witness_varying.proof : AngularRigidity_witness_varying :=
  fun p₀ => ⟨isAngularFilling_varying p₀, fun _ hx => curl_varying hx,
    fun _ hx => gradient_pressure_ne_zero p₀ hx⟩

end QS
