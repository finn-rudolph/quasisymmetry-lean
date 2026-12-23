module

public import QS.Statements.FillingBand_witness
import QS.Proofs.FillingBandExamples
import QS.Proofs.FillingExampleFillings

open QS.FillingExample in
public theorem QS.FillingBand_witness.proof : QS.FillingBand_witness :=
  fun p₀ => ⟨(isAngularFilling_varying p₀).quasisymmetric_of_Ioo,
    fun _ hx => gradient_pressure_ne_zero p₀ hx⟩
