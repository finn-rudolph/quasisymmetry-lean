module

public import QS.Statements.InnerVariation_witness
import QS.Proofs.FillingBand_witness
import QS.Proofs.FillingExampleFillings

open QS.FillingExample in
public theorem QS.InnerVariation_witness.proof : QS.InnerVariation_witness := by
  intro p₀
  have h := isAngularFilling_varying p₀
  obtain ⟨hq, hgrad⟩ := QS.FillingBand_witness.proof p₀
  refine ⟨h.equilibrium, h.axis, hq.label, ?_, hgrad⟩
  rw [h.label.image_eq]
  exact h.label.pressure
