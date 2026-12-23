module

public import QS.Statements.InnerFilling_witness
import QS.Proofs.FillingBand_witness
import QS.Proofs.RigidityScope

open QS.FillingExample in
public theorem QS.InnerFilling_witness.proof : QS.InnerFilling_witness := by
  intro p₀
  have h := isAngularFilling_varying p₀
  refine ⟨(QS.FillingBand_witness.proof p₀).1, h.label.image_eq, ?_⟩
  rw [h.label.image_eq]
  intro t ht
  obtain ⟨X, b, hr⟩ := varying_leaf ht
  exact hr.not_hasConstantStrength
