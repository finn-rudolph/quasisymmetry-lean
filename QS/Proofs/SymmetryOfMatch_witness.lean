module

public import QS.Statements.SymmetryOfMatch_witness
import QS.Proofs.FamilyTranslation_witness
import QS.Proofs.IsodynamicContinuation_witness
import QS.Proofs.RotationExampleFillings

namespace QS

open FillingExample RotationExample

public theorem SymmetryOfMatch_witness.proof : SymmetryOfMatch_witness := by
  intro p₀
  obtain ⟨band, X, tr, _⟩ := FamilyTranslation_witness.proof p₀
  obtain ⟨_, _, unit, interval, _⟩ := IsodynamicContinuation_witness.proof p₀
  refine ⟨band, X, tr, unit, interval, ?_, fun x _ => cross_resonant_north x⟩
  intro t _ x _
  rw [rotationField, sub_zero]

end QS
