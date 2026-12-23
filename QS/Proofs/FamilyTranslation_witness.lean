module

public import QS.Statements.FamilyTranslation_witness
import QS.Proofs.JointBoozerWitness
import QS.Proofs.RotationExampleFillings

namespace QS

open FillingExample JointBoozer RotationExample

public theorem FamilyTranslation_witness.proof : FamilyTranslation_witness := by
  intro p₀
  refine ⟨isRegularBand_res p₀, fun t => resChart (√t),
    ⟨isJointFamily_res, by decide, regular_resonant.action, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨h0, h1⟩ := sqrt_bounds ht
    exact hasAngularOrbit_chart h0.le (by linarith) (isReparam_res h0.le (by linarith))
  · intro t ht
    obtain ⟨h0, h1⟩ := sqrt_bounds ht
    exact ⟨resStrength (√t), hasPrimitivePhase_res h0 h1⟩

end QS
