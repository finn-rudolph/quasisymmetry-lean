module

public import QS.Statements.RotationIsTranslation_witness
import QS.Proofs.JointBoozerWitness
import QS.Proofs.RotationExampleFillings

namespace QS

open FillingExample JointBoozer RotationExample

public theorem RotationIsTranslation_witness.proof : RotationIsTranslation_witness := by
  intro p₀
  refine ⟨isRegularBand_res p₀, isAxisCircle_Γ.1, ?_, fun t => resChart (√t),
    isJointFamily_res, fun _ ht => fderiv_res_snd (sqrt_bounds ht).1 (sqrt_bounds ht).2⟩
  intro v
  rw [Set.sdiff_empty]
  exact ⟨regular_resonant.action.image_eq v, fun x _ => resonant_rot v x,
    fun t _ => image_rot_of_invariant (S := leaf (U \ Γ) s t) (fun w x hx =>
      ⟨rot_mem_UΓ hx.1, (s_rot w x).trans hx.2⟩) v⟩

end QS
