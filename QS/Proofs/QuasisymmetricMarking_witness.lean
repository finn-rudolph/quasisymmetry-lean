module

public import QS.Statements.QuasisymmetricMarking_witness
import QS.Proofs.FillingBandExamples
import QS.Proofs.ForceFreeExampleFilling
import QS.Proofs.Rigidity_witness
import QS.Proofs.PreferredHelicity

/-! Witnesses for `QuasisymmetricMarking`. Apply `PreferredHelicity` to the resonant example of
`QS.Rigidity` and check the rotation directly on the force-free example. -/

namespace QS

open FillingExample

namespace ForceFreeExample

private theorem lab_rot (v : ℝ) (x : E3) : lab (rotatePoint 0 north v x) = lab x := by
  unfold lab
  rw [q_rot]
  simp [rotatePoint_north]

private theorem field_rot (v : ℝ) (x : E3) :
    field (rotatePoint 0 north v x) = rotateVector north v (field x) := by
  rw [rotateVector_north]
  unfold field Kz swirl
  simp only [q_rot, lab_rot]
  rw [rotatePoint_north]
  apply ext3 <;> simp only [fin3_apply0, fin3_apply1, fin3_apply2] <;> ring

private theorem rotation : IsRotationSymmetry dom Γ field lab I 0 north := by
  have hdom : ∀ v : ℝ, ∀ x ∈ dom, rotatePoint 0 north v x ∈ dom := by
    intro v x hx
    unfold dom
    simp only [Set.mem_ofPred_eq, q_rot, lab_rot]
    exact hx
  intro v
  refine ⟨image_rot_of_invariant hdom v, fun x _ => field_rot v x, fun t _ => ?_⟩
  apply image_rot_of_invariant
  rintro w x ⟨⟨hx, hxΓ⟩, hxt⟩
  exact ⟨⟨hdom w x hx, fun h => hxΓ ((mem_Γ_rot_iff w x).1 h)⟩, (lab_rot w x).trans hxt⟩

end ForceFreeExample

open ForceFreeExample in
public theorem QuasisymmetricMarking_witness.proof : QuasisymmetricMarking_witness := by
  obtain ⟨hq, hi, hc, hR, hlevels⟩ := Rigidity_witness.proof
  refine ⟨⟨hq, hc, hR, fun t ht => ?_⟩,
    dom, Γ, field, lab, 0, north, 1, mult, isAngularFilling_ff.quasisymmetric_of_Ioo,
    isAxisCircle_Γ, ?_, force_free_ff, mult_varies⟩
  · have h := hlevels t ht
    refine ⟨h.1, ?_, h.2⟩
    rw [hi] at ht
    exact PreferredHelicity.proof _ _ _ _ _ _ (isAngularFilling_resonant 0)
      _ _ _ hc isRotationSymmetry_resonant t ht
  · rw [image_lab]
    exact ForceFreeExample.rotation

end QS
