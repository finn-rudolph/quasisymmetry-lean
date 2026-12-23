module

public import QS.Proofs.RankOneCircleWitnessFilling
import QS.Proofs.RotationExampleFillings
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Transport the vertical rotation and its action primitive. One joint
chart per level suffices, by the change of marking and orientation results
used in `RotationExample.isRegularAngularAction_rot`. -/

public section

namespace QS.RankOneCircleWitness

open FillingExample (north q)
open RotationExample

variable {W G V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

theorem rotation_dilate (v : ℝ) (x : E3) :
    rotatePoint 0 north v (dilate x) = dilate (rotatePoint 0 north v x) := by
  rw [rot_eq_rotCLM, dilate_apply, dilate_apply, map_smul]

theorem q_pos (hq : ∀ x ∈ V, 0 < q x) : ∀ x ∈ dilate '' V, 0 < q x := by
  rintro _ ⟨x, hx, rfl⟩
  rw [q_dilate]
  exact mul_pos (by norm_num) (hq x hx)

theorem rotation_mem (h : IsFreeCircleAction V (rotatePoint 0 north) (cross north)) :
    ∀ v : ℝ, ∀ x ∈ dilate '' V, rotatePoint 0 north v x ∈ dilate '' V := by
  rintro v _ ⟨x, hx, rfl⟩
  rw [rotation_dilate]
  exact Set.mem_image_of_mem _ (h.image_eq v ▸ Set.mem_image_of_mem (rotatePoint 0 north v) hx)

theorem field_rotation (h : ∀ x ∈ V, ∀ v : ℝ,
    fderiv ℝ (rotatePoint 0 north v) x (B x) = B (rotatePoint 0 north v x)) :
    ∀ x ∈ dilate '' V, ∀ v : ℝ,
      push B (rotatePoint 0 north v x) = rotateVector north v (push B x) := by
  rintro _ ⟨x, hx, rfl⟩ v
  rw [rotation_dilate, push_apply, ← h x hx v, fderiv_rot, rotateVector_eq_rotatePoint,
    push_apply, rot_eq_rotCLM, map_smul]

theorem angular_orbit {X : ℝ × ℝ → E3} {M N : ℤ} {ε : ℝ}
    (h : HasAngularOrbit (rotatePoint 0 north) (cross north) X M N ε) :
    HasAngularOrbit (rotatePoint 0 north) (cross north) (dilate ∘ X) M N ε := by
  intro u
  obtain ⟨hK, hΦ⟩ := h u
  constructor
  · rw [Function.comp_apply, K_dilate, chart_deriv, hK]
  · intro v
    rw [Function.comp_apply, rotation_dilate, hΦ, Function.comp_apply]

theorem primitive (h : IsActionPrimitive V B (cross north) s) :
    IsActionPrimitive (dilate '' V) (push B) (cross north) (scaled (-8) s) where
  smooth := smooth_scaled _ h.smooth
  gradient_eq := by
    rintro _ ⟨x, hx, rfl⟩
    rw [gradient_scaled, ContinuousLinearEquiv.symm_apply_apply, h.gradient_eq x hx,
      push_apply, K_dilate, cross_smul_left, cross_smul_right, smul_smul]
    congr 1
    norm_num

/-- The label has no amplitude factor. Its gradient picks up the inverse
length and orientation, while the primitive gradient has factor four. -/
theorem speed (s : E3 → ℝ) (x : E3) :
    gradient (scaled (-8) s) x = (-8 : ℝ) • gradient (s ∘ dilate.symm) x := by
  obtain ⟨y, rfl⟩ := dilate.surjective x
  rw [gradient_scaled, ContinuousLinearEquiv.symm_apply_apply, gradient_pull, smul_smul]

theorem radial (s : E3 → ℝ) (V : Set E3) (I : Set ℝ) :
    HasRadialPrimitive V (s ∘ dilate.symm) I (scaled (-8) s) (fun _ => -8) := by
  refine ⟨fun t => -8 * t, (contDiff_const.mul contDiff_id).contDiffOn,
    fun t _ => ?_, fun _ _ => rfl⟩
  simpa using (hasDerivAt_id' t).const_mul (-8 : ℝ)

theorem regular
    (h : IsRegularAngularAction V B s I (rotatePoint 0 north) (cross north) s
      (fun _ => 1) (fun _ => 1))
    (hq : ∀ x ∈ V, 0 < q x) (ha : HasAngularLeaves V B s I)
    (hb : IsRegularBand (dilate '' V) (push B) (scaled 4 p) (s ∘ dilate.symm) I) :
    IsRegularAngularAction (dilate '' V) (push B) (s ∘ dilate.symm) I
      (rotatePoint 0 north) (cross north) (scaled (-8) s) (fun _ => 4) (fun _ => -8) := by
  have hp := primitive h.primitive
  have hpair : ∀ x ∈ dilate '' V, angularPairing (push B) (cross north) x = 4 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [pairing_push, h.pairing x hx, mul_one]
  refine isRegularAngularAction_rot hb (rotation_mem h.action) (fun x hx => (q_pos hq x hx).ne')
    (field_rotation h.field_invariant) ?_ ?_ contDiffOn_const contDiffOn_const
    (fun _ _ => Or.inl (by norm_num)) hp (radial s _ _) hpair (fun x _ => speed s x) ?_
  · rintro _ ⟨x, hx, rfl⟩ v
    simp only [Function.comp_apply, rotation_dilate, ContinuousLinearEquiv.symm_apply_apply,
      h.label_invariant x hx v]
  · intro t ht
    obtain ⟨X, M, N, b, hX⟩ := ha t ht
    obtain ⟨ε, hε, hO⟩ := h.orbit t ht X M N b hX
    rw [leaf_eq]
    exact ⟨_, _, _, _, ε, representation hX, hε, angular_orbit hO⟩
  · intro x hx
    have hA : inner ℝ (push B x) (cross north x) = 4 := hpair x hx
    rw [← cross_smul_left (-8), ← speed, hp.gradient_eq x hx, cross_cross_eq_left,
      real_inner_self_eq_norm_sq, real_inner_comm, hA, add_comm, sub_add_cancel, strengthSq]

theorem extended (hf : IsAngularFilling W G B p s I)
    (h : IsExtendedAngularAction W G B s I (rotatePoint 0 north) (cross north) s
      (fun _ => 1) (fun _ => 1)) (hq : ∀ x ∈ W, 0 < q x) :
    IsExtendedAngularAction (dilate '' W) (dilate '' G) (push B) (s ∘ dilate.symm) I
      (rotatePoint 0 north) (cross north) (scaled (-8) s) (fun _ => 4) (fun _ => -8) where
  regular := by
    have hf' := filling hf
    rw [← Set.image_sdiff dilate.injective]
    refine regular (p := p) h.regular (fun x hx => hq x hx.1) hf.angular ?_
    rw [Set.image_sdiff dilate.injective]
    exact ⟨isEquilibrium_mono hf'.equilibrium hf'.label.isOpen Set.sdiff_subset, hf'.label⟩
  action := isFreeCircleAction_rot (rotation_mem h.action) (fun x hx => (q_pos hq x hx).ne')
  primitive := primitive h.primitive

end QS.RankOneCircleWitness
