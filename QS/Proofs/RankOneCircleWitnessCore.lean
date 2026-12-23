module

public import QS.Proofs.RankOneCircleWitnessAction
import QS.Proofs.RotationExampleAction
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The core of the reflected solid. The generator still runs in the
direction of the field, although the Hessian has reversed sign. -/

public section

namespace QS.RankOneCircleWitness

open FillingExample (north q)
open RotationExample

variable {W G : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

theorem curved {x : E3} (h : 0 < ‖fieldCurvature B x‖) :
    0 < ‖fieldCurvature (push B) (dilate x)‖ := by
  rw [curvature_push, norm_smul, Real.norm_eq_abs]
  exact mul_pos (by norm_num) h

theorem axial (h : HasAxialStrength G B p 1) :
    HasAxialStrength (dilate '' G) (push B) (scaled 4 p) 4 where
  positive := by norm_num
  strength_eq := by
    rintro _ ⟨x, hx, rfl⟩
    rw [strength_push, scaled_apply, h.strength_eq x hx, mul_one]
  pressure_eq := by
    obtain ⟨p₀, hp⟩ := h.pressure_eq
    refine ⟨4 * p₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [scaled_apply, hp x hx]
  pressure_critical := by
    rintro _ ⟨x, hx, rfl⟩
    rw [fderiv_scaled, ContinuousLinearEquiv.symm_apply_apply, h.pressure_critical x hx, smul_zero]
  gradient_eq := by
    rintro _ ⟨x, hx, rfl⟩
    rw [strength_push, gradient_scaled, ContinuousLinearEquiv.symm_apply_apply, h.gradient_eq x hx,
      curvature_push, smul_smul, smul_smul]
    congr 1
    norm_num
  curved := by
    obtain ⟨x, hx, hc⟩ := h.curved
    exact ⟨dilate x, Set.mem_image_of_mem _ hx, curved hc⟩

theorem core (hf : IsAngularFilling W G B p s I)
    (h : HasCoreData W G B p s I (rotatePoint 0 north) (cross north) s
      (fun _ => 1) (fun _ => 1) 1 1 0) (hq : ∀ x ∈ W, 0 < q x) :
    HasCoreData (dilate '' W) (dilate '' G) (push B) (scaled 4 p) (s ∘ dilate.symm) I
      (rotatePoint 0 north) (cross north) (scaled (-8) s) (fun _ => 4) (fun _ => -8) 4 4 0 := by
  have hrot := field_rotation h.field_invariant
  have he := equilibrium hf.equilibrium
  exact {
    extended := extended hf h.extended hq
    strength_invariant := fun x hx => strengthSq_equivariant (hrot x hx)
    field_invariant := fun x hx => field_invariant_rot (hrot x hx)
    volume_invariant := fun x _ v => det_fderiv_rot v x
    commute := fun x hx => lieBracket_equivariant
      ((he.field_smooth.contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt (by simp))
      (hrot x hx)
    solenoidal := fun x _ => divergence_cross_north x
    axial := axial h.axial
    curvature_pos := by
      rintro _ ⟨x, hx, rfl⟩
      exact curved (h.curvature_pos x hx)
    orbit := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [rotation_dilate]
      exact (Set.range_comp dilate (fun v => rotatePoint 0 north v x)).trans
        (congrArg (Set.image dilate) (h.orbit x hx))
    pairing_pos := by norm_num
    pairing := by
      rintro _ ⟨x, hx, rfl⟩
      rw [pairing_push, h.pairing x hx, mul_one]
    generator := by
      rintro _ ⟨x, hx, rfl⟩
      rw [K_dilate, push_apply, h.generator x hx]
      norm_num
    value := by
      rintro _ ⟨x, hx, rfl⟩
      rw [scaled_apply, h.value x hx, mul_zero]
    critical := by
      rintro _ ⟨x, hx, rfl⟩
      rw [fderiv_scaled, ContinuousLinearEquiv.symm_apply_apply, h.critical x hx, smul_zero] }

end QS.RankOneCircleWitness
