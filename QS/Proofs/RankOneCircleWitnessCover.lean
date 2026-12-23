module

public import QS.Proofs.RankOneCircleWitnessAction
public import QS.Defs.RankOneDisk
import Mathlib.Tactic.Ring

/-! Signed normalization of the reflected examples for `RankOneCircle`. The original disk works with
the reflected field when the field unit is 2, the length factor is 1/2 and the sign is −1. -/

namespace QS.RankOneCircleWitness

open FillingExample (north)
open RankOne

private theorem coeff (B : E3 → E3) (x : E3) :
    parallelCurrentCoeff (push B) (dilate x) = (-1 / 2) * parallelCurrentCoeff B x := by
  have hc : curl (push B) (dilate x) = curl B x := by
    simp only [curl, partialDeriv, fderiv_push]
  rw [parallelCurrentCoeff, hc, push_apply, real_inner_smul_right, strength_push,
    scaled_apply, parallelCurrentCoeff]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem defect (B : E3 → E3) (x : E3) :
    currentDefect (push B) (rotatePoint 0 north) (dilate x) =
      (-1 / 2) * currentDefect B (rotatePoint 0 north) x := by
  simp only [currentDefect, actionMean, rotation_dilate, coeff]
  rw [intervalIntegral.integral_const_mul]
  ring

public theorem potential (B : E3 → E3) (x : E3) :
    defectPotential (push B) (rotatePoint 0 north) (dilate x) =
      (-1 / 2) * defectPotential B (rotatePoint 0 north) x := by
  simp only [defectPotential, rotation_dilate, defect, mul_left_comm _ (-1 / 2 : ℝ)]
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem back : spatial ⟨2, 1 / 2⟩ (-1) = dilate.symm := by
  funext x
  rw [spatial, DiskScale.dilate, smul_smul, back_apply]
  congr 1
  norm_num

private theorem forward : original ⟨2, 1 / 2⟩ (-1) = dilate := by
  funext x
  rw [original, DiskScale.original, smul_smul, dilate_apply]
  congr 1
  norm_num

private theorem same_image (W : Set E3) :
    spatial ⟨2, 1 / 2⟩ (-1) '' (dilate '' W) = spatial ⟨1, 1⟩ 1 '' W := by
  have he : spatial ⟨1, 1⟩ 1 = id := by
    funext x
    simp [spatial, DiskScale.dilate]
  rw [back, Set.image_image, he]
  simp

private theorem same_field (B : E3 → E3) :
    field ⟨2, 1 / 2⟩ (-1) (push B) = field ⟨1, 1⟩ 1 B := by
  funext x
  change (-1 : ℝ) • (2 : ℝ)⁻¹ • push B (original ⟨2, 1 / 2⟩ (-1) x) = _
  rw [forward, push_apply, smul_smul, smul_smul]
  norm_num [field, DiskScale.field, DiskScale.original]

private theorem same_pressure (p : E3 → ℝ) :
    pressure ⟨2, 1 / 2⟩ (-1) (scaled 4 p) = pressure ⟨1, 1⟩ 1 p := by
  funext x
  change scaled 4 p (original ⟨2, 1 / 2⟩ (-1) x) / 2 ^ 2 = _
  rw [forward, scaled_apply]
  norm_num [pressure, DiskScale.pressure, DiskScale.original]

/-- Signed cover with the same disk, including its multiplier on the axis. -/
public theorem cover {W G : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {d : Disk}
    (h : Covers W G B p (rotatePoint 0 north) (cross north) s 1 1 0 1 ⟨1,1⟩ d) :
    Covers (dilate '' W) (dilate '' G) (push B) (scaled 4 p) (rotatePoint 0 north)
      (cross north) (scaled (-8) s) 4 4 0 (-1) ⟨2, 1 / 2⟩ d where
  strength_pos := by norm_num
  length_pos := by norm_num
  strength := by norm_num
  speed := by rw [h.speed]; norm_num
  disk := by rw [same_image, same_field, same_pressure]; exact h.disk
  core := by rw [same_image]; exact h.core
  action := fun z hz l v => by
    rw [h.action z hz l v, forward, rotation_dilate, back, ContinuousLinearEquiv.symm_apply_apply]
    simp [spatial, original, DiskScale.original, DiskScale.dilate]
  generator := fun u hu => by
    rw [h.generator u hu, forward, K_dilate, ← dilate_apply, back,
      ContinuousLinearEquiv.symm_apply_apply]
    simp [spatial, original, DiskScale.original, DiskScale.dilate]
  primitive := fun u hu => by
    rw [h.primitive u hu, forward, scaled_apply]
    simp only [original, DiskScale.original, inv_one, one_smul]
    ring
  multiplier := fun u hu => by
    rw [h.multiplier u hu, forward, potential]
    simp only [original, DiskScale.original, inv_one, one_smul]
    ring

end QS.RankOneCircleWitness
