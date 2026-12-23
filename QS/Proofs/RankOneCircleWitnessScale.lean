module

public import QS.Defs.RankExamples
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! The orientation-reversing similarity of the witness of `RankOneCircle`. Length and
field strength both double. The increasing label is pulled back unchanged,
while the primitive has the additional signed volume factor. -/

@[expose] public section

namespace QS.RankOneCircleWitness

open FillingExample (north q)
open scoped ContDiff

noncomputable section

/-- Map from unit to physical coordinates. -/
def dilate : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.smulLeft (⟨-2, -1 / 2, by norm_num, by norm_num⟩ : ℝˣ)

theorem dilate_apply (x : E3) : dilate x = (-2 : ℝ) • x := rfl

theorem back_apply (x : E3) : dilate.symm x = (-1 / 2 : ℝ) • x := rfl

def push (B : E3 → E3) : E3 → E3 := dilate ∘ B ∘ dilate.symm

def scaled (c : ℝ) (s : E3 → ℝ) : E3 → ℝ := c • (s ∘ dilate.symm)

theorem push_apply (B : E3 → E3) (x : E3) : push B (dilate x) = (-2 : ℝ) • B x := by
  simp only [push, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem scaled_apply (c : ℝ) (s : E3 → ℝ) (x : E3) : scaled c s (dilate x) = c * s x := by
  simp only [scaled, Pi.smul_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
    smul_eq_mul]

theorem q_dilate (x : E3) : q (dilate x) = 4 * q x := by
  simp only [q, dilate_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem K_dilate (x : E3) : cross north (dilate x) = (-2 : ℝ) • cross north x := by
  rw [dilate_apply, cross_smul_right]

theorem norm_dilate (x : E3) : ‖dilate x‖ = 2 * ‖x‖ := by
  rw [dilate_apply, norm_smul, Real.norm_eq_abs]
  norm_num

theorem smooth_pull {V : Set E3} {s : E3 → ℝ} (h : ContDiffOn ℝ ∞ s V) :
    ContDiffOn ℝ ∞ (s ∘ dilate.symm) (dilate '' V) := by
  refine h.comp dilate.symm.contDiff.contDiffOn ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

theorem smooth_scaled {V : Set E3} {s : E3 → ℝ} (c : ℝ) (h : ContDiffOn ℝ ∞ s V) :
    ContDiffOn ℝ ∞ (scaled c s) (dilate '' V) :=
  (smooth_pull h).const_smul c

theorem smooth_push {V : Set E3} {B : E3 → E3} (h : ContDiffOn ℝ ∞ B V) :
    ContDiffOn ℝ ∞ (push B) (dilate '' V) := by
  refine dilate.contDiff.comp_contDiffOn (h.comp dilate.symm.contDiff.contDiffOn ?_)
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

theorem fderiv_pull (s : E3 → ℝ) (x : E3) :
    fderiv ℝ (s ∘ dilate.symm) x = (-1 / 2 : ℝ) • fderiv ℝ s (dilate.symm x) :=
  fderiv_comp_smul (f := s) (-1 / 2 : ℝ)

theorem gradient_pull (s : E3 → ℝ) (x : E3) :
    gradient (s ∘ dilate.symm) (dilate x) = (-1 / 2 : ℝ) • gradient s x := by
  rw [gradient, fderiv_pull, ContinuousLinearEquiv.symm_apply_apply, map_smulₛₗ]
  rfl

theorem fderiv_scaled (c : ℝ) (s : E3 → ℝ) (x : E3) :
    fderiv ℝ (scaled c s) x = (c * (-1 / 2)) • fderiv ℝ s (dilate.symm x) := by
  rw [scaled, fderiv_const_smul_field, Pi.smul_apply, fderiv_pull, smul_smul]

theorem gradient_scaled (c : ℝ) (s : E3 → ℝ) (x : E3) :
    gradient (scaled c s) x = (c * (-1 / 2)) • gradient s (dilate.symm x) := by
  rw [gradient, fderiv_scaled, map_smulₛₗ]
  rfl

theorem fderiv_push (B : E3 → E3) (x : E3) :
    fderiv ℝ (push B) (dilate x) = fderiv ℝ B x := by
  change fderiv ℝ ((-2 : ℝ) • fun y : E3 => B ((-1 / 2 : ℝ) • y)) (dilate x) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, ← back_apply,
    ContinuousLinearEquiv.symm_apply_apply, smul_smul]
  norm_num

theorem strength_push (B : E3 → E3) : strengthSq (push B) = scaled 4 (strengthSq B) := by
  funext y
  obtain ⟨x, rfl⟩ := dilate.surjective y
  rw [scaled_apply, strengthSq, push_apply, norm_smul, Real.norm_eq_abs, strengthSq]
  norm_num
  ring

theorem pairing_push (B : E3 → E3) (x : E3) :
    angularPairing (push B) (cross north) (dilate x) = 4 * angularPairing B (cross north) x := by
  rw [angularPairing, push_apply, K_dilate, real_inner_smul_left, real_inner_smul_right,
    angularPairing]
  ring

theorem tangent_push (B : E3 → E3) :
    fieldTangent (push B) = (-1 : ℝ) • (fieldTangent B ∘ dilate.symm) := by
  funext y
  obtain ⟨x, rfl⟩ := dilate.surjective y
  rw [Pi.smul_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
    fieldTangent, fieldTangent, push_apply, norm_smul, Real.norm_eq_abs, mul_inv,
    smul_smul, smul_smul]
  congr 1
  norm_num
  ring

/-- The curvature vector in physical coordinates, including its reversal. -/
theorem curvature_push (B : E3 → E3) (x : E3) :
    fieldCurvature (push B) (dilate x) = (-1 / 2 : ℝ) • fieldCurvature B x := by
  have hd : fderiv ℝ (fieldTangent B ∘ dilate.symm) (dilate x) =
      (-1 / 2 : ℝ) • fderiv ℝ (fieldTangent B) x := by
    change fderiv ℝ (fun y => fieldTangent B ((-1 / 2 : ℝ) • y)) (dilate x) = _
    rw [fderiv_comp_smul, ← back_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [fieldCurvature, tangent_push, fderiv_const_smul_field, Pi.smul_apply, hd,
    Pi.smul_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
    smul_apply, smul_apply, map_smul,
    smul_smul, smul_smul, fieldCurvature]
  norm_num

/-- The Hessian in the original ambient basis, without changing the test vectors. -/
theorem hessian_scaled (s : E3 → ℝ) (x : E3) :
    primitiveHessian (scaled (-8) s) (dilate x) = (-2 : ℝ) • primitiveHessian s x := by
  have hg : gradient (scaled (-8) s) =
      (4 : ℝ) • fun y : E3 => gradient s ((-1 / 2 : ℝ) • y) := by
    funext y
    rw [gradient_scaled, Pi.smul_apply, back_apply]
    norm_num
  rw [primitiveHessian, hg, fderiv_const_smul_field, Pi.smul_apply,
    fderiv_comp_smul, ← back_apply, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    primitiveHessian]
  congr 1
  norm_num

theorem signature {G : Set E3} {s : E3 → ℝ}
    (h : HasPrimitiveSignature G (cross north) s 1 1) :
    HasPrimitiveSignature (dilate '' G) (cross north) (scaled (-8) s) 1 (-1) where
  cases := h.cases
  sign := Or.inr rfl
  rank := by
    rintro _ ⟨x, hx, rfl⟩
    rw [primitiveRank, hessian_scaled]
    change Module.finrank ℝ (LinearMap.range ((-2 : ℝ) • (primitiveHessian s x).toLinearMap)) = 1
    rw [LinearMap.range_smul _ _ (by norm_num)]
    exact h.rank x hx
  symmetric := by
    rintro _ ⟨x, hx, rfl⟩ u v
    simp only [hessian_scaled, smul_apply, real_inner_smul_right,
      h.symmetric x hx u v]
  tangent := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hessian_scaled, K_dilate, smul_apply, map_smul,
      h.tangent x hx, smul_zero, smul_zero]
  semidefinite := by
    rintro _ ⟨x, hx, rfl⟩ v
    rw [hessian_scaled, smul_apply, real_inner_smul_right]
    linarith [h.semidefinite x hx v]
  definite := by norm_num

end

end QS.RankOneCircleWitness
