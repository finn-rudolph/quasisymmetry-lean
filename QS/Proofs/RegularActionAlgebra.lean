module

public import QS.Proofs.JointBoozerFrame
import QS.Lib.Vector3
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Pointwise vector algebra for `RegularAngularAction` (`statements/RegularAngularAction.md`).

* `triple_map`: `L a · (L b × L c) = det L · a · (b × c)` for a linear map `L` of `E3`, through
  Mathlib's `Module.Basis.det_comp` in the standard basis.
* `cross_frameField_frameField`: `W(β₁, γ₁) × W(β₂, γ₂) = (β₁γ₂ - β₂γ₁)/|B|² ∇s` for the tangent
  frame (`B × (∇s × B) = |B|² ∇s` when `B ⊥ ∇s`).
* `inner_cross_cross`: the Binet–Cauchy identity. -/

@[expose] public section

namespace QS.RegularAction

open JointBoozer

/-- The triple product is the determinant of the three vectors in the standard basis. -/
theorem triple_eq_det (a b c : E3) :
    inner ℝ a (cross b c) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c] := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, inner_eq_sum3, cross_apply_zero, cross_apply_one,
    cross_apply_two]
  ring

/-- **Triple products and determinants.** -/
theorem triple_map (L : E3 →L[ℝ] E3) (a b c : E3) :
    inner ℝ (L a) (cross (L b) (L c)) =
      LinearMap.det L.toLinearMap * inner ℝ a (cross b c) := by
  rw [triple_eq_det, triple_eq_det, ← Module.Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The Binet–Cauchy identity. -/
theorem inner_cross_cross (a b c d : E3) :
    inner ℝ (cross a b) (cross c d) =
      inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The cross product of two tangent frame vectors is normal: `W₁ × W₂ = (β₁γ₂ - β₂γ₁)/|B|² ∇s`. -/
theorem cross_frameField_frameField {B : E3 → E3} {s : E3 → ℝ} {x : E3}
    (hBn : inner ℝ (B x) (gradient s x) = 0) (hB : B x ≠ 0) (β₁ γ₁ β₂ γ₂ : ℝ) :
    cross (frameField B s β₁ γ₁ x) (frameField B s β₂ γ₂ x) =
      ((β₁ * γ₂ - β₂ * γ₁) * (‖B x‖ ^ 2)⁻¹) • gradient s x := by
  have hF : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  have hc : (‖B x‖ ^ 2)⁻¹ * (B x 0 ^ 2 + B x 1 ^ 2 + B x 2 ^ 2) = 1 := by
    rw [← norm_sq_eq_sum3]; exact inv_mul_cancel₀ hF
  rw [inner_eq_sum3] at hBn
  unfold frameField
  generalize (‖B x‖ ^ 2)⁻¹ = c at hc ⊢
  set D := β₁ * γ₂ - β₂ * γ₁
  apply E3.ext3 <;>
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cross_apply_zero, cross_apply_one,
    cross_apply_two]
  · linear_combination (D * c * gradient s x 0) * hc - (c ^ 2 * D * B x 0) * hBn
  · linear_combination (D * c * gradient s x 1) * hc - (c ^ 2 * D * B x 1) * hBn
  · linear_combination (D * c * gradient s x 2) * hc - (c ^ 2 * D * B x 2) * hBn

end QS.RegularAction
