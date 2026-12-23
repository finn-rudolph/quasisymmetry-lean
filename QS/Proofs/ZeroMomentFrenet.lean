module

public import QS.Defs.Frenet
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The Frenet equations `T' = kN`, `N' = -kT + τL`, `L' = -τN` for a smooth unit-speed curve with
positive, possibly varying, curvature, in the conventions of `QS/Defs/Frenet.lean`. The
same arguments as `QS/Lib/FrenetFrame.lean` without constancy. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff

namespace Frenet3

variable {η : ℝ → E3} (hs : ContDiff ℝ ∞ η) (hu : ∀ l, ‖deriv η l‖ = 1)
  (hk : ∀ l, 0 < Frenet.curvature η l)

include hs in
theorem differentiable_deriv : Differentiable ℝ (deriv η) :=
  (contDiff_infty_iff_deriv.1 hs).2.differentiable (by simp)

include hs in
theorem differentiable_deriv_deriv : Differentiable ℝ (deriv (deriv η)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hs).2).2.differentiable (by simp)

include hk in
theorem deriv_deriv_eq (l : ℝ) :
    deriv (deriv η) l = Frenet.curvature η l • Frenet.normal η l := by
  unfold Frenet.normal
  rw [smul_smul, mul_inv_cancel₀ (hk l).ne', one_smul]

include hs hk in
theorem hasDerivAt_tangent (l : ℝ) :
    HasDerivAt (deriv η) (Frenet.curvature η l • Frenet.normal η l) l := by
  rw [← deriv_deriv_eq hk]
  exact (differentiable_deriv hs l).hasDerivAt

include hk in
theorem norm_normal (l : ℝ) : ‖Frenet.normal η l‖ = 1 := by
  have h := hk l
  unfold Frenet.curvature at h
  unfold Frenet.normal Frenet.curvature
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

include hs hu hk in
theorem inner_tangent_normal (l : ℝ) : inner ℝ (deriv η l) (Frenet.normal η l) = 0 := by
  have h1 := inner_eq_zero_of_norm_const (hasDerivAt_tangent hs hk l) hu
  rw [inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hk l).ne'

include hs hk in
theorem differentiable_normal : Differentiable ℝ (Frenet.normal η) := by
  have hc : Differentiable ℝ (Frenet.curvature η) := fun l =>
    ((differentiable_deriv_deriv hs l).norm ℝ (norm_pos_iff.1 (hk l)))
  show Differentiable ℝ (fun l => (Frenet.curvature η l)⁻¹ • deriv (deriv η) l)
  exact (hc.inv fun l => (hk l).ne').smul (differentiable_deriv_deriv hs)

theorem binormal_eq (l : ℝ) : Frenet.binormal η l = cross (deriv η l) (Frenet.normal η l) := rfl

include hs hu hk in
theorem norm_binormal (l : ℝ) : ‖Frenet.binormal η l‖ = 1 := by
  have hp : inner ℝ (Frenet.normal η l) (deriv η l) = 0 := by
    rw [real_inner_comm]
    exact inner_tangent_normal hs hu hk l
  rw [binormal_eq, norm_cross_of_perp (hu l) hp, norm_normal hk l]

theorem inner_normal_binormal (l : ℝ) :
    inner ℝ (Frenet.normal η l) (Frenet.binormal η l) = 0 := by
  rw [binormal_eq]
  exact inner_cross_perp_left _ _

theorem inner_binormal_tangent (l : ℝ) :
    inner ℝ (Frenet.binormal η l) (deriv η l) = 0 := by
  rw [binormal_eq]
  exact inner_cross_self_left _ _

include hs hu hk in
/-- `N' = -kT + τL`. -/
theorem hasDerivAt_normal (l : ℝ) :
    HasDerivAt (Frenet.normal η)
      ((-Frenet.curvature η l) • deriv η l + Frenet.torsion η l • Frenet.binormal η l) l := by
  have hN := (differentiable_normal hs hk l).hasDerivAt
  have hdec := eq_frame_sum (hu l) (norm_normal hk l) (inner_tangent_normal hs hu hk l)
    (deriv (Frenet.normal η) l)
  have h1 := inner_deriv_sum_eq_zero (hasDerivAt_tangent hs hk l) hN
    (inner_tangent_normal hs hu hk)
  rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_normal hk l] at h1
  have h2 := inner_eq_zero_of_norm_const hN (norm_normal hk)
  have hA : inner ℝ (deriv (Frenet.normal η) l) (deriv η l) = -Frenet.curvature η l := by
    rw [real_inner_comm]
    simp at h1
    linarith
  have hB : inner ℝ (deriv (Frenet.normal η) l) (Frenet.normal η l) = 0 := by
    rw [real_inner_comm]
    exact h2
  have h3 : inner ℝ (deriv (Frenet.normal η) l) (cross (deriv η l) (Frenet.normal η l)) =
      Frenet.torsion η l := rfl
  rw [hA, hB, h3, zero_smul, add_zero, ← binormal_eq] at hdec
  rw [← hdec]
  exact hN

include hs hu hk in
/-- `L' = -τN`. -/
theorem hasDerivAt_binormal (l : ℝ) :
    HasDerivAt (Frenet.binormal η) ((-Frenet.torsion η l) • Frenet.normal η l) l := by
  have H := hasDerivAt_cross (hasDerivAt_tangent hs hk l) (hasDerivAt_normal hs hu hk l)
  show HasDerivAt (fun l => cross (deriv η l) (Frenet.normal η l)) _ l
  convert H using 1
  have hTT : inner ℝ (deriv η l) (deriv η l) = 1 := by
    rw [real_inner_self_eq_norm_sq, hu l, one_pow]
  rw [cross_add_right', cross_smul_right', cross_smul_right', cross_smul_left', cross_self_eq_zero,
    cross_self_eq_zero, binormal_eq, cross_cross_eq, inner_tangent_normal hs hu hk l, hTT]
  simp

end Frenet3

end QS.ZeroMoment
