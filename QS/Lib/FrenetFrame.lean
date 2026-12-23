module

public import QS.Defs.Frenet
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! The Frenet equations `T' = κN`, `N' = -κT + τL`, `L' = -τN` for a unit-speed `C³` curve with
constant curvature `κ > 0` and constant torsion `τ`, in the conventions of `QS/Defs/Frenet.lean`
(see `statements/ClosedFrenetCircle.md`). Periodicity is not used here. -/

public section

namespace QS

namespace HasConstantFrenetData

variable {γ : ℝ → E3} {P κ τ : ℝ}

theorem differentiable (h : HasConstantFrenetData γ P κ τ) : Differentiable ℝ γ :=
  h.regularity.differentiable (by norm_num)

theorem differentiable_deriv (h : HasConstantFrenetData γ P κ τ) : Differentiable ℝ (deriv γ) :=
  have hT : ContDiff ℝ 2 (deriv γ) := h.regularity.deriv'
  hT.differentiable (by norm_num)

theorem differentiable_deriv_deriv (h : HasConstantFrenetData γ P κ τ) :
    Differentiable ℝ (deriv (deriv γ)) :=
  have hT : ContDiff ℝ 2 (deriv γ) := h.regularity.deriv'
  have hA : ContDiff ℝ 1 (deriv (deriv γ)) := hT.deriv'
  hA.differentiable one_ne_zero

theorem normal_eq (h : HasConstantFrenetData γ P κ τ) :
    Frenet.normal γ = fun s => κ⁻¹ • deriv (deriv γ) s := by
  funext s
  simp only [Frenet.normal, h.curvature_eq s]

theorem deriv_deriv_eq (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    deriv (deriv γ) s = κ • Frenet.normal γ s := by
  rw [h.normal_eq, smul_smul, mul_inv_cancel₀ h.curvature_pos.ne', one_smul]

theorem norm_normal (h : HasConstantFrenetData γ P κ τ) (s : ℝ) : ‖Frenet.normal γ s‖ = 1 := by
  have hk := h.curvature_eq s
  unfold Frenet.curvature at hk
  rw [h.normal_eq, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h.curvature_pos, hk,
    inv_mul_cancel₀ h.curvature_pos.ne']

theorem norm_tangent_sq (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    inner ℝ (deriv γ s) (deriv γ s) = 1 := by
  rw [real_inner_self_eq_norm_sq, h.unit_speed s, one_pow]

theorem hasDerivAt_tangent (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    HasDerivAt (deriv γ) (κ • Frenet.normal γ s) s := by
  rw [← h.deriv_deriv_eq]
  exact (h.differentiable_deriv s).hasDerivAt

theorem inner_tangent_normal (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    inner ℝ (deriv γ s) (Frenet.normal γ s) = 0 := by
  have h1 := inner_eq_zero_of_norm_const (h.hasDerivAt_tangent s) h.unit_speed
  rw [inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left h.curvature_pos.ne'

theorem differentiable_normal (h : HasConstantFrenetData γ P κ τ) :
    Differentiable ℝ (Frenet.normal γ) := by
  rw [h.normal_eq]
  exact h.differentiable_deriv_deriv.const_smul κ⁻¹

theorem binormal_eq (s : ℝ) :
    Frenet.binormal γ s = cross (deriv γ s) (Frenet.normal γ s) := rfl

theorem norm_binormal (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    ‖Frenet.binormal γ s‖ = 1 := by
  rw [binormal_eq, norm_cross_of_perp (h.unit_speed s), h.norm_normal s]
  rw [real_inner_comm]
  exact h.inner_tangent_normal s

theorem inner_normal_binormal (s : ℝ) :
    inner ℝ (Frenet.normal γ s) (Frenet.binormal γ s) = 0 := by
  rw [binormal_eq]
  exact inner_cross_perp_left _ _

theorem inner_binormal_tangent (s : ℝ) :
    inner ℝ (Frenet.binormal γ s) (deriv γ s) = 0 := by
  rw [binormal_eq]
  exact inner_cross_self_left _ _

/-- The second Frenet equation `N' = -κT + τL`. -/
theorem deriv_normal_eq (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    deriv (Frenet.normal γ) s = (-κ) • deriv γ s + τ • Frenet.binormal γ s := by
  have hN := (h.differentiable_normal s).hasDerivAt
  have hdec := eq_frame_sum (h.unit_speed s) (h.norm_normal s) (h.inner_tangent_normal s)
    (deriv (Frenet.normal γ) s)
  have h1 := inner_deriv_sum_eq_zero (h.hasDerivAt_tangent s) hN h.inner_tangent_normal
  rw [inner_smul_left, real_inner_self_eq_norm_sq, h.norm_normal s] at h1
  have h2 := inner_eq_zero_of_norm_const hN (h.norm_normal)
  have h3 := h.torsion_eq s
  unfold Frenet.torsion at h3
  have hA : inner ℝ (deriv (Frenet.normal γ) s) (deriv γ s) = -κ := by
    rw [real_inner_comm]
    simp at h1
    linarith
  have hB : inner ℝ (deriv (Frenet.normal γ) s) (Frenet.normal γ s) = 0 := by
    rw [real_inner_comm]
    exact h2
  rw [← binormal_eq, hA, hB, h3, zero_smul, add_zero] at hdec
  exact hdec

theorem hasDerivAt_normal (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    HasDerivAt (Frenet.normal γ) ((-κ) • deriv γ s + τ • Frenet.binormal γ s) s := by
  rw [← h.deriv_normal_eq]
  exact (h.differentiable_normal s).hasDerivAt

/-- The third Frenet equation `L' = -τN`. -/
theorem hasDerivAt_binormal (h : HasConstantFrenetData γ P κ τ) (s : ℝ) :
    HasDerivAt (Frenet.binormal γ) ((-τ) • Frenet.normal γ s) s := by
  have H := hasDerivAt_cross (h.hasDerivAt_tangent s) (h.hasDerivAt_normal s)
  show HasDerivAt (fun s => cross (deriv γ s) (Frenet.normal γ s)) _ s
  convert H using 1
  rw [cross_add_right', cross_smul_right', cross_smul_right', cross_smul_left', cross_self_eq_zero,
    cross_self_eq_zero, binormal_eq, cross_cross_eq, h.inner_tangent_normal, h.norm_tangent_sq]
  simp

end HasConstantFrenetData

end QS
