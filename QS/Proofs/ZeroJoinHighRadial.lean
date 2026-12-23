module

public import QS.Proofs.ZeroJoinHighPhysical
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Radial components of the unit tangent and normal and their derivatives. -/

public section
namespace QS.Meridian.High

open Set
open scoped ContDiff

section
variable {f : Meridian} {U : Set E3} {x : E3} (h : f.Regular U) (hx : x ∈ U)
include h hx

theorem axis_N : inner ℝ f.e (f.N x) = f.t x*f.ρ x := by
  have he := h.dR_T hx
  rw [R_deriv] at he
  rw [← h.cross_TE hx,← inner_cross_eq,he,h.R_eq hx,smul_smul,
    real_inner_smul_left,real_inner_self_eq_norm_sq,h.norm_E hx,one_pow,mul_one]

theorem axis_T : inner ℝ f.e (f.T x) = -(f.z x*f.ρ x) := by
  have he := h.dR_N hx
  rw [R_deriv] at he
  rw [T,cross_swap,inner_neg_right,← inner_cross_eq,he,h.R_eq hx,smul_smul,
    real_inner_smul_left,real_inner_self_eq_norm_sq,h.norm_E hx,one_pow,mul_one]

end

namespace Point

variable (b : Point 0)

theorem rN : b.Rel (b.t*b.r) (fun x => inner ℝ b.f.e (b.f.N x)) :=
  (b.rt.mul b.rr).congr (contDiffOn_const.inner ℝ b.reg.smooth_N)
    fun _ hx => (axis_N b.reg hx).symm

theorem rT : b.Rel (b.n*b.r) (fun x => -inner ℝ b.f.e (b.f.T x)) :=
  (b.rn.mul b.rr).congr (contDiffOn_const.inner ℝ b.reg.smooth_T).neg
    fun _ hx => by rw [axis_T b.reg hx,neg_neg]; rfl

theorem circle : (b.t*b.r)^2 + (b.n*b.r)^2 = 1 := by
  refine ((b.rN.pow 2).add (b.rT.pow 2)).same Rel.one ?_
  intro x hx
  have h := congrArg (inner ℝ b.f.e) (b.reg.expand hx b.f.e)
  have he : ‖b.f.e‖ = 1 := b.join.setting.unit
  simp only [inner_add_right,real_inner_smul_right,Regular.eE,real_inner_self_eq_norm_sq,he] at h
  simp only [Pi.add_apply,Pi.pow_apply,Pi.one_apply]
  linear_combination -h

theorem Tn : b.T (b.n*b.r) = -b.k*(b.t*b.r) := by
  refine b.rT.T.same (b.rk.neg.mul b.rN) ?_
  intro x hx
  simp only [along,Pi.mul_apply,Pi.neg_apply,fderiv_fun_neg,neg_apply]
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) (b.reg.diff b.reg.smooth_T hx),
    b.reg.dT_T hx,real_inner_smul_right,fderiv_const_apply,zero_apply,inner_zero_left,add_zero,neg_mul]

theorem Ts : b.T (b.t*b.r) = b.k*(b.n*b.r) := by
  refine b.rN.T.same (b.rk.mul b.rT) ?_
  intro x hx
  simp only [along,Pi.mul_apply]
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) (b.reg.diff b.reg.smooth_N hx),
    b.reg.dN_T hx,real_inner_smul_right,fderiv_const_apply,zero_apply,inner_zero_left,add_zero,
    mul_neg,neg_mul]

theorem Tt : b.T b.t = b.k*b.n - b.t^2 := by
  let hd := b.j.domain
  have h := b.Ts
  rw [b.prodT,b.Tr] at h
  apply mul_right_cancel₀ b.r_ne
  linear_combination h

theorem Xn : b.X (b.n*b.r) = -b.ell*b.q*(b.t*b.r) := by
  refine b.rT.X.same ((b.re.neg.mul b.rq).mul b.rN) ?_
  intro x hx
  rw [along_X]
  simp only [along,Pi.mul_apply,Pi.neg_apply,fderiv_fun_neg,neg_apply]
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) (b.reg.diff b.reg.smooth_T hx),
    b.reg.dT_N hx,real_inner_smul_right,fderiv_const_apply,zero_apply,inner_zero_left,add_zero]
  ring

theorem Xr : b.X b.r = b.ell*(b.n*b.r) := by
  refine b.rr.X.same (b.re.mul (b.rn.mul b.rr)) ?_
  intro x hx
  rw [along_X]
  exact congrArg (b.f.ℓ x * ·) (div_mul_cancel₀ _ (b.reg.rho_pos hx).ne').symm

theorem Ce : b.C*b.ell = b.r := by
  unfold C
  linear_combination b.r * b.inv_e

theorem Crr : b.C*b.X (b.r^2) = 2*(b.n*b.r)*b.r^2 := by
  rw [sq,b.prodX,b.Xr]
  linear_combination (2*b.n*b.r^2)*b.Ce

theorem Cn (ht : b.q = b.t) :
    2*b.C*b.X (2*(b.n*b.r)) = (2*(b.n*b.r))^2-4 := by
  rw [b.prodX,b.Xn,ht,show b.X 2 = 0 from b.j.op.d2 true]
  linear_combination -(4*b.t^2*b.r)*b.Ce - 4*b.circle

theorem Wt : b.r^2 * b.T (2*(b.n*b.r)) = -(b.r*b.k) * b.T (b.r^2) := by
  rw [b.prodT,b.Tn,b.Trr,show b.T 2 = 0 from b.j.op.d2 false]
  ring

end Point
end QS.Meridian.High
