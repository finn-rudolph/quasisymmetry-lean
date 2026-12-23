module

public import QS.Proofs.MixedArcFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The normalized time derivative δ = D/x on the chart coordinates. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Angular

variable {L l N g i a t Y u b : K} {c : Profile}

variable {I w iw m f x y T J G k : K} {D : K → K}

namespace Frame

variable (r : Frame D I c w iw m f x y T J L G g k N i a t Y u b)

include r

theorem dl : radial D x L = L*(2+L*(1+algebraMap ℝ K c.e*t)/2) := by
  rw [radial,r.state.dl,r.κ]
  have := r.xn
  field_simp <;> ring

theorem dinv : radial D x L⁻¹ = -(2+L*(1+algebraMap ℝ K c.e*t)/2)*L⁻¹ := by
  have hd := radial_deriv r.state.s.hC.deriv x
  rw [hd.inv r.state.l0,r.dl]
  have := r.state.l0
  field_simp

theorem dg : radial D x g = L*(1+algebraMap ℝ K c.e*t)*g/2 := by
  rw [radial,r.state.dig,r.κ]
  have := r.xn
  field_simp

theorem da : radial D x a = -a^2*mass i L⁻¹ g a t Y := by
  have hd := radial_deriv r.state.s.hC.deriv x
  have he : radial D x m = mass i L⁻¹ g a t Y := by
    rw [radial,r.dm,mul_div_cancel_left₀ _ r.xn]
  rw [show radial D x a = radial D x m⁻¹ by rw [r.a0],hd.inv r.mn,he,← r.a0]
  ring

theorem dn : radial D x N =
    N*(-(L*(1+algebraMap ℝ K c.e*t))/2-2*a*mass i L⁻¹ g a t Y) := by
  have hd := radial_deriv r.state.s.hC.deriv x
  have hm : radial D x m = mass i L⁻¹ g a t Y := by
    rw [radial,r.dm,mul_div_cancel_left₀ _ r.xn]
  have hg : radial D x G = -(L*(1+algebraMap ℝ K c.e*t))/2*G := by
    rw [radial,r.state.dg,r.κ]
    have := r.xn
    field_simp
  rw [r.n,hd.div (pow_ne_zero _ r.mn),hd.sq,hm,hg,r.a0]
  have := r.mn
  field_simp <;> ring

theorem dt : radial D x t =
    t*(speed (algebraMap ℝ K c.e) L N t Y u+a*mass i L⁻¹ g a t Y) := by
  have hd := r.state.s.hC.deriv
  have e := congrArg D r.tm
  rw [hd.mul,hd.inv r.xn,r.dm,r.dx] at e
  rw [radial,e]
  generalize speed (algebraMap ℝ K c.e) L N t Y u = R
  generalize mass i L⁻¹ g a t Y = M
  rw [r.tm,r.a0]
  have := r.mn
  have := r.xn
  field_simp <;> ring

theorem du : radial D x u = turn (algebraMap ℝ K c.e) L N t Y u b := by
  have hd := r.state.s.hC.deriv
  have e := congrArg D r.u0
  rw [hd.mul,hd.mul,r.di,zero_mul,zero_add,hd.inv r.xn,r.dx,r.dT,r.xt] at e
  rw [radial,turn]
  apply mul_left_cancel₀ r.inn
  rw [← mul_div_assoc,e]
  have := r.xn
  field_simp <;> ring

theorem db : radial D x b =
    torque (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
      (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
      (algebraMap ℝ K (c.higher 2 2)) L L⁻¹ N g i a t Y u b := by
  have hd := r.state.s.hC.deriv
  have e := congrArg D r.b0
  rw [hd.mul,hd.mul,r.di,zero_mul,zero_add,hd.sq,hd.inv r.xn,r.dx,r.dk,r.xk] at e
  rw [radial]
  apply mul_left_cancel₀ r.inn
  rw [← mul_div_assoc,e]
  have := r.xn
  field_simp <;> ring

end Frame

end Angular

end
end QS.RankMixed.MixedArc
