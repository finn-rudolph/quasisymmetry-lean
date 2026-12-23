module

public import QS.Lib.ClockCurveBranchModel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Recover the velocity by differentiating kh and dividing by kh.
Riccati determines X except at index 2. -/

@[expose] public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock

noncomputable section

def clock (u : Curve) (r : ℂ) : Ser := (c (-r)*u.z)⁻¹

structure Has (z : Point) {w : EndPlace z.u} {B : Base w} (l : Layer B) : Prop where
  phase : B.h = clock z.u z.r
  coeff : z.u.Coeff z.r z.L
  spin : z.t^2 = z.u.g
  hs : z.s = l.s
  hd : z.δ = l.δ
  hc : z.χ = l.χ
  curv : l.J (z.u.k * B.h) (z.t/z.u.n) (-z.L*(z.t/z.u.n)) (z.t/z.u.n) ((z.t/z.u.n)*z.k)
  tors : l.J (z.u.Y * B.h) (z.u.g/z.u.n) ((2-2*z.L)*(z.u.g/z.u.n))
    (4*(z.u.g/z.u.n)) ((z.u.g/z.u.n)*z.y)
  tilt : l.J z.u.x (rate z.u) (2*rate z.u) 0 (rate z.u*z.x)

namespace Has
variable {z : Point} {w : EndPlace z.u} {B : Base w} {l : Layer B} (h : Has z l)
include h

theorem nt : z.t ≠ 0 := fun he => h.coeff.ng (by rw [← h.spin,he]; ring)

theorem inv : l.J (z.u.k⁻¹ * B.h ^ (-1:ℤ)) (z.t⁻¹*z.u.n) (z.L*(z.t⁻¹*z.u.n))
    (-(z.t⁻¹*z.u.n)) ((z.t⁻¹*z.u.n)*(-z.k+z.δ*z.L^2+-2*z.χ*z.L)) := by
  rw [zpow_neg,zpow_one,← mul_inv]
  have hn := z.u.nn
  have ht := h.nt
  rw [h.hd,h.hc]
  convert h.curv.inv (div_ne_zero ht hn) using 1 <;> field_simp
  ring

def lastP (z : Point) := z.x + z.s*z.k - z.δ*z.L^2 + 5/2*z.χ*z.L

theorem velocity : l.J z.u.p 0 (rate z.u*(2-z.L)) (rate z.u*(3/2)) (rate z.u*lastP z) := by
  have hd := h.curv.Der (mul_mem z.u.state.1 B.hm)
  have he := (hd.mul (h.curv.inv (div_ne_zero h.nt z.u.nn))).add h.tilt
  have hp : derivative ℂ (z.u.k*B.h)*(z.u.k*B.h)⁻¹ =
      z.u.P + c (rate z.u) := by
    rw [derivative_mul,B.dh,P]
    have hn := z.u.nk
    have hh := B.hn
    field_simp
  rw [hp,add_right_comm,← z.u.pn] at he
  have hn := z.u.nn
  have ht := h.nt
  rw [lastP,h.hs,h.hd,h.hc]
  convert he.sub (Layer.J.const l (rate z.u)) using 1 <;> field_simp <;> ring

theorem p_iter (j : ℕ) :
    l.J ((derivative ℂ)^[j] z.u.p) 0
      ((rate z.u)^(j+1)*(2-z.L)) ((rate z.u*(3/2))^(j+1))
      ((rate z.u)^(j+1)*z.s^j*lastP z) := by
  induction j with
  | zero => simpa only [Function.iterate_zero_apply,zero_add,pow_one,pow_zero,mul_one] using h.velocity
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    convert ih.Der (Expansion.mem_iter z.u.state.2.2.2.2.1 j) using 1 <;>
      simp only [h.hs,pow_succ] <;> ring

theorem y_iter (j : ℕ) :
    l.J (((derivative ℂ)^[j] z.u.Y)*B.h)
      ((Complex.I*z.u.n)^j*(z.u.g/z.u.n))
      (if j = 0 then (2-2*z.L)*(z.u.g/z.u.n) else 0)
      ((rate z.u*(1/2))^j*4*(z.u.g/z.u.n))
      ((rate z.u*(z.s-1))^j*(z.u.g/z.u.n)*z.y) := by
  induction j with
  | zero => simpa using h.tors
  | succ j ih =>
    have hh := (ih.Der (mul_mem (Expansion.mem_iter z.u.state.2.2.2.2.2 j) B.hm)).sub
      (ih.smul (rate z.u))
    rw [Function.iterate_succ_apply',ite_eq_right (Nat.succ_ne_zero _)]
    convert hh using 1 <;> simp only [derivative_mul,B.dh,h.hs,rate,pow_succ] <;> ring

theorem riccati : (z.s-2)*z.x+4*z.χ = 0 := by
  have hy := h.tors.mul (Layer.J.h l)
  have hw := h.curv.inv (div_ne_zero h.nt z.u.nn)
  have hi := (Layer.J.h l).mul hw
  have hk := hi.mul hi
  have hh := ((h.tilt.Der z.u.state.2.2.2.1).sub (h.tilt.mul h.tilt)).sub
    (((Layer.J.const l 1).sub (hk.mul hk)).smul (z.u.n^2))
  have hz := hh.sub ((hy.mul (hw.mul hw)).smul (2*z.u.n))
  have hh' : z.u.Y*B.h*B.h*((z.u.k*B.h)⁻¹*(z.u.k*B.h)⁻¹) = z.u.Y/z.u.K := by
    rw [K]
    have hk' := z.u.nk
    have hb := B.hn
    field_simp
  rw [hh',show B.h*(z.u.k*B.h)⁻¹ = z.u.k⁻¹ by
        have hb := B.hn
        rw [mul_inv, mul_left_comm,mul_inv_cancel₀ hb,mul_one],
      ← pow_two z.u.k⁻¹, inv_pow,← K,← pow_two z.u.K⁻¹,map_one,map_pow,map_mul c 2,map_ofNat,← pow_two z.u.x,
      z.u.Dx,← mul_div_assoc] at hz
  rw [show ∀ a b c : Ser, a+b+c-a-b-c = 0 by intros;ring] at hz
  have hr := hz.coef
  have hn := z.u.nn
  have ht := h.nt
  simp only [← h.hs,← h.hc,← h.spin,rate,zero_mul,mul_zero,add_zero,zero_add,sub_zero] at hr
  field_simp at hr
  replace hr := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero 2 hn)
  rw [Complex.I_sq] at hr
  linear_combination -hr

end Has
end
end QS.ClockCurve.Curve.Branch
