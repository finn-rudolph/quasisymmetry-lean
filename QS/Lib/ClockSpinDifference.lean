module

public import QS.Lib.ClockSpinDefect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The derivative of the regular remainder of f is small. The pole of (D K + 4 n A/3) matches
that of (V−1/2)D f. The remaining constant is purely imaginary. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries IntermediateField
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w : EndPlace u} {t a b x y z : ℂ}

def v₀ (u : Curve) := (28*u.W-91*u.d₀+620)/252

theorem real_v₀ (u : Curve) : conj (v₀ u) = v₀ u := by
  simp only [v₀,map_mul,map_add,map_sub,map_div₀,map_ofNat,realD,realW]

theorem diff_eq (u : Curve) :
    derivative ℂ u.K - 2*c (u.n*(-2/3))*u.A = 2*u.K*(u.p-c (1/3)*u.x) := by
  have hn := u.cn
  rw [u.DK,Curve.A,u.pn,map_mul]
  have hh : c (-2/3) = c (1/3)-1 := by rw [← map_one c,← map_sub]; congr 1; ring
  rw [hh]
  field_simp
  ring

namespace SlowJet

variable (h : SlowJet w t a b x y z)
include h

theorem f_rate :
    AtValue w (derivative ℂ u.f-c (-2*Complex.I*t)*u.k)
      (3*Complex.I*(3/2-a)/u.n) := by
  have hm : remainder u t ∈ u.E :=
    sub_mem (sub_mem u.f_mem (C_mem _ _)) (mul_mem (C_mem _ _) u.state.1)
  have hd := w.D_small hm h.rem_reg
  change w.small (derivative ℂ (u.f-c (center u)-c (principal u t)*u.k)) at hd
  rw [map_sub,map_sub,derivative_mul,derivative_C,derivative_C,zero_mul,zero_add,sub_zero,
    show derivative ℂ u.k = u.P*u.k by rw [Curve.P,div_mul_cancel₀ _ u.nk]] at hd
  have hp := h.P_jet
  unfold Jet at hp
  have hv := hd.add (hp.mul (w.const (principal u t)))
  have he : -2*Complex.I*t = speed₀ u*principal u t := by
    rw [speed₀,principal]
    have hn := u.nn
    field_simp
  have hc : 3*Complex.I*(3/2-a)/u.n = Complex.I*t*(3/2-a)*principal u t := by
    rw [principal]
    have hn := u.nn
    field_simp
    linear_combination (3-2*a)*h.spin
  unfold AtValue
  convert hv using 1
  rw [he,hc,map_mul c (speed₀ u),map_mul c (Complex.I*t*(3/2-a))]
  ring

theorem K_rate :
    AtValue w (derivative ℂ u.K-2*c (u.n*(-2/3))*u.A - c (-2*Complex.I*t*v₀ u)*u.k)
      (2*(beta u y-(1/3)*beta u x)) := by
  have hj := h.jet.p.sub (Two.mul h.hk (Two.const w (1/3)) h.jet.x)
  simp only [slow,zero_mul,add_zero] at hj
  have he : Complex.I*u.n*(2/3-1) - (1/3)*(-Complex.I*u.n) = 0 := by ring
  have ha : -Complex.I*t*a - (1/3)*(-Complex.I*t*(3/2)) = -Complex.I*t*v₀ u := by
    rw [h.first.1,slowV,v₀]
    ring
  rw [he,ha,Two,Jet,map_zero,sub_zero] at hj
  unfold AtValue
  convert hj.mul (w.const 2) using 1
  have hq : -2*Complex.I*t*v₀ u = -Complex.I*t*v₀ u*2 := by ring
  rw [diff_eq,Curve.K,hq,map_mul c (-Complex.I*t*v₀ u),map_mul c 2,map_ofNat,beta,beta]
  ring

theorem J3 : ∃ e : ℂ, conj e = -e ∧ w.small (u.spinDiff (-2/3) (v₀ u)-c e) := by
  have hr := h.K_rate.minus ((AtValue.fixed w (v₀ u)).mul h.f_rate)
  refine ⟨2*(beta u y-(1/3)*beta u x) - v₀ u*(3*Complex.I*(3/2-a)/u.n),?_,?_⟩
  swap
  · unfold AtValue at hr
    convert hr using 1
    rw [spinDiff,map_mul c (-2*Complex.I*t)]
    ring
  have ha : conj a = a := by rw [h.first.1,realV]
  have hx : conj x = x := by rw [h.tilt_next.1,realX]
  simp only [beta,map_sub,map_mul,map_neg,map_div₀,map_ofNat,map_one,Complex.conj_I,u.n_conj,
    h.realY,ha,hx,real_v₀]
  ring

end SlowJet

end

end QS.ClockCurve.Curve.SpinJet
