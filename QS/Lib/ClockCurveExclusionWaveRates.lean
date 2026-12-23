module

public import QS.Lib.ClockCurveExclusionWaveParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Angular formulas for the connection. In the expression for
Y the Riccati equation cancels the second harmonics directly. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

variable {u : Curve} {r L : ℂ}

theorem diff_two : derivative ℂ (2:Ser) = 0 := by
  rw [← map_ofNat c 2, derivative_C]

theorem angularDK (u : Curve) (r L : ℂ) :
    derivative ℂ (u.angularK r L) = 2*c u.n*(u.angularP r L-u.angularA r L) := by
  unfold angularK angularP angularA UV XV PV
  simp only [map_add, derivative_mul, derivative_pow, derivative_C, derivative_one, diff_two,
    u.phaseD, u.phaseDstar, Nat.cast_one, pow_one, map_mul c]
  ring

namespace Chart

variable (h : u.Chart r L)
include h

theorem angularDA :
    c u.n * derivative ℂ u.A + 2*u.scaledF - 2*u.angularK r L =
    2*(-(c u.g+c (conj u.g))-c (u.S L)*(u.phaseAt r+laurentConj (u.phaseAt r))) := by
  have he := congrArg (derivative ℂ) h.diff
  rw [derivative_mul,← map_pow,derivative_C,zero_mul,zero_add,map_pow] at he
  simp only [angularA,XV,map_add,map_sub,map_neg,derivative_mul,derivative_pow,derivative_C,
    diff_two,u.phaseD,u.phaseDstar,Nat.cast_one,pow_one,map_mul c] at he
  apply mul_left_cancel₀ u.cn
  rw [h.f_val,angularK,UV,radius]
  simp only [map_mul c,map_add c,map_ofNat c,map_one c]
  linear_combination he - 2*c u.n*(c u.g*u.phaseAt r^2+c (u.S L)*u.phaseAt r+
    c (conj u.g)*laurentConj (u.phaseAt r)^2+c (u.S L)*laurentConj (u.phaseAt r))*ci_sq

theorem p_eq : u.p = c u.n*u.angularP r L/u.angularK r L := by
  have hd := congrArg (derivative ℂ) h.sum
  rw [derivative_mul,← map_pow,derivative_C,zero_mul,zero_add,map_pow,u.DK,u.angularDK] at hd
  rw [u.pn,h.x_eq,eq_div_iff h.nK,add_mul,div_mul_cancel₀ _ h.nK,← h.sum]
  apply mul_left_cancel₀ two_ne
  linear_combination hd

theorem Y_eq : u.Y = u.angularY r L / (c u.n*u.angularK r L) := by
  have hx : u.K*u.x = c u.n*u.A := by rw [A,mul_div_cancel₀ _ u.cn]
  have he := u.cross_eq
  rw [cross,hx,h.p_eq] at he
  have hc := congrArg (· * u.angularK r L) he
  rw [mul_assoc 2,add_mul,mul_assoc,div_mul_cancel₀ _ h.nK,f] at hc
  rw [eq_div_iff (mul_ne_zero u.cn h.nK), angularY,ZV,u.phaseProd]
  change _ = _ * u.angularK r L - u.angularA r L * u.angularP r L
  have hh := h.angularDA
  rw [← h.diff]
  unfold scaledF at hh
  apply mul_left_cancel₀ two_ne
  linear_combination hc + u.angularK r L*hh - 2*u.angularK r L*h.sum

end Chart
end QS.ClockCurve.Curve
