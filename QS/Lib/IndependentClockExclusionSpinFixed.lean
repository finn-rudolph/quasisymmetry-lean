module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The high-spin residue system in the slow case has no stationary point
over any field of characteristic zero. -/

@[expose] public section

namespace QS.ClockExclusion

variable {K : Type*} [Field K] [CharZero K]

structure SpinPoint (x v h z : K) : Prop where
  tilt : x^2-1+2*z = 0
  spin : (h-2*v+2*x)*z = 0
  rate : v*x/2+2*v*h+x*h/2-2*h^2+3*z/2+1/4 = 0
  momentum : 4*v^2-5*v*x/2-6*v*h-21*x^2/8-13*x*h/4+8*h^2+1/4 = 0
  curl : 13*h*x+5*x^2+10*z-1 = 0

namespace SpinPoint

variable {x v h z : K} (p : SpinPoint x v h z)
include p

theorem product : x*h = -4/13 := by linear_combination p.curl/13-5*p.tilt/13

theorem flat (hz : z = 0) : False := by
  have hs : x^2 = 1 := by linear_combination p.tilt-2*hz
  have hh : h = -4*x/13 := by linear_combination x*p.product-h*hs
  have hv : v*x = -21/26 := by
    have hr := p.rate
    rw [hh,hz] at hr
    linear_combination -(26/3)*hr-(116/39)*hs
  have hv' : v = -21*x/26 := by linear_combination x*hv-v*hs
  have hu := p.momentum
  rw [hv',hh] at hu
  apply (show (3407/1352:K) ≠ 0 by norm_num)
  linear_combination hu-(3069/1352)*hs

theorem coupled (hz : z ≠ 0) : False := by
  have hv : v = x+h/2 := by
    linear_combination -(1/2)*((mul_eq_zero.mp p.spin).resolve_right hz)
  have hz' : z = (1-x^2)/2 := by linear_combination p.tilt/2
  have hr := p.rate
  have hu := p.momentum
  rw [hv,hz'] at hr
  rw [hv] at hu
  have ha : 169*x^4-104*x^2+64 = 0 := by
    linear_combination -676*x^2*hr + (1859*x^2 - 676*(x*h-4/13))*p.product
  have hb : -1521*x^4+3042*x^2+768 = 0 := by
    linear_combination 1352*x^2*hu + (8788*x^2 - 8112*(x*h-4/13))*p.product
  have hc : x^2 = -1344/2106 := by linear_combination (9*ha+hb)/2106
  rw [show x^4 = (x^2)^2 by ring,hc] at ha
  norm_num at ha

theorem impossible : False := by
  by_cases hz : z = 0
  · exact p.flat hz
  exact p.coupled hz

end SpinPoint
end QS.ClockExclusion
