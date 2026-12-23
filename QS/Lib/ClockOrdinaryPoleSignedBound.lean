module

public import QS.Lib.ClockOrdinaryPoleSignedSlots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the scale of q, the two factors in the first equation are
nonzero if k²/P ≪ q ≪ P. This supplies the sharp bound on q. On
the scale k²/P the same test and C eliminate bounded tilt. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Signed

open UnitPlace (component component_mem)

variable {u : Curve} {v : Place} {x y j s k a : ℂ} {T : Ser}

namespace Scale

variable (h : Scale u v x y j T s k a)

include h

theorem q (hc : Row.checks = true) :
    let b : ℂ := slope u v
    k*(2*b*(1+x)+u.d₀*x^2-6*x*(1+x)) -
    4*s*(1+x)*(-2*a^2-6*a*b+5*a*x+4*a-4*b^2+5*b*x+4*b+2*x^2+2*x) = 0 := by
  obtain ⟨Z,hz,hh⟩ := (Chart.toOrdinaryPole h.chart).tails
  have he := (h.input Z hz).checked h.root (Bool.and_eq_true_iff.mp hc).1 u.four_rows.1.q
  have hd : Code.d.val (env u v x j s k a Z) = u.d₀ := Values.d_val Z hh
  simp only [Row.q,Row.p,Form.sum,Form.prod,Form.sq,Form.val,hd] at he
  rw [← he]
  simp only [Row.x,Row.k,Row.s,Code.X,Code.Y,Code.R,Code.a,Code.b,Form.val,env,Values.env]
  norm_num
  ring

theorem cRow (hc : Row.checks = true) :
    let b : ℂ := slope u v
    (-6)*(1+x)*k*(-2*b^2+9*b*x+10*b+3*u.d₀*x^2-14*x^2-6*x+8) +
      12*s*(1+x)*(-2*a^3-8*a^2*b-17*a^2*x-12*a^2-2*a*b^2-37*a*b*x-32*a*b+
        21*a*x^2+42*a*x+16*a+12*b^3+6*b^2*x-4*b^2+45*b*x^2+56*b*x+16*b+18*x^3+
        26*x^2+8*x) = 0 := by
  obtain ⟨Z,hz,hh⟩ := (Chart.toOrdinaryPole h.chart).tails
  have he := (h.input Z hz).checked h.root (Bool.and_eq_true_iff.mp hc).2 u.four_rows.1.c
  have hd : Code.d.val (env u v x j s k a Z) = u.d₀ := Values.d_val Z hh
  simp only [Row.col,Row.p,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,hd] at he
  have hj : j ≠ 0 := by
    intro ht
    have hh := h.root
    norm_num [ht] at hh
  apply mul_left_cancel₀ hj
  rw [mul_zero,← he]
  simp only [Row.x,Row.k,Row.s,Row.j,Code.X,Code.Y,Code.R,Code.a,Code.b,Form.val,env,Values.env]
  norm_num
  ring

end Scale

def target (u : Curve) := u.k^2/u.P

theorem target_ne (u : Curve) : target u ≠ 0 := div_ne_zero (pow_ne_zero _ u.nk) (nP u)

theorem target_mem (u : Curve) : target u ∈ u.E :=
  div_mem (pow_mem u.state.1 2) (P_mem u)

namespace State

variable (h : State u v x y j)
include h

theorem order : rate u v (target u) = 2 - slope u v := by
  rw [rate,target,v.law.div (pow_ne_zero _ u.nk) (nP u),v.law.pow u.nk,slope,rate,sub_div,
    mul_div_cancel_right₀ _ (Chart.toOrdinaryPole h.chart).pole.ne]
  norm_num

theorem bound (hc : Row.checks = true) : component u j / target u ∈ v.reg := by
  by_contra he
  have hn := (div_ne_zero_iff.mp (large he).1).1
  let a := rate u v (component u j)
  let b := slope u v
  have hb : 1 < b := Steep.gt h.chart
  have ha : 2-b < a := by
    have hx := (large he).2
    rw [v.law.div hn (target_ne u)] at hx
    dsimp [a,b]
    rw [← h.order,rate,rate]
    rw [div_lt_iff_of_neg (Chart.toOrdinaryPole h.chart).pole,div_mul_cancel₀ _ (Chart.toOrdinaryPole h.chart).pole.ne]
    linarith
  have hl : a < b := by
    have hx := h.low.resolve_left (div_ne_zero hn (nP u))
    rw [v.law.div hn (nP u)] at hx
    dsimp [a,b,slope,rate]
    rw [div_lt_iff_of_neg (Chart.toOrdinaryPole h.chart).pole,div_mul_cancel₀ _ (Chart.toOrdinaryPole h.chart).pole.ne]
    linarith
  have hs : Scale u v x y j (component u j) 1 0 a := by
    refine ⟨h,hn,component_mem u j,h.low,Near.zero.mpr ?_,self v hn,rfl⟩
    rw [← div_div]
    exact flip he
  have hq := hs.q hc
  change (0:ℂ)*_ - 4*1*(1+x)*_ = 0 at hq
  rcases (Chart.toOrdinaryPole h.chart).residue_x (Chart.X h.chart) with hx|hx
  · change x = 0 at hx
    rw [hx] at hq
    have hh : ((a:ℂ)+b)*(a+2*(b:ℂ)-2) = 0 := by linear_combination hq/8
    exact (show (a+b)*(a+2*b-2) ≠ 0 from (mul_pos (by linarith) (by linarith)).ne')
      (by exact_mod_cast hh)
  · change x = (b:ℂ) at hx
    rw [hx] at hq
    have hh : (2*(a:ℂ)+3*b)*(b+1)*(a-b-2) = 0 := by linear_combination hq/4
    exact (show (2*a+3*b)*(b+1)*(a-b-2) ≠ 0 from
      (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)).ne)
      (by exact_mod_cast hh)

theorem scale (hc : Row.checks = true) :
    ∃ s, Scale u v x y j (target u) s 1 (2-(slope u v:ℂ)) := by
  have g := Chart.toOrdinaryPole h.chart
  obtain ⟨s,hs⟩ := g.value (div_mem (component_mem u j) (target_mem u)) (h.bound hc)
  refine ⟨s,h,target_ne u,target_mem u,?_,?_,hs,by rw [h.order,Rat.cast_sub,Rat.cast_ofNat]⟩
  · have hh := Near.zero.mp (Chart.K h.chart)
    convert hh.mul hh.regular using 1
    rw [target]
    ring
  · rw [target,mul_div_cancel₀ _ (nP u)]
    exact self v (pow_ne_zero _ u.nk)

end State

theorem bounded_false (h : Scale u v 0 y j (target u) s 1 (2-(slope u v:ℂ)))
    (hc : Row.checks = true) : False := by
  have hq := h.q hc
  have he := h.cRow hc
  have hb := Steep.gt h.chart
  have hn : (slope u v:ℂ) ≠ 0 := by exact_mod_cast (show slope u v ≠ 0 by linarith)
  have hs : s = -1/8 := by
    apply mul_left_cancel₀ hn
    linear_combination hq/16
  rw [hs] at he
  have ht : (slope u v:ℂ)*((slope u v:ℂ)+1)*(slope u v+2) = 0 := by
    linear_combination -he/12
  have hp : 0 < slope u v := by linarith
  exact (by positivity : 0 < slope u v*(slope u v+1)*(slope u v+2)).ne' (by exact_mod_cast ht)

end Signed
end

end QS.ClockCurve.Curve.OrdinaryPole
