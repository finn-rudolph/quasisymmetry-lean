module

public import QS.Lib.ClockOrdinaryPoleRules
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The bounded-spin coefficients of the Q, M and N rows.
The two M,N combinations eliminate the free first harmonic before
any reality argument. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Integral

variable {u : Curve} {v : Place} {h : OrdinaryPole u v} {r : ℂ}

theorem first (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) (hc : fastTests = true) :
    w.p.coeff 1 = 0 := by
  simp only [fastTests,Bool.and_eq_true_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨_,hn⟩,_⟩,he⟩,_⟩,_⟩,_⟩ := hc
  have hh : n₁.val (env w) = 0 :=
    row_zero (l := false) w hn (by decide : 1 ≤ 3) u.four_rows.2
  have hf := vanishes (fast_ok w hr) he hh
  change ((180:ℤ):ℂ)*w.p.coeff 1 = 0 at hf
  exact (mul_eq_zero.mp hf).resolve_left (by norm_num)

theorem second (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) (hc : fastTests = true) :
    (w.x.coeff 1)^2 = -u.n^2/2 ∧
    (12*u.Δ+7-u.d₀)*u.n = 12*w.x.coeff 1*u.B := by
  have hp := first w hr hc
  simp only [fastTests,Bool.and_eq_true_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨hq,hn⟩,_⟩,_⟩,he⟩,ht⟩,_⟩ := hc
  have hq' : q₂.val (env w) = 0 :=
    row_zero (l := false) w hq (by decide : 2 ≤ 3) u.four_rows.1.q
  have hn' : n₂.val (env w) = 0 :=
    row_zero (l := false) w hn (by decide : 2 ≤ 3) u.four_rows.2
  have hs := vanishes (second_ok w hr hp) ht (by
    simp only [nCombo,Form.prod,Form.val,hq',hn',mul_zero,add_zero])
  have hx : (w.x.coeff 1)^2 = -u.n^2/2 := by
    change ((-144:ℤ):ℂ)*(r*(((2:ℤ):ℂ)*(w.x.coeff 1*w.x.coeff 1)+u.n*u.n)) = 0 at hs
    have hne : r ≠ 0 := by intro hz; norm_num [hz] at hr
    have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by norm_num))).resolve_left hne
    push_cast at hh
    linear_combination hh/2
  have hh := vanishes (second_ok w hr hp) he (by rw [Form.val,hq',mul_zero])
  simp only [qGoal,Form.sum,Form.prod,Form.sq,Form.val,d_val,delta_val] at hh
  change ((2:ℤ):ℂ)*(w.x.coeff 1*w.x.coeff 1*(u.d₀+((4:ℤ):ℂ))) +
    (((12:ℤ):ℂ)*(w.x.coeff 1*(u.B*u.n)) +
      (((-12:ℤ):ℂ)*u.Δ+(((2:ℤ):ℂ)*u.d₀+((-3:ℤ):ℂ)))*(u.n*u.n)) = 0 at hh
  refine ⟨hx,?_⟩
  apply mul_right_cancel₀ u.nn
  push_cast at hh
  linear_combination -hh + 2*(u.d₀+4)*hx

theorem third (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) (checks : fastTests = true)
    (hb : u.B = 0) (hc : u.C₂₁ = 0) (hd : u.d₀ = 12*u.Δ+7) :
    u.C₀ = -u.d₀^2/120 - u.d₀/10 + 13/40 := by
  have hrules := third_ok w hr (first w hr checks) (second w hr checks).1 hb hc hd
  simp only [fastTests,Bool.and_eq_true_iff] at checks
  obtain ⟨⟨⟨⟨⟨_,hm⟩,_⟩,_⟩,_⟩,he⟩ := checks
  have hm' : m₃.val (env w) = 0 :=
    row_zero (l := false) w hm (by decide : 3 ≤ 3) u.four_rows.1.m
  have hh := vanishes hrules he (by rw [Form.val,hm',mul_zero])
  simp only [mGoal,Form.sum,Form.prod,Form.sq,Form.val,c_val,fastD_val,← hd] at hh
  change ((3:ℤ):ℂ)*(u.n*u.n*(((120:ℤ):ℂ)*u.C₀+(u.d₀*u.d₀+
    (((12:ℤ):ℂ)*u.d₀+((-39:ℤ):ℂ))))) = 0 at hh
  have ht := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_left
    (mul_ne_zero u.nn u.nn)
  push_cast at ht
  linear_combination ht/120

theorem bounded (w : Approx h r r 0 3) (hr : r^2 = 5/583) (hd : u.d₀ = 8+80*r^2)
    (hp : piProfile u = 0) (hc : linearTests = true) : u.B = 0 ∧ LinearTerms u v r := by
  have hne : r ≠ 0 := by intro hz; norm_num [hz] at hr
  have hrules := linear_ok w hne hd
  simp only [linearTests,Bool.and_eq_true_iff] at hc
  obtain ⟨⟨⟨⟨hq,hn⟩,hm⟩,he⟩,ht⟩ := hc
  have hq' : lq.val (env w) = 0 :=
    row_zero (l := true) w hq (by decide : 1 ≤ 3) u.four_rows.1.q
  have hn' : ln.val (env w) = 0 :=
    row_zero (l := true) w hn (by decide : 1 ≤ 3) u.four_rows.2
  have hm' : lm.val (env w) = 0 :=
    row_zero (l := true) w hm (by decide : 1 ≤ 3) (Code.low_eq u hp)
  have hm₀ : lm₀.val (env w) = 0 :=
    row_zero (l := true) w hm (by decide : 0 ≤ 3) (Code.low_eq u hp)
  have hh := vanishes hrules ht (by
    simp only [lCombo,Form.sum,Form.prod,Form.val,hq',hn',hm',hm₀,pi_val,hp,
      mul_zero,zero_mul,add_zero])
  have ha : w.x.coeff 1 = 0 := by
    change ((-24:ℤ):ℂ)*(w.x.coeff 1*(r*r*(((331576:ℤ):ℂ)*(r*r*(r*r))+
      (((29216:ℤ):ℂ)*(r*r)+((-197:ℤ):ℂ))))) = 0 at hh
    simp only [← pow_two,hr] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_right
      (by norm_num)
  have hv := w.linear_speed hne
  rw [ha,mul_zero] at hv
  refine ⟨?_,w.linear hv ha⟩
  have hq₀ := vanishes hrules he hq'
  change ((-6:ℤ):ℂ)*(r*(((52:ℤ):ℂ)*(w.x.coeff 1*(r*r)) +
    (w.x.coeff 1+((-1:ℤ):ℂ)*(u.B*u.n)))) = 0 at hq₀
  rw [ha,zero_mul,mul_zero,zero_add,zero_add] at hq₀
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hq₀).resolve_left (by norm_num))).resolve_left hne
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_right u.nn

end Series.Integral

end

end QS.ClockCurve.Curve.OrdinaryPole
