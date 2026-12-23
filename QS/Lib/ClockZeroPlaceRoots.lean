module

public import QS.Lib.ClockZeroPlaceHigh
import QS.Lib.ParticularPlaceInitial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Ordinary zeros at or below speed 1/K

At K/t bounded, tilt control suffices for the three scaled limits.
The Riccati equation and the three initial rows single out the two
residue roots, even if K/t has zero limit.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

noncomputable section

variable {u : Curve} {v : Place} {x p b j : ℂ}

structure Root (u : Curve) (v : Place) (j x b : ℂ) : Prop where
  sign : j^2 = -1
  tilt : At v (u.x*u.K) (x*u.n)
  rate : At v (u.p*u.K) (j*b*u.n)
  spin : At v (u.Y*u.K) (b*u.n)

private theorem weak_values (ch : Initial) (w : Local u v)
    (ht : At v (u.K/w.t) (-2*(p-x)*u.n))
    (hx : At v (u.x*u.K) (x*u.n)) (hp : At v (u.p*u.K) (p*u.n))
    (hy : At v (u.Y*u.K) (b*u.n))
    (he : (2*p-x)*x-1+2*b=0) :
    ∃ j : ℂ, j^2 = -1 ∧ p = j*b ∧ (x = j ∨ x = 2*p-j) := by
  let l := w.scales w.nt w.nt
  let d := -2*(p-x)*u.n
  have hd : l.atW kt = u.K := by simp [l,Local.scales,Scales.atW,kt,K]
  have hl : At v (l.atW kt/w.t) d := by rw [hd]; exact ht
  obtain ⟨y,f,h2,h3⟩ := raw_frame w.toChart
  have h23 : y 2*y 3 = 1 := by rw [h2,h3,mul_inv_cancel₀ u.nn]
  have H : Slots l v weak (jetVars u.d u.s) (vals y (x*u.n) (p*u.n) (b*u.n) d d d) :=
    f.slots w.toChart rfl hl (w.base_rate hl) (w.base_rate hl)
      (X := kt) (by rwa [hd]) (by rwa [hd]) (by rwa [hd])
  have eq := direct_ok ch.weakQ u.four_rows.1.q w.axis_cone H h23
  norm_num [normQ,Code.neg,Code.A,Code.B,prod,sum,List.foldr,Code.sq,Face.power,num,Code.n,Code.μ,Code.X,Code.P,Code.Q,
    Formula.val,Face.zeroF,params,h2,d] at eq
  have hq := zero_Q_factor (n := u.n) u.nn he (by linear_combination -4 * eq)
  apply zero_alternatives he
  by_cases hn : (x^2+1)*((x+2*(p-x))^2+1)=0
  · exact Or.inl hn
  refine Or.inr ⟨hq.resolve_left hn,?_⟩
  have hc := H.vanish w.axis_cone ch.weakC u.four_rows.1.c
  have hm := H.vanish w.axis_cone ch.weakM u.four_rows.1.m
  let Y := Face.amplitudes y 1 (x*u.n) (p*u.n) (b*u.n) d d
  have hh (i : ℕ) (hi : i < 19) : vals y (x*u.n) (p*u.n) (b*u.n) d d d i = Y i := by
    interval_cases i <;> first | rfl | exact (inv_one : (1:ℂ)⁻¹ = 1).symm
  rw [short_eval ch.cLen _ Y hh,ch.cTop] at hc
  rw [short_eval ch.mLen _ Y hh,ch.mTop] at hm
  have ec := Face.c_zero_value (u := y) he
  have em := Face.m_zero_value (u := y) he
  rw [h2] at ec em
  have hcc := ec.symm.trans hc
  have hmm := em.symm.trans hm
  constructor
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp hcc).resolve_left (mul_ne_zero (by norm_num)
      (pow_ne_zero 5 (div_ne_zero u.nn two_ne_zero))))).resolve_left hn
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp hmm).resolve_left (mul_ne_zero (by norm_num)
      (pow_ne_zero 6 (div_ne_zero u.nn two_ne_zero))))).resolve_left hn

theorem Local.roots (w : Local u v) (ch : Initial) (ho : w.θ ≤ v.o u.K) :
    ∃ j x b : ℂ, Root u v j x b ∧ (x = j ∨ x = 2*(j*b)-j) := by
  obtain ⟨d,hd⟩ := w.residue (_root_.div_mem (mem_K u) w.tE) (UnitPlace.div_reg w.nt
    (by rw [w.ot]; exact ho))
  obtain ⟨r,hr⟩ := w.residue (mul_mem (mem_x u) (mem_K u)) (w.grow ch u.nK ho le_rfl)
  let x := r/u.n
  let p := (-(w.m:ℂ)*d+r)/u.n
  have hx : At v (u.x*u.K) (x*u.n) := by rw [div_mul_cancel₀ _ u.nn]; exact hr
  have hp : At v (u.p*u.K) (p*u.n) := by
    rw [div_mul_cancel₀ _ u.nn,u.pn,add_mul]
    exact (w.speed hd).add hr
  have ht : d = -2*(p-x)*u.n := by
    have hh : -(w.m:ℂ)*d = p*u.n-x*u.n :=
      (w.speed hd).eq (by simpa only [u.pn,add_mul,add_sub_cancel_right] using hp.sub hx)
    by_cases hz : d = 0
    · linear_combination -2*hh + (1-2*w.m)*hz
    have hs := w.scale hd u.nK hz
    rw [ord_K] at hs
    have hm : (w.m:ℂ) = 1/2 := by
      have hm' : w.m = 1/2 := (div_eq_iff w.pos.ne').mpr (by linarith)
      rw [hm']
      norm_num
    rw [hm] at hh
    linear_combination -2*hh
  rw [ht] at hd
  have hy := scaled_Y w u.nK hd hx (show At v (u.K/u.K) 1 by
    rw [div_self u.nK]; exact At.one _)
  rw [pow_two u.K,mul_div_cancel_right₀ _ u.nK] at hy
  let b := ((x*u.n*(-2*(p-x)*u.n)-(x*u.n)^2+u.n^2*1^2)/(2*u.n))/u.n
  have hY : At v (u.Y*u.K) (b*u.n) := by rw [div_mul_cancel₀ _ u.nn]; exact hy
  have hb : (2*p-x)*x-1+2*b = 0 := by
    have hn := u.nn
    unfold b
    field_simp
    ring
  obtain ⟨j,hj,hp',he⟩ := weak_values ch w hd hx hp hY hb
  rw [hp'] at hp he
  exact ⟨j,x,b,⟨hj,hx,hp,hY⟩,he⟩

end

end QS.ClockCurve.Curve.ZeroPlace
