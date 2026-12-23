module

public import QS.Lib.ClockZeroPlaceSlowScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Bounded signed spin on the slow branch

For a pole of Z, the first row and Riccati allow only two tests.
In the open case the pole exponent relative to t is one third and
the residue of tS is one. On the boundary the exponent is two and
the residue is six. The corrected C₃₂ excludes both.
-/

public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

variable {u : Curve} {v : Place} {w : Local u v} {a : Ser} {j x μ : ℂ}

namespace SlowScale

variable (h : SlowScale w j a μ x)
include h

theorem upper_case (ch : Slow.Checks) {z : ℂ} (hz : At v (Slow.Z u j*a^2) z)
    (hn : z ≠ 0) : False := by
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have h23 : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  have hn' := left_ne_zero_of_mul_eq_one h23
  have hi := w.edge h.na h.pos (by rw [← ord_K]; exact h.upper)
  let l := w.scales h.na w.nt
  have hb : Rate w.toChart l (0,2,0) μ (2*μ) := by
    have hh := w.base_rate (h.D w.nt)
    rw [Rate,← Scales.ord,w.dt_eq] at hh
    simp [Rate,l,Local.scales,Scales.order,mul_assoc,hh]
  have hq : At v (Slow.Z u j*l.atW (0,2,0)) z := by
    simpa [l,Local.scales,Scales.atW] using hz
  have H := (Slow.frame f).slots w.toChart rfl (h.D w.nt) (w.base_rate (h.D w.nt)) hb
    (X := dt) (X₀ := x) (P₀ := -(w.m:ℂ)*μ) (by rw [w.dt_eq]; exact h.tilt)
    (by rw [w.dt_eq]; exact w.speed h.ratio) hq
  have H' : Slots l v Slow.cap (Slow.data u j)
      (points Y Slow.edge (params Y j x (-(w.m:ℂ)*μ) z μ 0 0)) := by
    simpa [points,Slow.edge,Code.num,Code.X,Code.P,Code.Q,Code.μ,Formula.val,params] using! H
  obtain ⟨eQ,eR,_⟩ := Slow.rows u h.sign ch
  have eq := test_ok ch.qb eQ hi h23 h19 h.sign H'
  norm_num [Slow.edgeQ,Code.prod,List.foldr,Code.sq,Face.power,Code.num,Code.n,Code.X,
    Code.Q,Code.μ,Formula.val,params,hn',hn] at eq
  have hx : x = 6*μ := by linear_combination eq
  have hm : μ = 1 := h.choice.resolve_right (by rintro ⟨rfl,rfl⟩; norm_num at hx)
  have he : x = 6 := by rw [hx,hm,mul_one]
  have hr : z = 15*(j*Y 3) := by
    have h₃ : Y 3 = u.n⁻¹ := by
      change ((u.d.profiles.n⁻¹ : ℝ):ℂ) = _
      rw [Complex.ofReal_inv]; rfl
    rw [hz.eq h.z_at,he,hm,h₃]
    have hj := sign_ne h.sign
    have hn0 := u.nn
    field_simp
    linear_combination -30*h.sign
  have HH : Slots l v Slow.cap (Slow.data u j)
      (points Y Slow.highR (params Y j 0 (-(w.m:ℂ)) 0 0 0 0)) := by
    simpa [he,hm,hr,points,Slow.highR,Code.prod,List.foldr,Code.num,Code.J,Code.P,Code.ni,Formula.val,params]
      using! H
  have ec := test_ok ch.rb eR hi h23 h19 h.sign HH
  norm_num [Code.num,Code.J,Formula.val,params,sign_ne h.sign] at ec

theorem lower_case (ch : Slow.Checks) (hn : Slow.Z u j ≠ 0)
    (hp : v.o (Slow.Z u j) < 0) (hz : v.small (Slow.Z u j*a^2)) : False := by
  let r := (Slow.Z u j)⁻¹
  have hr := inv_ne_zero hn
  have hl : 0 < v.o r := by rw [v.law.inv hn]; exact neg_pos.mpr hp
  have hu : v.o r < 2*v.o a := by
    have ho := ord_add hn (pow_ne_zero _ h.na) hz
    rw [v.law.pow h.na] at ho
    norm_num at ho
    rw [v.law.inv hn]
    linarith
  let b := v.o r/v.o a
  have hb : b*v.o a = v.o r := div_mul_cancel₀ _ h.pos.ne'
  have hb' : 0 < b := div_pos hl h.pos
  have hx := h.open_test ch hn hb (Or.inl ⟨hb',(div_lt_iff₀ h.pos).mpr hu⟩)
  have hm : μ = 1 := h.choice.resolve_right (by rintro ⟨rfl,rfl⟩; norm_num at hx)
  have hn' : 2*j*u.n ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (sign_ne h.sign)) u.nn
  have he := (div_eq_zero_iff.mp (h.z_at.eq (At.zero.mpr hz))).resolve_right hn'
  rw [hm,mul_one] at hx he
  have hx' : x ≠ 0 := hx.symm ▸ mul_ne_zero (by norm_num) (by exact_mod_cast hb'.ne')
  have hx1 : x = 1 := by
    apply mul_left_cancel₀ hx'
    linear_combination -he
  have hb1 : 3*b = 1 := by exact_mod_cast hx.symm.trans hx1
  let t := c 3*a
  have hc := (At.fixed v 3).unit (by norm_num)
  have ht := mul_ne_zero hc.1 h.na
  have ho : v.o t = v.o a := by unfold t; rw [v.law.mul _ _ hc.1 h.na,hc.2,zero_add]
  have ht' : At v (t/w.t) 3 := by
    have hh := (At.fixed v 3).mul h.ratio
    rw [← mul_div_assoc,hm,mul_one] at hh
    exact hh
  have ha : At v (u.shift j*t) 3 := by
    have hh := (At.fixed v 3).mul h.tilt
    rw [mul_left_comm,hx1,mul_one] at hh
    exact hh
  let l := w.scales ht hr
  have hi : Inside l v Slow.pole := w.triangle ht hr (by rw [ho]; exact h.pos)
    (by rw [ho]; exact h.upper) (d := 4) (Or.inl ⟨rfl,hl,by rw [ho]; exact hu⟩)
  have ht'' : At v (l.atW dt/w.t) 3 := by rw [w.dt_eq]; exact ht'
  have hrate : Rate w.toChart l rt 3 1 := by
    have hg : v.o r * 3 = w.θ := by
      rw [← hb,← w.scale h.ratio h.na (by rw [hm]; exact one_ne_zero)]
      linear_combination v.o a*hb1
    rw [Rate,← l.ord,w.rt_eq,one_mul]
    exact_mod_cast hg
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have h23 : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  have H : Slots l v middle (Slow.data u j)
      (points Y Slow.lowR (params Y j 0 (-(w.m:ℂ)*3) 0 0 0 0)) := by
    have H' := (Slow.frame f).slots w.toChart rfl ht'' (w.base_rate ht'') hrate
      (X := dt) (X₀ := 3) (P₀ := -(w.m:ℂ)*3) (Q₀ := 1)
      (by rw [w.dt_eq]; exact ha) (by rw [w.dt_eq]; exact w.speed ht')
      (by rw [w.rt_eq]; exact at_self _ hn)
    simpa [points,Slow.lowR,Code.num,Code.P,Formula.val,params] using! H'
  have ec := test_ok ch.ra (Slow.rows u h.sign ch).2.1 hi h23 h19 h.sign H
  norm_num [Code.num,Code.n,Formula.val,params,left_ne_zero_of_mul_eq_one h23] at ec

end SlowScale

namespace SlowRoot

variable (h : SlowRoot w j)
include h

theorem regular (ch : Slow.Checks) : Slow.Z u j ∈ v.reg := by
  by_contra hp
  obtain ⟨hn,ho⟩ := UnitPlace.pole hp
  obtain ⟨a,μ,x,hs⟩ := h.scale
  by_cases he : (x*μ-x^2)/(2*j*u.n) = 0
  · have hh := hs.z_at
    rw [he] at hh
    exact hs.lower_case ch hn ho (At.zero.mp hh)
  exact hs.upper_case ch hs.z_at he

theorem normalized (ch : Slow.Checks) (hp : u.shift j ∉ v.reg) : SlowScale w j w.t 1 1 := by
  obtain ⟨a,μ,x,hs⟩ := h.scale
  have he := hs.z_at.eq (reg_scale (h.regular ch)
    (show v.small (a^2) by
      rw [pow_two]
      exact (show v.small a from Or.inr hs.pos).mul (Or.inr hs.pos.le)))
  have hn : 2*j*u.n ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (sign_ne h.sign)) u.nn
  have he' := (div_eq_zero_iff.mp he).resolve_right hn
  have hm : μ = 1 := hs.choice.resolve_right (by rintro ⟨rfl,rfl⟩; norm_num at he')
  rw [hm,mul_one] at he'
  have ha : v.o a = w.θ := w.scale hs.ratio hs.na (by rw [hm]; exact one_ne_zero)
  have hx : x ≠ 0 := by
    intro h0
    have hh := hs.tilt
    rw [h0,At.zero] at hh
    have ht := UnitPlace.div_reg (v := v) (x := w.t) hs.na (by rw [ha,w.ot])
    have hsmall : v.small (u.shift j*w.t) := by
      simpa only [mul_assoc,mul_div_cancel₀ _ hs.na] using hh.mul ht
    exact hp (w.shift_reg h.sign hsmall (v.reg.mul_mem w.st.regular (h.regular ch)))
  have hx1 : x = 1 := by apply mul_left_cancel₀ hx; linear_combination -he'
  refine ⟨h.sign,w.nt,w.ot.symm ▸ w.pos,by rw [w.ot]; exact h.slow,w.tt,?_,Or.inl rfl⟩
  have ht := At.div hs.tilt hs.ratio (by rw [hm]; exact one_ne_zero)
  rw [hm,hx1,div_one] at ht
  convert ht using 1
  have hna := hs.na
  have hnt := w.nt
  field_simp

end SlowRoot

end QS.ClockCurve.Curve.ZeroPlace
