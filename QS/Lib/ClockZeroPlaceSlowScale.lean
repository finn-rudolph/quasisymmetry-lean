module

public import QS.Lib.ClockZeroPlaceSlowInput
public import QS.Lib.ClockZeroPlaceSmallOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Slow shift scales

For a = t or the reciprocal of a faster shift, a/t has limit μ
equal to one or zero. The exact differential equation bounds Za².
The triangle tests apply at all strict relative orders.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

noncomputable section

variable {u : Curve} {v : Place} {w : Local u v} {a r : Ser} {j x μ : ℂ}

theorem Local.triangle (w : Local u v) (ha : a ≠ 0) (hr : r ≠ 0)
    (hp : 0 < v.o a) (hh : v.o a < v.o u.K) {d : ℤ}
    (hd : (d = 4 ∧ 0 < v.o r ∧ v.o r < 2*v.o a) ∨
      (d = -2 ∧ -v.o a < v.o r ∧ v.o r < 0)) :
    Inside (w.scales ha hr) v [(1,0,0),(1,2,0),(1,2,d)] := by
  rintro ⟨i,j,k⟩ hb hn
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o a + (k:ℚ)*v.o r
  simp [dot] at hb
  have h₁ : 0 ≤ (i:ℚ) := by exact_mod_cast hb.1
  have h₂ : 0 ≤ (i:ℚ)+j*2 := by exact_mod_cast hb.2.1
  have h₃ : 0 ≤ (i:ℚ)+j*2+k*d := by exact_mod_cast hb.2.2
  rw [ord_K] at hh
  have he := mul_nonneg h₁ (sub_nonneg.mpr hh.le)
  have he' := mul_nonneg h₂ hp.le
  rcases lt_trichotomy (k:ℚ) 0 with hk|hk|hk
  · rcases hd with ⟨rfl,_,h⟩|⟨rfl,_,h⟩
    · norm_num at h₃
      nlinarith only [he,mul_nonneg h₃ hp.le,mul_neg_of_neg_of_pos hk (sub_pos.mpr h)]
    nlinarith only [he,he',mul_pos_of_neg_of_neg hk h]
  · rw [hk,zero_mul,add_zero]
    rcases h₁.eq_or_lt with h|h
    · have h' : (j:ℚ) ≠ 0 := fun hj => (onlyK hn h₁ hj hk).ne h
      have h'' : 0 < (i:ℚ)+j*2 := by rcases h'.lt_or_gt with h'|h' <;> linarith
      nlinarith only [he,mul_pos h'' hp]
    nlinarith only [mul_pos h (sub_pos.mpr hh),he']
  rcases hd with ⟨rfl,h,_⟩|⟨rfl,h,_⟩
  · nlinarith only [he,he',mul_pos hk h]
  push_cast at h₃
  nlinarith only [he,mul_nonneg h₃ hp.le,mul_pos hk (sub_pos.mpr h)]

structure SlowScale (w : Local u v) (j : ℂ) (a : Ser) (μ x : ℂ) : Prop where
  sign : j^2 = -1
  na : a ≠ 0
  pos : 0 < v.o a
  upper : v.o a < v.o u.K
  ratio : At v (a/w.t) μ
  tilt : At v (u.shift j*a) x
  choice : μ = 1 ∨ μ = 0 ∧ x = 1

structure SlowRoot (w : Local u v) (j : ℂ) : Prop where
  sign : j^2 = -1
  slow : w.θ < v.o u.K
  tilt : v.small (u.shift j*u.K)

theorem SlowRoot.scale (h : SlowRoot w j) : ∃ a μ x, SlowScale w j a μ x := by
  by_cases hs : u.shift j*w.t ∈ v.reg
  · obtain ⟨x,hx⟩ := w.residue (mul_mem (mem_shift u j) w.tE) hs
    exact ⟨w.t,1,x,h.sign,w.nt,w.ot.symm ▸ w.pos,by rw [w.ot]; exact h.slow,
      w.tt,hx,Or.inl rfl⟩
  obtain ⟨hn,ho⟩ := UnitPlace.pole hs
  have hx := (mul_ne_zero_iff.mp hn).1
  rw [v.law.mul _ _ hx w.nt] at ho
  have hu := ord_add hx u.nK h.tilt
  have hp : v.o w.t < v.o (u.shift j)⁻¹ := by rw [v.law.inv hx]; linarith
  refine ⟨_,0,1,h.sign,inv_ne_zero hx,(ord_pos w.nt w.st).trans hp,?_,
    At.zero.mpr (div_small w.nt hp),at_self _ hx,Or.inr ⟨rfl,rfl⟩⟩
  rw [v.law.inv hx]
  linarith

namespace SlowScale

variable (h : SlowScale w j a μ x)
include h

theorem z_at : At v (Slow.Z u j*a^2) ((x*μ-x^2)/(2*j*u.n)) := by
  have hh : At v (derivative ℂ (u.shift j)*a^2) (x*μ) := by
    rw [pow_two]
    simpa only [one_mul] using w.step (mem_shift u _) h.tilt h.ratio (d := 1) (by
      intro hx hm
      rw [UnitPlace.Chart.wt,(unit_scaled h.tilt hx).2,w.scale h.ratio h.na hm,
        neg_div,neg_neg,div_self w.pos.ne',Rat.cast_one])
  have ha : At v a 0 := At.zero.mpr (Or.inr h.pos)
  have hn := mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (sign_ne h.sign)) u.nn
  have he := At.div ((hh.sub h.tilt.sq).sub ((At.fixed v u.n).sq.mul ha.sq))
    (((scalar2 v).mul (At.fixed v j)).mul (At.fixed v u.n)) hn
  convert he using 1
  · rw [u.shifted_rate h.sign]
    unfold Slow.Z PhaseTest.q
    have hj : c j ≠ 0 := (map_ne_zero c).mpr (sign_ne h.sign)
    have hn' := u.cn
    have hk := u.nK
    have h2 := two_ne
    field_simp
    ring
  ring

theorem D {r : Ser} (hr : r ≠ 0) :
    At v ((w.scales h.na hr).atW dt/w.t) μ := by rw [w.dt_eq]; exact h.ratio

theorem open_test (ch : Slow.Checks)
    (hn : Slow.Z u j ≠ 0) {b : ℚ}
    (hb : b*v.o a = v.o (Slow.Z u j)⁻¹)
    (hh : (0 < b ∧ b < 2) ∨ (-1 < b ∧ b < 0 ∧ u.B = 0 ∧ u.d.profiles.I₂ = 0)) :
    x = 3*((b:ℂ)*μ) := by
  have hr := inv_ne_zero hn
  let l := w.scales h.na hr
  have hb' : Rate w.toChart l rt μ (b*μ) := by
    have hd := w.base_rate (h.D hr)
    rw [Rate,← Scales.ord,w.dt_eq] at hd
    rw [Rate,← l.ord,w.rt_eq,← hb,Rat.cast_mul,mul_assoc,hd,mul_assoc]
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let Y := signProfile u y j
  have h23 : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  have hn' := left_ne_zero_of_mul_eq_one h23
  have H : Slots l v middle (Slow.data u j)
      (points Y Slow.start (params Y j x (-(w.m:ℂ)*μ) 0 μ 0 (b*μ))) := by
    simpa [points,Slow.start,Code.num,Code.X,Code.P,Code.μ,Code.B,Formula.val,params] using!
      (Slow.frame f).slots w.toChart rfl (h.D hr) (w.base_rate (h.D hr)) hb'
        (X := dt) (X₀ := x) (P₀ := -(w.m:ℂ)*μ) (Q₀ := 1)
        (by rw [w.dt_eq]; exact h.tilt) (by rw [w.dt_eq]; exact w.speed h.ratio)
        (by rw [w.rt_eq]; exact at_self _ hn)
  have eq : Slow.openQ.val (params Y j x (-(w.m:ℂ)*μ) 0 μ 0 (b*μ)) = 0 := by
    have hz := (Slow.rows u h.sign ch).1
    rcases hh with ⟨hl,hh⟩|⟨hl,hh,hB,hI⟩
    · have hi : Inside l v Slow.pole := w.triangle h.na hr h.pos h.upper (d := 4)
        (Or.inl ⟨rfl,by rw [← hb]; exact mul_pos hl h.pos,
          by rw [← hb]; exact mul_lt_mul_of_pos_right hh h.pos⟩)
      exact test_ok ch.qa hz hi h23 h19 h.sign H
    have hi : Inside l v Slow.small := w.triangle h.na hr h.pos h.upper (d := -2)
      (Or.inr ⟨rfl,by rw [← hb]; simpa using mul_lt_mul_of_pos_right hl h.pos,
        by rw [← hb]; exact mul_neg_of_neg_of_pos hh h.pos⟩)
    exact test_ok ch.qd (Slow.cut_eq hB hI hz) hi h23 h19 h.sign H
  norm_num [Slow.openQ,Code.prod,List.foldr,Code.sq,Face.power,Code.num,Code.n,Code.X,
    Code.B,Formula.val,params,hn'] at eq
  linear_combination eq

end SlowScale

end

end QS.ClockCurve.Curve.ZeroPlace
