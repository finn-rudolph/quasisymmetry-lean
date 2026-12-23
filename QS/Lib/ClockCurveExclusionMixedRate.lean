module

public import QS.Lib.ClockCurveExclusionMixedBound
import QS.Lib.ClockCurveExclusionAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! From the two logarithmic bounds to the cross identity. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {r a v b d : ℂ}

theorem QuadraticEnd.balance (h : QuadraticEnd w r a v b d) :
    derivative ℂ u.f-c (u.n*r)*u.A*(u.f/u.K) ∈ w.reg := by
  have hh := w.div_const (w.reg.add_mem (w.reg.add_mem
    (w.reg.sub_mem (w.reg.mul_mem (w.const (2*d)) h.DF) (w.reg.mul_mem (w.const b) (DK (w := w))))
    (w.reg.mul_mem h.tiny.regular h.rate)) (w.reg.mul_mem (w.const v) h.df_product)) 2
  convert hh using 1
  have hk := u.nK
  have h₂ := two_ne
  rw [spinDiff,map_mul c 2 d,map_ofNat]
  have ht : u.f = u.offset b+c b := by rw [offset,sub_add_cancel,f]
  field_simp
  linear_combination 2*derivative ℂ u.f*h.quad - u.offset b*h.deriv - derivative ℂ u.K*ht

theorem restE_eq (u : Curve) (r v : ℂ) :
    4*(u.A/u.K)*u.restE r v =
    c u.n*((u.f/u.K-2)*u.spinDiff r v + c v*(u.f*derivative ℂ u.f/u.K) +
      c (1-2*v)*(derivative ℂ u.f-c (u.n*r)*u.A*(u.f/u.K))) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hk := u.nK
  have hn := u.cn
  have he := congrArg (c u.n * ·) u.slope_form
  rw [mul_sub,mul_div_cancel₀ _ hn] at he
  rw [restE,spinDiff,u.speed_form]
  simp only [weightF,map_mul,map_pow,map_add,map_sub,map_div₀,map_ofNat,map_one]
  field_simp
  linear_combination -2*he

theorem QuadraticEnd.mixed (h : QuadraticEnd w r a v b d) : u.restE r v ∈ w.reg := by
  have he := w.reg.mul_mem (w.const u.n) (w.reg.add_mem (w.reg.add_mem
    (w.reg.mul_mem (w.reg.sub_mem h.tiny.regular (ofNat_mem w.reg 2)) h.rate)
    (w.reg.mul_mem (w.const v) h.df_product)) (w.reg.mul_mem (w.const (1-2*v)) h.balance))
  rw [← u.restE_eq] at he
  have hh := w.reg.mul_mem (w.inv_mem h.unit.2.le) (w.div_const he 4)
  have ha := h.unit.1
  have hn : u.A ≠ 0 := fun hz => ha (by rw [hz,zero_div])
  have hk := u.nK
  have h₄ := (map_ne_zero c).mpr (by norm_num : (4:ℂ) ≠ 0)
  rw [map_ofNat] at hh h₄
  convert hh using 1
  field_simp

theorem SpinTop.crossLinear (h : u.SpinTop r a v b) (ho : u.Clean)
    (hm : Ordinary u.z u.cross) (hp : ∀ w : EndPlace u, w.o u.k < 0) : u.CrossLinear := by
  obtain ⟨d,hd,_⟩ := h.constant ho
  have he : laurentConj (u.restE r v) = u.restE r v := by
    simp only [restE,map_sub,map_add,map_mul,u.c_cross,u.cK,u.c_f,conj_c,
      weightF,map_pow,u.n_conj,map_div₀,h.cr,h.cv,map_ofNat,map_one]
  have hr : Ordinary u.z (u.restE r v) := by
    intro p hp'
    exact p.reg.sub_mem (p.reg.add_mem (hm p hp')
      (p.reg.mul_mem (p.const _) (ho.1 p hp')))
      (p.reg.mul_mem (p.const _) (p.reg.mul_mem (ofNat_mem p.reg 2) (ho.2 p hp')))
  have hw (p : Place) (hp' : p.o u.z < 0) : u.restE r v ∈ p.reg := by
    let w : EndPlace u := ⟨p,hp'⟩
    obtain ⟨e,_,hs⟩ := h.J3 w
    have hk : w.o u.K < 0 := by
      rw [K,w.law.pow u.nk]
      exact mul_neg_of_pos_of_neg (by norm_num) (hp w)
    have hh : QuadraticEnd w r a v b d := by
      refine ⟨hk,h.na,?_,?_⟩
      · unfold spinDef at hd
        linear_combination hd
      · simpa only [sub_add_cancel] using w.reg.add_mem hs.regular (w.const e)
    exact hh.mixed
  obtain ⟨x,hx,_⟩ := u.phase.constant he hr hw
  refine ⟨x,u.n^2*weightF r v,-(u.n^2*(1+r)),?_⟩
  rw [map_neg,← hx,restE]
  ring

end QS.ClockCurve.Curve
