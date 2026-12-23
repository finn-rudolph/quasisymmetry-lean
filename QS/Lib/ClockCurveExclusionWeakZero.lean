module

public import QS.Lib.ClockCurveExclusionNullSpeed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Weak ordinary zeros in the spin argument. All of the arguments are in
the Taylor field. In particular it is enough to choose one such zero,
without a uniformizing parameter. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock

noncomputable section

def CrossLinear (u : Curve) :=
  ∃ d e l : ℂ, u.cross = c d+c e*u.f+c l*u.K

structure Weak (u : Curve) (w : Place) (a b : ℂ) : Prop where
  na : a ≠ 0
  zero : w.small u.K
  tilt : u.f ∈ w.reg
  angle : u.A ∈ w.reg
  speed : u.p ∈ w.reg
  norm : u.G/u.K ∈ w.reg
  quad : u.K = c a*(u.offset b)^2

variable {u : Curve} {w : Place} {a b : ℂ}

namespace Weak

variable (h : Weak u w a b)
include h

theorem nh : u.offset b ≠ 0 := fun he => u.nK (by rw [h.quad,he]; ring)

theorem low : w.small (u.offset b) := by
  have he := h.zero.mul (w.inv_const a)
  rw [h.quad,mul_comm,← mul_assoc,inv_mul_cancel₀ ((map_ne_zero c).mpr h.na),one_mul,
    pow_two] at he
  exact he.factor.elim id id

theorem unitA : u.A ≠ 0 ∧ u.A⁻¹ ∈ w.reg := by
  have hh := h.zero.mul (w.reg.sub_mem h.tilt h.zero.regular)
  have he : u.K*(u.f-u.K) = u.A^2-c (-1) := by
    rw [f,map_neg,map_one]
    linear_combination u.F_id
  rw [he] at hh
  obtain ⟨hn,ho⟩ := hh.unit (neg_ne_zero.mpr one_ne_zero)
  have ha : u.A ≠ 0 := fun hx => hn (by rw [hx]; ring)
  rw [w.law.pow ha,Nat.cast_ofNat] at ho
  exact ⟨ha,w.inv_mem (le_of_eq (by linear_combination ho/2))⟩

theorem identity :
    c u.n*u.K*u.p*(u.offset b+2*(u.f-2*u.K)) =
      u.A*(c u.n^2*u.offset b+4*u.cross) := by
  have hd := congrArg (derivative ℂ) h.quad
  have hf : derivative ℂ (u.offset b) = derivative ℂ u.f := by
    change derivative ℂ (u.f-c b) = _
    rw [map_sub,derivative_C,sub_zero]
  rw [u.speed_form,derivative_mul,derivative_C,derivative_pow,hf] at hd
  push_cast at hd
  have hl : u.offset b*(u.K*u.p-c u.n*u.A) = u.K*derivative ℂ u.f := by
    apply mul_left_cancel₀ two_ne
    linear_combination u.offset b*hd - 2*derivative ℂ u.f*h.quad
  rw [u.slope_form] at hl
  replace hl := congrArg (c u.n * ·) hl
  rw [mul_sub (c u.n) (_/_),mul_div_cancel₀ _ u.cn] at hl
  linear_combination hl


theorem mult : (u.offset b+2*(u.f-2*u.K)) ∈ w.reg :=
  w.reg.add_mem h.low.regular (w.reg.mul_mem (ofNat_mem w.reg 2)
    (w.reg.sub_mem h.tilt (w.reg.mul_mem (ofNat_mem w.reg 2) h.zero.regular)))

theorem simple (hc : u.CrossLinear) :
    ∃ l : ℂ, c u.n^2*u.offset b+4*u.cross = u.K*c l := by
  obtain ⟨d,e,l,he⟩ := hc
  let L := c u.n*u.p*(u.offset b+2*(u.f-2*u.K))*u.A⁻¹
  have hl : L ∈ w.reg := w.reg.mul_mem
    (w.reg.mul_mem (w.reg.mul_mem (w.const u.n) h.speed) h.mult) h.unitA.2
  have hi : u.K*L = c u.n^2*u.offset b+4*u.cross := by
    have ha := h.unitA.1
    unfold L
    field_simp
    linear_combination h.identity
  obtain ⟨hd,hh⟩ := Place.two_terms (b := 4*(d+e*b)) (d := u.n^2+4*e) h.low h.nh
    (w.reg.mul_mem (w.const a) (w.reg.sub_mem hl (w.const (4*l)))) (by
      simp only [map_mul,map_add,map_ofNat,map_pow]
      have ht : u.f = u.offset b + c b := by rw [offset,sub_add_cancel,f]
      rw [he,ht] at hi
      linear_combination -hi + (L-4*c l)*h.quad)
  refine ⟨4*l,?_⟩
  have h₁ := congrArg c hd
  have h₂ := congrArg c hh
  simp only [map_mul,map_add,map_ofNat,map_pow,map_zero] at h₁ h₂
  rw [he,map_mul,map_ofNat]
  have ht : u.f = u.offset b + c b := by rw [offset,sub_add_cancel,f]
  rw [ht]
  linear_combination h₁ + u.offset b*h₂

theorem scaled (l : ℂ) (he : c u.n^2*u.offset b+4*u.cross = u.K*c l) :
    c u.n*u.p*(u.offset b+2*(u.f-2*u.K)) = u.A*c l := by
  apply mul_left_cancel₀ u.nK
  have hi := h.identity
  rw [he] at hi
  linear_combination hi

end Weak

theorem norm_identity (u : Curve) :
    c u.n^2*u.G = c u.n^2*u.K*(u.f-u.K)*u.p^2 + u.cross^2 -
      2*c u.n*u.A*u.cross*u.p := by
  have hf : u.K*(u.f-u.K) = u.A^2+1 := by
    rw [f]; linear_combination u.F_id
  have he : u.cross = c u.n*(u.A*u.p+u.Y) := by
    have hn := u.cn
    rw [cross,A]
    field_simp
  rw [G,he, mul_assoc (c u.n^2) u.K,hf]
  ring

end

end QS.ClockCurve.Curve
