module

public import QS.Lib.ClockCurveExclusionWeakZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finishing the weak-zero argument using the norm and Q.
The degenerate quadratic K=a(f−b)² is excluded at a weak zero
for any affine expression of the cross term. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock

variable {u : Curve} {w : Place} {a b : ℂ}

namespace Weak

variable (h : Weak u w a b)
include h

theorem small_p (l : ℂ) (he : c u.n^2*u.offset b+4*u.cross = u.K*c l) :
    w.small u.p := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  let B := (c a*u.offset b*c l-c u.n^2)/4
  have hb : w.small (B-c (-u.n^2/4)) := by
    convert h.low.mul (w.const (a*l/4)) using 1
    unfold B
    simp only [map_div₀,map_mul,map_pow,map_neg,map_ofNat]
    ring
  obtain ⟨hn,ho⟩ := hb.unit (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 u.nn)) (by norm_num))
  have hz : u.cross = u.offset b*B := by
    unfold B
    rw [h.quad] at he
    linear_combination he/4
  have hi := u.norm_identity
  have hg : u.G = u.K*(u.G/u.K) := (mul_div_cancel₀ _ u.nK).symm
  have ha : u.G = c a*u.offset b^2*(u.G/u.K) := by
    rw [← h.quad,← hg]
  let T := c u.n^2*c a*(u.f-u.K)*u.p^2 + B^2 - c u.n^2*c a*(u.G/u.K)
  have ht : T ∈ w.reg := by
    have H := w.reg.mul_mem (w.reg.pow_mem (w.const u.n) 2) (w.const a)
    exact w.reg.sub_mem (w.reg.add_mem (w.reg.mul_mem (w.reg.mul_mem H
      (w.reg.sub_mem h.tilt h.zero.regular)) (w.reg.pow_mem h.speed 2))
      (w.reg.pow_mem (show B ∈ w.reg from Or.inr ho.ge) 2)) (w.reg.mul_mem H h.norm)
  have hx : u.offset b*T = c (2*u.n)*u.A*B*u.p := by
    apply mul_left_cancel₀ h.nh
    rw [map_mul,map_ofNat]
    unfold T
    linear_combination -hi + c u.n^2*ha -
      c u.n^2*(u.f-u.K)*u.p^2*h.quad -
      (u.cross+u.offset b*B-2*c u.n*u.A*u.p)*hz
  have hs := (h.low.mul ht).mul (w.reg.mul_mem (w.reg.mul_mem (w.inv_const (2*u.n))
    h.unitA.2) (w.inv_mem ho.le))
  rw [hx] at hs
  convert hs using 1
  have h₁ := h.unitA.1
  have h₂ := (map_ne_zero c).mpr (mul_ne_zero two_ne_zero u.nn)
  field_simp

theorem multiplier : u.offset b+2*(u.f-2*u.K) ≠ 0 := by
  intro he
  have hl : u.f = u.offset b + c b := by rw [offset,sub_add_cancel,f]
  have hx := Place.two_terms (b := 2*b) (d := 3) h.low h.nh (w.const (4*a)) (by
    rw [hl] at he
    simp only [map_mul,map_ofNat]
    linear_combination he + 4*h.quad)
  exact (by norm_num : (3:ℂ) ≠ 0) hx.2

theorem excluded (ha : ¬u.present 1 1) (hb : u.B = 0) (hc : u.CrossLinear) : False := by
  obtain ⟨l,he⟩ := h.simple hc
  have hs := h.scaled l he
  have hp := h.small_p l he
  have h₁ := h.unitA.1
  have hx := ((hp.mul (w.const u.n)).mul h.mult).mul h.unitA.2
  rw [mul_comm u.p,hs,mul_comm,← mul_assoc,inv_mul_cancel₀ h₁,one_mul] at hx
  rw [hx.const_zero,map_zero,mul_zero] at hs he
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right h.multiplier)).resolve_left u.cn
  let g := u.n^2/(16*a)
  have hg : g ≠ 0 := div_ne_zero (pow_ne_zero 2 u.nn) (mul_ne_zero (by norm_num) h.na)
  apply Low.null_excluded ha hb hz h.zero h.tilt hg
  rw [cross,hz,mul_zero,zero_add] at he
  rw [G,hz,zero_pow (by decide : 2 ≠ 0),zero_add,h.quad]
  unfold g
  rw [map_div₀,map_pow,map_mul,map_ofNat]
  have hn := u.cn
  have hn' := (map_ne_zero c).mpr h.na
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hy : 4*u.Y = -c u.n*u.offset b := by
    apply mul_left_cancel₀ hn
    linear_combination he
  field_simp
  linear_combination (4*u.Y-c u.n*u.offset b)*hy

end Weak

end QS.ClockCurve.Curve
