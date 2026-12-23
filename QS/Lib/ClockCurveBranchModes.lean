module

public import QS.Lib.ClockCurveBranchJets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The opposite first phase contributes to the order-two comparison.
Its value is unrestricted. -/

public section
namespace QS.ClockCurve.Curve.Branch.Has

open LaurentSeries TaylorField IntermediateField ActiveClock
open scoped ComplexConjugate

variable {z : Point} {w : EndPlace z.u} {B : Base w} {l : Layer B} (h : Has z l)
include h

theorem pair {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) {d : ℂ}
    (hd : l.J (B.h^(2*m)) 0 0 0 d) :
    l.J (z.u.cosMode j m*B.h^m) (z.lead j m) 0 0 (d*(conj (z.u.amp j m)*(-z.r)^m)) ∧
    l.J (z.u.sinMode j m*B.h^m) (-Complex.I*z.lead j m) 0 0
      (Complex.I*d*(conj (z.u.amp j m)*(-z.r)^m)) := by
  have hp : (z.u.cosMode j m+c Complex.I*z.u.sinMode j m)*B.h^m =
      c (2*z.lead j m) := by
    rw [z.u.plus hj hm,Point.lead,mul_assoc (c _),← mul_pow]
    have he : z.u.z*B.h = c (-1/z.r) := by
      rw [h.phase,clock,map_neg,map_div₀,map_neg,map_one]
      have h₁ := z.u.nz
      have h₂ := (map_ne_zero c).mpr h.coeff.nr
      field_simp
    rw [he]
    simp only [map_mul,map_ofNat,map_pow]
    ring
  have hn : (z.u.cosMode j m-c Complex.I*z.u.sinMode j m)*B.h^m =
      c (2*(conj (z.u.amp j m)*(-z.r)^m))*B.h^(2*m) := by
    rw [z.u.minus hj hm]
    have he : z.u.z⁻¹ = c (-z.r)*B.h := by
      rw [h.phase,clock,mul_inv,← mul_assoc,mul_inv_cancel₀ ((map_ne_zero c).mpr
        (neg_ne_zero.mpr h.coeff.nr)),one_mul]
    rw [he,two_mul m,pow_add]
    simp only [map_mul,map_pow,map_ofNat,mul_pow]
    ring
  have hh := Layer.J.const l (2*z.lead j m)
  rw [← hp] at hh
  have he := hd.smul (2*(conj (z.u.amp j m)*(-z.r)^m))
  rw [← hn] at he
  constructor
  · convert (hh.add he).smul (1/2) using 1
    · rw [map_div₀,map_one,map_ofNat]
      have ht := two_ne
      field_simp
      ring
    all_goals ring
  convert (hh.sub he).smul (-Complex.I/2) using 1
  · rw [map_div₀,map_neg,map_ofNat]
    have ht := two_ne
    field_simp
    linear_combination 2*z.u.sinMode j m*B.h^m*ci_sq
  all_goals ring

theorem small_mode {j : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j 1) :
    l.J (z.u.cosMode j 1*B.h) (z.lead j 1) 0 0 (z.δ*z.opp j) ∧
    l.J (z.u.sinMode j 1*B.h) (-Complex.I*z.lead j 1) 0 0 (Complex.I*z.δ*z.opp j) := by
  have hh : l.J (B.h^(2*1)) 0 0 0 z.δ := by
    rw [h.hd,Layer.J]
    simp only [mul_one,map_zero,zero_mul,zero_add]
    exact l.quadTail
  simpa only [pow_one,Point.opp] using h.pair hj hm hh

theorem high_mode {j : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j j) (hn : 2 ≤ j) :
    l.J (z.u.cosMode j j*B.h^j) (z.lead j j) 0 0 0 ∧
    l.J (z.u.sinMode j j*B.h^j) (-Complex.I*z.lead j j) 0 0 0 := by
  have hh : l.J (B.h^(2*j)) 0 0 0 0 := by
    simp only [Layer.J,map_zero,zero_mul,zero_add,sub_zero]
    apply Layer.Tail.of_gt
    right
    rw [w.law.pow B.hn]
    have hj' : (4:ℚ) ≤ ↑(2*j) := by exact_mod_cast (show 4 ≤ 2*j by omega)
    nlinarith [l.hi,B.pos]
  simpa only [mul_zero,zero_mul] using h.pair hj hm hh

end QS.ClockCurve.Curve.Branch.Has
