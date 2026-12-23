module

public import QS.Lib.ClockSpinRules
public import QS.Lib.ClockSpinSlowCheck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Reduction at the slow profile before and after fixing the speed. -/

public section

namespace QS.ClockCurve.Curve.SpinJet.Params

open ActiveClock Slice Packed

variable {u : Curve} {z : Params u}

theorem small_rules (hs : u.Slow) (q : Rule) (hq : q ∈ smallRules) :
    q.Holds z.env := by
  simp only [smallRules,List.mem_cons,List.not_mem_nil,or_false] at hq
  obtain ⟨_,_,hd,hc⟩ := hs.1
  rcases hq with rfl | rfl
  · apply varRule
    simp only [Form.val]
    push_cast
    change 2*(u.d.profiles.b 2 0:ℂ)+3 = 2*u.d.profiles.b 0 2
    unfold Curve.Δ at hd
    linear_combination -2*hd
  · apply varRule
    simp only [Form.val]
    push_cast
    change 2*(u.d.profiles.b 1 2:ℂ)+7 = 2*u.d.profiles.b 3 0
    unfold Curve.C₀ at hc
    linear_combination -2*hc

theorem lead_rules (hs : u.Slow) (q : Rule) (hq : q ∈ leadRules) :
    q.Holds z.env := by
  rcases List.mem_cons.mp hq with rfl | hq
  · apply varRule
    change z.R+((-1:ℤ):ℂ) = ((1:ℤ):ℂ)*(z.R-1)
    push_cast
    ring
  exact small_rules hs _ hq

theorem slow_rules (hs : u.Slow) (hR : z.R = 2/3) (hX : z.X = 3/2)
    (ht : z.t^2 = -1) (q : Rule) (hq : q ∈ slowRules) :
    q.Holds z.env := by
  rcases List.mem_append.mp hq with hq | hq
  swap
  · exact small_rules hs _ hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · apply varRule
    change ((2:ℤ):ℂ) = ((3:ℤ):ℂ)*z.R
    rw [hR]; norm_num
  · apply varRule
    change ((-1:ℤ):ℂ) = ((3:ℤ):ℂ)*(z.R-1)
    rw [hR]; norm_num
  · apply varRule
    change ((3:ℤ):ℂ) = ((2:ℤ):ℂ)*z.X
    rw [hX]; norm_num
  · apply varRule
    simp only [Form.sum,Form.val,SpinJet.neg]
    push_cast
    change 5+(-2*(u.d.profiles.b 2 0:ℂ)+(-1)*u.d₀) = 1*u.d.profiles.pp
    have hd := hs.1.2.2.1
    unfold Curve.d₀
    unfold Curve.Δ at hd
    linear_combination -2*hd
  · change Gives z.env (Packed.const (-1)) (((1:ℤ):ℂ)*(z.t*(z.t*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,ht]
    simpa only [Int.cast_neg,Int.cast_one] using num z.env (-1)

end QS.ClockCurve.Curve.SpinJet.Params
