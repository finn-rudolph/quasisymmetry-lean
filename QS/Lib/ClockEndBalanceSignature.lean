module

public import QS.Lib.ClockCurveExclusionProfiles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Separate the real profile values from the oriented identities. -/

public section

namespace QS.ClockCurve.Curve

open scoped ComplexConjugate

theorem real_signature (u : Curve) (d q : ℚ)
    (h₁ : u.Δ+Complex.I*u.B = d) (h₂ : u.C₀-Complex.I*u.C₂₁ = q) :
    u.Signature d q := by
  have hc : u.Δ-Complex.I*u.B = d := by
    have hh := congrArg (starRingEnd ℂ) h₁
    simpa only [Δ,B,map_add,map_sub,map_mul,map_ratCast,Complex.conj_ofReal,Complex.conj_I,
      neg_mul,← sub_eq_add_neg] using hh
  have hd : u.C₀+Complex.I*u.C₂₁ = q := by
    have hh := congrArg (starRingEnd ℂ) h₂
    simpa only [C₀,C₂₁,map_add,map_sub,map_mul,map_ratCast,Complex.conj_ofReal,Complex.conj_I,
      neg_mul,sub_neg_eq_add] using hh
  refine ⟨?_,?_,?_,?_⟩
  · apply (mul_eq_zero.mp (show Complex.I*u.B = 0 by linear_combination (h₁-hc)/2)).resolve_left
    exact Complex.I_ne_zero
  · apply (mul_eq_zero.mp (show Complex.I*u.C₂₁ = 0 by linear_combination (hd-h₂)/2)).resolve_left
    exact Complex.I_ne_zero
  · linear_combination (h₁+hc)/2
  · linear_combination (h₂+hd)/2

end QS.ClockCurve.Curve
