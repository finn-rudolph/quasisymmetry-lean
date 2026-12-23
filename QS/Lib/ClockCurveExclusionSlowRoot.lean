module

public import QS.Lib.ClockCurveExclusionSlowCubic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Transcendence at the given center lets us read all four
coefficients without adjoining any real-variable data. -/

public section

namespace QS.ClockCurve.Low

open ActiveClock TaylorField Polynomial IntermediateField

private theorem coeffs {t : Ser} (ht : LaurentSeries.derivative ℂ t ≠ 0)
    {a b d e : ℂ} (he : c a*t^3+c b*t^2+c d*t+c e = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 := by
  have ht' : Transcendental ℂ t := by
    intro ha
    have hb := mem_algebraicClosure_iff.mpr ha
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ Ser),
      IntermediateField.mem_bot] at hb
    obtain ⟨s,hs⟩ := hb
    exact ht (by rw [← (algebraMap_C s).symm.trans hs,TaylorField.derivative_C])
  let p : ℂ[X] :=
    Polynomial.C a*Polynomial.X^3+Polynomial.C b*Polynomial.X^2+
    Polynomial.C d*Polynomial.X+Polynomial.C e
  have hz : p = 0 := by
    apply transcendental_iff_injective.mp ht'
    simp only [p,map_add,map_mul,map_pow,aeval_X,aeval_C,algebraMap_C,map_zero,he]
  have h (x : ℂ) : a*x^3+b*x^2+d*x+e = 0 := by
    simpa only [p,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_zero] using
      congrArg (Polynomial.eval x) hz
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (h₃ - 3*h₁ + 3*h₀ - h₂)/6
  · linear_combination (h₁ + h₂ - 2*h₀)/2
  · linear_combination (6*h₁ - 2*h₂ - 3*h₀ - h₃)/6
  · simpa using h₀

theorem no_root {t : Ser} (ht : LaurentSeries.derivative ℂ t ≠ 0)
    {m v d : ℂ} (h : cubic (c m) (c v) (c d) t = 0) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rw [cubic_eq] at h
  have hz : c (a₃ m v d)*t^3 + c (a₂ m v d)*t^2 +
      c (a₁ m v d)*t + c (a₀ m v d) = 0 := by
    simpa only [a₃,a₂,a₁,a₀,map_add,map_sub,map_neg,map_mul,map_pow,map_div₀,map_ofNat] using h
  obtain ⟨h₃,h₂,h₁,h₀⟩ := coeffs ht hz
  exact cubic_no m v d h₃ h₂ h₁ h₀

end QS.ClockCurve.Low
