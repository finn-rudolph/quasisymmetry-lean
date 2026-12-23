module

public import QS.Lib.ClockCurveExclusionAngular
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import QS.Lib.TaylorFieldClock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Quotient rule in ℂ(X), checked using the faithful unit clock.
Normalize by jn at either end so the derivation sends the local
coordinate y to −y. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock TaylorField LaurentSeries

noncomputable section

private theorem unitClock : ∃ z, Eigen Complex.I z := by
  refine ⟨_,eigen_of_ne ?_ Complex.I_ne_zero (taylorLaurent_clock_ne_zero (s₀ := 0) 1)⟩
  rw [derivative_taylorLaurent_clock,Complex.ofReal_one,mul_one]

theorem unitLaw : IsDerivative (flow Complex.I) := by
  obtain ⟨z,h⟩ := unitClock
  constructor
  · intro a b
    apply (show Function.Injective (atPhase h) from (atPhase h).injective)
    rw [at_D,map_add,map_add,map_add,at_D,at_D]
  · intro a b
    apply (show Function.Injective (atPhase h) from (atPhase h).injective)
    rw [at_D,map_mul,derivative_mul,map_add,map_mul,map_mul,at_D,at_D]

theorem unit_const (c : ℂ) : flow Complex.I (C₀ c) = 0 := by
  obtain ⟨z,h⟩ := unitClock
  apply (show Function.Injective (atPhase h) from (atPhase h).injective)
  rw [at_D,at_C,TaylorField.derivative_C,map_zero]

theorem unit_X : flow Complex.I X₀ = C₀ Complex.I * X₀ := by
  obtain ⟨z,h⟩ := unitClock
  apply (show Function.Injective (atPhase h) from (atPhase h).injective)
  rw [at_D,at_X,h.speed,map_mul,at_X,at_C]

def euler (j : ℂ) := (C₀ j)⁻¹ • unitLaw.intDeriv

theorem eu (j : ℂ) (a : Rat) : euler j a = (C₀ j)⁻¹ * flow Complex.I a := rfl

theorem eu_const (j a : ℂ) : euler j (C₀ a) = 0 := by rw [eu,unit_const,mul_zero]

theorem eu_flow {j : ℂ} (hj : j ≠ 0) (n : ℂ) (a : Rat) :
    flow (Complex.I*n) a = C₀ j * C₀ n * euler j a := by
  have hn := (map_ne_zero C₀).mpr hj
  rw [eu,flow,flow,map_mul]
  field_simp


theorem eu_top : euler Complex.I X₀⁻¹ = -X₀⁻¹ := by
  have h := (map_ne_zero C₀).mpr Complex.I_ne_zero
  have hx : X₀ ≠ 0 := RatFunc.transcendental_X.ne_zero
  rw [eu,unitLaw.inv,unit_X]
  field_simp

theorem eu_bot (H : ℂ) : euler (-Complex.I) (X₀/C₀ H) = -(X₀/C₀ H) := by
  have h := (map_ne_zero C₀).mpr Complex.I_ne_zero
  rw [eu,div_eq_mul_inv,unitLaw.mul,unitLaw.inv,unit_const,unit_X,map_neg,neg_zero,zero_mul,mul_zero,add_zero]
  field_simp

theorem tr_top : Transcendental ℂ X₀⁻¹ := by
  intro h
  exact RatFunc.transcendental_X (K := ℂ) (by simpa using h.inv)

theorem tr_bot {H : ℂ} (h : H ≠ 0) : Transcendental ℂ (X₀/C₀ H) := by
  intro he
  have hn := (map_ne_zero C₀).mpr h
  have hh : IsAlgebraic ℂ (C₀ H) := isAlgebraic_algebraMap H
  exact RatFunc.transcendental_X (K := ℂ) (by simpa only [div_mul_cancel₀ _ hn] using he.mul hh)

end
end QS.ClockCurve.Rational.Projection
