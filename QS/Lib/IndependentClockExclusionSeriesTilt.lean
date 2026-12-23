module

public import QS.Lib.IndependentClockExclusionSeriesRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The second coefficient of the fast tilt comes directly from
the Riccati equation, without any oscillator comparison. -/

public section

namespace QS.ClockExclusion.Series

open PowerSeries

variable {K : Type*} [Field K] {y : ℕ → K}

theorem second_product (a b : K⟦X⟧) : coeff 2 (a*b) =
    coeff 0 a * coeff 2 b + coeff 1 a * coeff 1 b + coeff 2 a * coeff 0 b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a * coeff j b)]
  simp [Finset.sum_range_succ]

theorem Kinematics.second_tilt (h : Kinematics y) :
    y 48 = -(y 39 ^ 2 + y 2 ^ 2) := by
  have he := h.tilt 2 (by decide)
  rw [tiltLhs,second_product,tiltRhs,map_add,map_add,pow_two (state y 0),
    second_product,coeff_mul_X_pow',coeff_mul_X_pow'] at he
  have hs : ∀ i, coeff i (PowerSeries.derivative (state y 0)*X) =
      coeff i (state y 0)*i := by
    rintro (_|i)
    · simp
    rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ]
  simp only [map_sub,hs] at he
  norm_num [state,coeff_mk,code,coeff_C,coeff_mul_X_pow'] at he
  linear_combination -he

end QS.ClockExclusion.Series
