module

public import QS.Lib.IndependentClockExclusionSeriesApply
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The next term in the Riccati equation after V₁ = 0. -/

public section

namespace QS.ClockExclusion.Series

open PowerSeries

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

omit [CharZero K] in
theorem third_product (a b : K⟦X⟧) : coeff 3 (a*b) =
    coeff 0 a * coeff 3 b + coeff 1 a * coeff 2 b +
      coeff 2 a * coeff 1 b + coeff 3 a * coeff 0 b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a * coeff j b)]
  simp [Finset.sum_range_succ]

theorem Kinematics.third_tilt (h : Kinematics y) (r : Early y) :
    y 57 = y 39*(y 2^2 + y 39^2) := by
  have he := h.tilt 3 (by decide)
  rw [tiltLhs,third_product,tiltRhs,map_add,map_add,pow_two (state y 0),
    third_product,coeff_mul_X_pow',coeff_mul_X_pow'] at he
  have hs : ∀ i, coeff i (PowerSeries.derivative (state y 0)*X) =
      coeff i (state y 0)*i := by
    rintro (_|i)
    · simp
    rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ]
  simp only [map_sub,hs] at he
  have hv : y 40 = 0 := Initial.vel h r
  norm_num [state,coeff_mk,code,coeff_C,coeff_mul_X_pow',hv,h.second_tilt] at he
  rw [← map_pow,coeff_C_mul,map_sub,coeff_mul_X_pow'] at he
  norm_num at he
  linear_combination -he/2

end QS.ClockExclusion.Series
