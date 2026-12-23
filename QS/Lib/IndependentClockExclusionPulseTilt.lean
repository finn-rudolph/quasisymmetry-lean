module

public import QS.Lib.IndependentClockExclusionPulseModes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Riccati multipliers in the moving-term comparison. -/

public section

namespace QS.ClockExclusion.Series.Pulse

open ActiveClock PowerSeries PressurePlace PressurePlace.Face

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

omit [CharZero K] in
theorem convolution (a b : K⟦X⟧) (j : ℕ) :
    coeff j (a*b) = ∑ i ∈ Finset.range (j+1), coeff i a * coeff (j-i) b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => coeff i a * coeff l b)]

omit [CharZero K] in
theorem derivative_X (a : K⟦X⟧) (i : ℕ) :
    coeff i (PowerSeries.derivative a*X) = coeff i a*i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ]

theorem x2 (h : Kinematics y) (r : Early y) : y 48 = -(y 2)^2/2 := by
  rw [h.second_tilt,Cubic.square h r]
  ring

theorem x3 (h : Kinematics y) (r : Early y) : y 57 = y 39*(y 2)^2/2 := by
  rw [h.third_tilt r,Cubic.square h r]
  ring

theorem fourth (h : Kinematics y) (r : Early y) : r4.val y = 0 := by
  have he := h.tilt 4 (by decide)
  rw [tiltLhs,convolution,tiltRhs,map_add,map_add,pow_two (state y 0),
    convolution,coeff_mul_X_pow',coeff_mul_X_pow'] at he
  have hv : y 40 = 0 := Initial.vel h r
  have hk : y 1^2 = -1/4 := by
    have hh : (-4:K) * y 1^2 = 1 := by rw [← h.root,← mul_pow,h.k,one_pow]
    linear_combination -hh/4
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,map_sub,derivative_X,
    coeff_C_mul,coeff_mul_X_pow',state,coeff_mk,code,hk] at he
  norm_num [hv,x2 h r,x3 h r] at he
  simp only [r4,X₄,V₂,Cubic.t,Cubic.n,Edge.sum,Edge.prod,Formula.val,val_power]
  push_cast
  linear_combination 4*he+4*y 2^2*Cubic.square h r

theorem fifth (h : Kinematics y) (r : Early y) : r5.val y = 0 := by
  have he := h.tilt 5 (by decide)
  rw [tiltLhs,convolution,tiltRhs,map_add,map_add,pow_two (state y 0),
    convolution,coeff_mul_X_pow',coeff_mul_X_pow'] at he
  have hv : y 40 = 0 := Initial.vel h r
  have hu : y 50 = 0 := Initial.spin h r
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,map_sub,derivative_X,
    coeff_C_mul,coeff_mul_X_pow',state,coeff_mk,code] at he
  norm_num [hv,hu,x2 h r,x3 h r] at he
  simp only [r5,X₅,X₄,V₂,V₃,Cubic.A,Cubic.n,Edge.sum,Edge.prod,Formula.val,val_power]
  push_cast
  linear_combination 2*he

end QS.ClockExclusion.Series.Pulse
