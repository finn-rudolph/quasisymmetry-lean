module

public import QS.Lib.IndependentClockExclusionPulse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first two coefficients of both oscillators. -/

public section

namespace QS.ClockExclusion.Series.Pulse

open ActiveClock PowerSeries PressurePlace PressurePlace.Face

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

omit [CharZero K] in
theorem coeff_zero_mul (a b : K⟦X⟧) : coeff 0 (a*b) = coeff 0 a * coeff 0 b := by
  simp

omit [CharZero K] in
theorem product_one (a b : K⟦X⟧) : coeff 1 (a*b) =
    coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a * coeff j b)]
  simp [Finset.sum_range_succ]

theorem mode_values (h : Kinematics y) (r : Early y) :
    y 42 = y 2*y 20 ∧ y 43 = -y 2*y 19 ∧
    y 44 = 2*y 2*y 22 ∧ y 45 = -2*y 2*y 21 ∧
    y 51 = y 39^2*y 19 ∧ y 52 = y 39^2*y 20 ∧
    y 53 = -2*y 2^2*y 21 ∧ y 54 = -2*y 2^2*y 22 := by
  obtain ⟨ha,hb⟩ := h.first 0 (by decide)
  obtain ⟨hc,hd⟩ := h.second 0 (by decide)
  obtain ⟨ha',hb'⟩ := h.first 1 (by decide)
  obtain ⟨hc',hd'⟩ := h.second 1 (by decide)
  have hv : y 40 = 0 := Initial.vel h r
  simp only [product_one,coeff_zero_mul,coeff_derivative,state,code,coeff_mk,
    map_neg,coeff_C] at ha hb hc hd ha' hb' hc' hd'
  norm_num [hv] at ha hb hc hd ha' hb' hc' hd'
  refine ⟨by linear_combination ha,by linear_combination hb,by linear_combination hc,
    by linear_combination hd,?_,?_,?_,?_⟩
  · rw [Cubic.square h r]; linear_combination ha'/2+y 2*hb/2
  · rw [Cubic.square h r]; linear_combination hb'/2-y 2*ha/2
  · linear_combination hc'/2+y 2*hd
  linear_combination hd'/2-y 2*hc

theorem modes (h : Kinematics y) (r : Early y) :
    ∀ c ∈ transported, Packed.Gives y c.2 (y c.1) := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := mode_values h r
  simp only [transported,List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    dsimp only <;>
    intro he <;> rw [pack_val _ he] <;>
    simp only [Cubic.n,Cubic.A,Edge.prod,val_power,Formula.val,ha,hb,hc,hd,ha',hb',hc',hd'] <;>
    push_cast <;> ring

end QS.ClockExclusion.Series.Pulse
