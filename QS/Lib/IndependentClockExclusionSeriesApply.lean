module

public import QS.Lib.IndependentClockExclusionSeriesInitial
public import QS.Lib.IndependentClockExclusionSeriesTilt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interpretation of the first two coefficients. -/

public section

namespace QS.ClockExclusion.Series.Initial

open ActiveClock Packed

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

theorem vel (h : Kinematics y) (r : Early y) : v₁ y = 0 := by
  have he := by_check h (by simp) n_one (r.n 1 (by decide))
    ((num y (-11520)).mul (Packed.var y 40))
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem data (h : Kinematics y) (r : Early y) :
    ∀ c ∈ corrections, Gives y c.2 (y c.1) := by
  simp only [corrections,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · have he : y 40 = 0 := vel h r
    change Gives y empty (y 40)
    rw [he]
    exact zero_val _
  change Gives y _ (y 48)
  rw [h.second_tilt]
  exact ((Packed.var y 39).square.add (Packed.var y 2).square).neg

theorem spin (h : Kinematics y) (r : Early y) : u₂ y = 0 := by
  have he := by_check h (data h r) c_two (r.c 2 le_rfl)
    ((num y 48).mul (Packed.var y 50))
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

omit [CharZero K] in
theorem diff (r : Early y) : Gives y difference 0 := by
  have hc : Gives y cofactor (val y cofactor) := fun _ => rfl
  simpa only [mul_zero,neg_zero,add_zero] using!
    (r.n 2 le_rfl).add (hc.mul (r.q 2 le_rfl)).neg

theorem tilt (h : Kinematics y) (r : Early y) : 2*x₁ y^2+y 2^2 = 0 := by
  have he := by_check h (data h r) n_two (diff r)
    ((num y (-2304)).mul (((num y 2).mul (Packed.var y 39).square).add (Packed.var y 2).square))
  simpa only [Int.cast_ofNat] using! (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem offset (h : Kinematics y) (r : Early y) :
    E y = (D y+4)*x₁ y^2/(6*y 2^2) + x₁ y*y 26/y 2 + D y/6 - 1/4 := by
  have hd : Gives y d (D y) := by
    simpa only [Int.cast_ofNat,Int.cast_neg,neg_mul,sub_eq_add_neg,D] using!
      ((((num y 2).add ((num y (-4)).mul (Packed.var y 25))).add
        ((num y 2).mul (Packed.var y 27))).add (Packed.var y 37).neg)
  have ho : Gives y e (E y) := by
    rw [E,sub_eq_add_neg]
    exact (Packed.var y 27).add (Packed.var y 25).neg
  have he := by_check h (data h r) q_two (r.q 2 le_rfl)
    ((num y (-2)).mul (((((num y 12).mul (Packed.var y 26)).mul
      (Packed.var y 2)).mul (Packed.var y 39)).add
      ((((num y 2).mul hd).add (num y 8)).mul (Packed.var y 39).square |>.add
      ((((num y 2).mul hd).add (((num y (-12)).mul ho).add (num y (-3)))).mul
        (Packed.var y 2).square))))
  have hn : y 2 ≠ 0 := left_ne_zero_of_mul_eq_one h.n
  change E y = (D y+4)*y 39^2/(6*y 2^2) + y 39*y 26/y 2 + D y/6 - 1/4
  push_cast at he
  field_simp
  linear_combination he

end QS.ClockExclusion.Series.Initial
