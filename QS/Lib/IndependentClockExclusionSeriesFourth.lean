module

public import QS.Lib.IndependentClockExclusionSeriesRelation
public import QS.Lib.IndependentClockExclusionSeriesThirdTilt
public import QS.Lib.IndependentClockExclusionSeriesCurl
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Eliminate the free spin coefficient between C₃ and C₄.
The Q correction eliminates all dependence on the higher speed jets. -/

public section

namespace QS.ClockExclusion.Series.Cubic

open ActiveClock PressurePlace PressurePlace.Face

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

theorem curl_data (h : Kinematics y) (r : Early y) (hb : y 26 = 0)
    (hd : D y = 12*E y+7) (hj : y 29 = 0) :
    ∀ c ∈ curlInputs, Packed.Gives y c.2 (y c.1) := by
  simp only [curlInputs,List.mem_append,List.mem_singleton]
  rintro c (rfl|hc)
  · change Packed.Gives y empty (y 29)
    rw [hj]
    exact zero_val _
  exact inputs h r hb hd c hc

theorem last_data (h : Kinematics y) (r : Early y) (hb : y 26 = 0)
    (hd : D y = 12*E y+7) (hj : y 29 = 0) :
    ∀ c ∈ lastInputs, Packed.Gives y c.2 (y c.1) := by
  simp only [lastInputs,List.mem_append,List.mem_singleton]
  rintro c (rfl|hc)
  · change Packed.Gives y (pack (Formula.mul A s)) (y 57)
    rw [h.third_tilt r]
    simpa only [s,A,n,Formula.val,val_power] using
      (pack_val (y := y) (Formula.mul A s))
  exact curl_data h r hb hd hj c hc

omit [CharZero K] in
theorem combo_vanish (r : FiniteRows y) : Packed.Gives y combo 0 := by
  simpa only [mul_zero,neg_zero,add_zero,combo] using
    (r.c4 4 (by decide)).add ((pack_val pivotQ).mul (r.q4 3 (by decide))).neg

theorem square (h : Kinematics y) (r : Early y) : (y 39)^2 = -(y 2)^2/2 := by
  have hs : 2*y 39^2+y 2^2 = 0 := Initial.tilt h r
  linear_combination hs/2

theorem spin_relation (h : Kinematics y) (r : FiniteRows y)
    (hb : y 26 = 0) (hd : D y = 12*E y+7) (hj : y 29 = 0) :
    304*E y^2-78*E y-30*y 25-40*y 30+10*y 2*y 41-151 = 0 := by
  have he := by_compare h (curl_data h r.toEarly hb hd hj) test_three (r.c4 3 (by decide))
  have hu : E₀.val y = E y := by simp [E₀,E,Formula.val,sub_eq_add_neg]
  have hp := pivot h r hb hd
  rw [hj,mul_zero,zero_div,sub_zero] at hp
  simp only [formC,low,med,high,n,A,F,W,t,Edge.prod,Edge.sum,Formula.val,val_power,
    hu,square h r.toEarly,hp] at he
  push_cast at he
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.n)
  linear_combination 5*he/6 + 10*y 2*(112*E y^2+103*E y-3*y 25-4*y 30+45/2)*h.n

theorem mixed (h : Kinematics y) (r : FiniteRows y)
    (hb : y 26 = 0) (hd : D y = 12*E y+7) (hj : y 29 = 0) :
    -128*E y^2-138*E y+6*y 25+8*y 30-39+(24*E y+22)*y 2*y 35+
      (24*E y+20)*y 2*y 41 = 0 := by
  have he := by_compare h (last_data h r.toEarly hb hd hj) test_four (combo_vanish r)
  have hu : E₀.val y = E y := by simp [E₀,E,Formula.val,sub_eq_add_neg]
  simp only [formCombo,medQ,highQ,n,A,F,W,s,t,Edge.prod,Edge.sum,Formula.val,val_power,
    hu,square h r.toEarly] at he
  push_cast at he
  have hn := left_ne_zero_of_mul_eq_one h.n
  have hx : y 39 ≠ 0 := by
    intro hx
    have hh := square h r.toEarly
    rw [hx,zero_pow (by decide : 2 ≠ 0)] at hh
    apply pow_ne_zero 2 hn
    linear_combination 2*hh
  apply mul_left_cancel₀ (mul_ne_zero hx hn)
  linear_combination he/12-y 39*y 2*(-128*E y^2-82*E y+6*y 25+8*y 30-5)*h.n

theorem cubic (h : Kinematics y) (r : FiniteRows y)
    (hb : y 26 = 0) (hd : D y = 12*E y+7) (hj : y 29 = 0) :
    3648*E y^3 + 2744*E y^2 - (120*E y+110)*T y - 1902*E y - 1315 = 0 := by
  unfold T
  linear_combination (12*E y+10)*spin_relation h r hb hd hj-5*mixed h r hb hd hj

end QS.ClockExclusion.Series.Cubic
