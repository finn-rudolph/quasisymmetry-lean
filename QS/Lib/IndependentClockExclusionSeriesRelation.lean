module

public import QS.Lib.IndependentClockExclusionSeriesCubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read the cubic profile identity before using reality. -/

public section

namespace QS.ClockExclusion.Series.Cubic

open ActiveClock PressurePlace PressurePlace.Face

variable {K : Type*} [Field K] [CharZero K] {y : ℕ → K}

theorem inputs (h : Kinematics y) (r : Early y) (hb : y 26 = 0) (hd : D y = 12*E y+7) :
    ∀ c ∈ replacements, Packed.Gives y c.2 (y c.1) := by
  simp only [replacements,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  rintro c ((rfl|rfl|rfl)|hc)
  · change Packed.Gives _ empty (y 26)
    rw [hb]
    exact zero_val _
  · have he : pp.val y = y 37 := by
      simp only [pp,Edge.sum,Formula.val]
      push_cast
      unfold D E at hd
      linear_combination hd
    change Packed.Gives y (pack pp) (y 37)
    rw [← he]
    exact pack_val _
  · have hz : y 50 = 0 := Initial.spin h r
    change Packed.Gives y empty (y 50)
    rw [hz]
    exact zero_val _
  exact Initial.data h r c hc

theorem pivot (h : Kinematics y) (r : FiniteRows y)
    (hb : y 26 = 0) (hd : D y = 12*E y+7) :
    y 28 = y 30-6*E y^2/5-13*E y/5-47/60-7*x₁ y*y 29/(5*y 2) := by
  have he := by_compare h (inputs h r.toEarly hb hd) check (r.m6 3 (by decide))
  have ht : (y 39)^2 = -(y 2)^2/2 := by
    have hs : 2*y 39^2+y 2^2 = 0 := Initial.tilt h r.toEarly
    linear_combination hs/2
  have hn : y 2 ≠ 0 := left_ne_zero_of_mul_eq_one h.n
  have ha : y 3 * (-(y 2)^2 / 2) = -y 2 / 2 := by
    linear_combination -y 2*h.n/2
  simp only [formM,J,G,E₀,b,Edge.sum,Edge.prod,val_power,Formula.val,ht,ha] at he
  push_cast at he
  change y 28 = y 30-6*E y^2/5-13*E y/5-47/60-7*y 39*y 29/(5*y 2)
  unfold E
  field_simp
  apply mul_left_cancel₀ hn
  linear_combination -5*he/6

end QS.ClockExclusion.Series.Cubic
