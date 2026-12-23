module

public import Mathlib.Data.Rat.Cast.CharZero
import QS.Lib.ParticularPlaceCubicRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Nonresonance needed in ordinary comparisons. For the three
linear-tilt cases only the interval (0,2] matters. At bounded tilt
the nonintegral tests are needed up to order six. -/

@[expose] public section

namespace QS.ClockExclusion

def indicialLinear (i : Bool) (s : ℚ) :=
  if i then (s+2)*(s+3)*(40*s^2-1243*s+5529)*(40*s^2-683*s-200)
  else (s-5)*(s+2)*(8*s^2-59*s+65)*(8*s^2-11*s-40)
def indicialMixed (s : ℚ) :=
  s*(s+2)*(s+3)*(143492*s^3-2805516*s^2+16999595*s-32205205)

theorem nonsquare (s : ℚ) : 8*s^2-59*s+65 ≠ 0 := by
  intro he
  have hs : (16*s-59)^2 = 1401 := by linear_combination 32*he
  obtain ⟨k,hk⟩ := PressurePlace.cubic_integer (z := 16*s-59) 0 1401 0
    (by push_cast; linear_combination (16*s-59)*hs)
  rw [hk] at hs
  have hh : k^2 = 1401 := by exact_mod_cast hs
  rcases le_or_gt k (-38) with h|h
  · nlinarith
  rcases le_or_gt k 37 with h' | h'
  · have : -37 ≤ k := by omega
    nlinarith
  have : 38 ≤ k := by omega
  nlinarith

theorem linear_det (i : Bool) {s : ℚ} (hl : 0 < s) (hu : s ≤ 2) :
    indicialLinear i s ≠ 0 := by
  have hq : s^2 ≤ 2*s := by nlinarith
  unfold indicialLinear
  split
  · apply mul_ne_zero
    · exact mul_ne_zero (by positivity) (ne_of_gt (by nlinarith))
    exact ne_of_lt (by nlinarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_lt (by linarith))
    (by positivity)) (nonsquare _)) (ne_of_lt (by nlinarith))

theorem mixed_det {s : ℚ} (hl : 0 < s) (hu : s ≤ 2) :
    indicialMixed s ≠ 0 := by
  have hh : s^3 ≤ 2*s^2 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg s)]
  refine mul_ne_zero (by positivity) (ne_of_lt ?_)
  nlinarith [sq_nonneg (2-s)]

end QS.ClockExclusion
