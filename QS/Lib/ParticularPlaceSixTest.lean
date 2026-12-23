module

public import QS.Lib.ParticularPlaceSixH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open Face Cert

theorem six_test {u : ℕ → ℂ} {J m Z : ℂ} (hc : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (h0 : m ≠ 0) (hb : m + 1 ≠ 0)
    (hQ : eval (atData (-1) u J m 6 Z) (top lossSix flat 2 0 (cut (signPoly rowQ))) = 0)
    (hC : eval (atData (-1) u J m 6 Z) (top lossSix flat 4 0 (cut (signPoly rowC32))) = 0)
    (hH : eval (atData (-1) u J m 6 Z) (top lossSix flat 8 0 (cut (signPoly rowQ3))) = 0) :
    False := by
  have hn : u 2 ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have eq := index_ok q_six hc hj m Z
  have ec := index_ok c_six hc hj m Z
  have eh := index_ok h_six hc hj m Z
  norm_num only [Int.cast_ofNat] at eq ec eh
  rw [eq] at hQ
  rw [ec] at hC
  rw [eh] at hH
  norm_num [sixQ, sixC, sixH, sixForm, lin, quad, cub, stepA, stepZ, baseFactor, power,
    Formula.val, args, hn, h0, hb] at hQ hC hH
  apply h0
  linear_combination ((10 * m + 43) * hQ - (8 * m ^ 2 + 2 * m - 9) * hC +
    2 * (4 * m + 5) * hH) / 69

end QS.PressurePlace
