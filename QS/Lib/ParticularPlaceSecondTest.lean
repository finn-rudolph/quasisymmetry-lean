module

public import QS.Lib.ParticularPlaceSecond
import QS.Lib.ParticularPlaceCubicRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open Face Cert

theorem second_inconsistent (m d : ℂ) (hm : m ≠ 0)
    (eq : (d - 2) * (d - 5) * m + (3 * d - 10) = 0)
    (ec : m ^ 2 * (d ^ 4 - 27 * d ^ 3 + 226 * d ^ 2 - 732 * d + 760) +
      (m * (5 * d ^ 3 - 150 * d ^ 2 + 880 * d - 784) - 48 * d ^ 2 + 412 * d - 840) = 0) :
    3 * d ^ 3 - 46 * d ^ 2 + 200 * d - 144 = 0 := by
  let S := (d - 2) * (d - 5)
  let T := 3 * d - 10
  let U := d ^ 4 - 27 * d ^ 3 + 226 * d ^ 2 - 732 * d + 760
  let V := 5 * d ^ 3 - 150 * d ^ 2 + 880 * d - 784
  have hs : S ≠ 0 := by
    intro h
    rw [show (d - 2) * (d - 5) = 0 from h, zero_mul, zero_add] at eq
    apply (show (20 : ℂ) ≠ 0 by norm_num)
    unfold S at h
    linear_combination -9 * h + (3 * d - 11) * eq
  have ht : T ≠ 0 := by
    intro h
    rw [show 3 * d - 10 = 0 from h, add_zero] at eq
    exact (mul_ne_zero hs hm) eq
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  unfold S T
  linear_combination (norm := (unfold S T U V; ring1)) ((U * (S * m - T) + V * S) * eq - S ^ 2 * ec) / 6

theorem second_test {u : ℕ → ℂ} {J m Z : ℂ} {d : ℚ}
    (hc : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (h0 : m ≠ 0) (hb : m + 1 ≠ 0) (hz : Z ≠ 0) (hd : 0 < d) (h6 : d < 6)
    (hQ : eval (atData (-1) u J m d Z) (top mainW signLoss 8 (-1) (signPoly rowQ)) = 0)
    (hC : eval (atData (-1) u J m d Z) (top mainW signLoss 10 (-1) (signPoly rowC32)) = 0) :
    False := by
  have hn : u 2 ≠ 0 := left_ne_zero_of_mul_eq_one hc
  rw [atZero_ok q_second hc hj] at hQ
  rw [atZero_ok c_second hc hj] at hC
  norm_num [secondQ, secondC, coeff3, scaled, power, Formula.val, args, hn, h0, hb, hz,
    ← sub_eq_add_neg] at hQ hC
  apply indicial_cubic hd h6
  exact_mod_cast (second_inconsistent m d h0 (by linear_combination hQ)
    (by linear_combination hC))

end QS.PressurePlace
