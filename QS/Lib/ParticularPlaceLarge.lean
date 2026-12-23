module

public import QS.Lib.ParticularPlaceSpeedSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles}

open Rows

/-- Once the tilt exceeds both 1 and k⁻², it dominates the logarithmic speed.
Otherwise the forced spin is at most max(k,L), too small in Riccati. -/
theorem large_speed_bound (m : Motion h (r.n : ℂ) x p Y)
    (hq : QIdentity h r x p Y) (hg : p ^ 2 + Y ^ 2 ≠ 0)
    (hv : IsPlace v) (hk : ord v k ≠ 0)
    (hx : 1 < v x) (hh : v (k⁻¹ ^ 2) < v x) :
    v (p - x) ≤ v x := by
  by_contra! hl
  have hl' := hx.trans hl
  have hy := speed_size m hq hg hv hk hl' hl (hh.trans hl)
  have hy' : v (Y / k ^ 2) < v (p - x) * v x := by
    rw [div_eq_mul_inv, ← inv_pow, map_mul]
    apply lt_of_le_of_lt (mul_le_mul_left hy _)
    rcases le_total (v k) (v (p - x)) with he | he
    · rw [max_eq_right he]
      exact mul_lt_mul_of_pos_left hh (zero_lt_one.trans hl')
    rw [max_eq_left he, ← map_mul, sq, ← mul_assoc, mul_inv_cancel₀ m.nk, one_mul, map_inv₀]
    have hk' := hl'.trans_le he
    exact (inv_lt_one_of_one_lt₀ hk').trans (one_lt_mul_of_lt_of_le hl' hx.le)
  have hn := reg_pow (hv.const_le (r.n : ℂ)) 2
  have h1 : v (x ^ 2) < v (p - x) * v x := by
    rw [sq, map_mul]
    exact mul_lt_mul_of_pos_right hl (zero_lt_one.trans hx)
  have h2 : v (1 - ((k ^ 2) ^ 2)⁻¹) < v (p - x) * v x := by
    apply v.map_sub_lt
    · rw [map_one]; exact one_lt_mul_of_lt_of_le hl' hx.le
    rw [← inv_pow, ← inv_pow, sq (k⁻¹ ^ 2), map_mul]
    exact (mul_le_mul_left hh.le _).trans_lt
      (mul_lt_mul_of_pos_left (hh.trans hl) (zero_lt_one.trans hx) |>.trans_eq (mul_comm _ _))
  have h3 : v (algebraMap ℂ F (r.n : ℂ) ^ 2 * (1 - ((k ^ 2) ^ 2)⁻¹)) < v (p - x) * v x := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hn).trans_lt h2
  have h4 : v (2 * algebraMap ℂ F (r.n : ℂ) * Y / k ^ 2) < v (p - x) * v x := by
    rwa [mul_div_assoc, map_mul, hv.two_n m.nn, one_mul]
  have hd := h.log_eq hv m.nk hk (pole_ne hx) (ord_ne_of_pole hx)
  rw [m.log_k, m.tilt] at hd
  exact (v.map_add_lt (v.map_add_lt h1 h3) h4).ne hd

end QS.PressurePlace
