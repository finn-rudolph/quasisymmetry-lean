module

public import QS.Lib.ParticularPlaceZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Stronger bounds in a signed chart, without using row expansions. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}

theorem Motion.shift_reg (m : Motion h n x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hj : J ^ 2 = -1) (hx : HasLimit v (k ^ 2 * x) (J * n))
    (hl : v (k ^ 2 * (p - x)) = 1) (hq : v (p - algebraMap ℂ F J * Y) ≤ 1) :
    v (x - algebraMap ℂ F (J * n) / k ^ 2) ≤ 1 ∧ v (p - algebraMap ℂ F J * Y) < 1 := by
  let S := x - algebraMap ℂ F (J * n) / k ^ 2
  let q := p - algebraMap ℂ F J * Y
  let C := 2 * algebraMap ℂ F (J * n)
  let R := k ^ 2 * (algebraMap ℂ F n) ^ 2
  have he : k ^ 2 * h.diff S = k ^ 2 * S ^ 2 + R + C * q := by
    unfold S
    rw [m.signed hj, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 m.nk), mul_add]
  have hs : v (k ^ 2 * S) < 1 := by
    unfold S
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ m.nk)]
    exact hx
  have hc : v C = 1 := ((limit_two v).mul (limit_const v (J * n)) hv).unit hv
    (mul_ne_zero two_ne_zero (mul_ne_zero (sign_ne hj) m.nn))
  have hr : v R < 1 := by
    unfold R
    rw [mul_comm]
    exact mul_small (reg_pow (hv.const_le _) 2) (sq_zero hk)
  have ho := ((ord_pos m.nk).mpr hk).ne'
  rw [map_mul] at hl
  have hb : v S ≤ 1 := by
    by_contra! ht
    have hd := h.log_eq hv m.nk ho (pole_ne ht) (ord_ne_of_pole ht)
    rw [m.log_k] at hd
    have hsq : v (k ^ 2 * S ^ 2) < v S := by
      rw [sq S, ← mul_assoc, map_mul]
      exact mul_lt_of_lt_one_left (zero_lt_one.trans ht) hs
    have hright := v.map_add_lt (v.map_add_lt hsq (hr.trans ht))
      ((reg_mul hc.le hq).trans_lt ht)
    rw [← he, map_mul, hd, ← mul_assoc, hl, one_mul] at hright
    exact lt_irrefl _ hright
  refine ⟨hb, ?_⟩
  have hd := h.log_lt_of_reg hv m.nk ho hb
  rw [m.log_k] at hd
  have hd' : v (k ^ 2 * h.diff S) < 1 := by
    rw [map_mul]
    exact (mul_lt_mul_of_pos_left hd (pos_iff_ne_zero.mpr
      (v.ne_zero_iff.mpr (pow_ne_zero _ m.nk)))).trans_eq hl
  have hsq : v (k ^ 2 * S ^ 2) < 1 := by
    rw [mul_comm]
    exact mul_small (reg_pow hb 2) (sq_zero hk)
  have hl' := v.map_sub_lt hd' (v.map_add_lt hsq hr)
  rw [he, add_sub_cancel_left, map_mul, hc, one_mul] at hl'
  exact hl'

end QS.PressurePlace
