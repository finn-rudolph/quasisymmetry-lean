module

public import QS.Lib.ParticularPlaceNull
public import QS.Lib.ParticularPlaceScaledMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Recover two corrections of x from Riccati at a fast pole. The
only speed input is regularity of t(L−t), with t=yk and y²=−1/4. -/

@[expose] public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t L N A z W K b : F}

theorem lower_power {f : F} (ht : 1 < v t) (he : v (t * f) ≤ 1) : v f < 1 := by
  rw [map_mul] at he
  by_contra! hh
  exact (ht.trans_le (le_mul_of_one_le_right zero_le hh)).not_ge he

structure Frame (h : Curve F k) (v : Valuation F ℤᵐ⁰) (t L N A x : F) : Prop where
  place : IsPlace v
  pole : 1 < v t
  speed : h.diff t = t * L
  rate : v L = v t
  error : v (t * (L - t)) ≤ 1
  constA : h.diff A = 0
  constN : h.diff N = 0
  bounded : v A ≤ 1
  unit : v N = 1
  root : 2 * A ^ 2 = -N
  tilt : v (x - A) < 1
  rest : v (t ^ 2 * (2 * h.diff x - 2 * (x ^ 2 - A ^ 2) - N)) ≤ 1

namespace Frame

variable (l : Frame h v t L N A x)
include l

theorem down {f : F} (hf : v f < 1) {u : F} (hd : v (u * h.diff f) ≤ 1) :
    v (t * u * f) ≤ 1 := by
  by_cases hf' : f = 0
  · simp [hf']
  have hn := pole_ne l.pole
  rw [map_mul, h.log_eq l.place hn ((ord_neg hn).mpr l.pole).ne hf' ((ord_pos hf').mpr hf).ne',
    l.speed, mul_div_cancel_left₀ _ hn, l.rate, ← mul_assoc, mul_comm (v u)] at hd
  rwa [map_mul, map_mul]

theorem first : v (t * (x - A)) ≤ 1 := by
  have hb : v x ≤ 1 := by simpa using v.map_add_le l.tilt.le l.bounded
  have hr := lower_power l.pole (by simpa only [sq, mul_assoc] using l.rest :
    v (t * (t * (2 * h.diff x - 2 * (x ^ 2 - A ^ 2) - N))) ≤ 1)
  have he := (lower_power l.pole hr.le).le
  have hd := v.map_add_le (v.map_add_le he l.unit.le)
    (reg_mul (l.place.num 2) (v.map_sub_le (reg_pow hb 2) (reg_pow l.bounded 2)))
  rw [sub_add_cancel, sub_add_cancel, map_mul, show v 2 = 1 by
    simpa only [map_ofNat] using l.place.const_eq (show (2 : ℂ) ≠ 0 by norm_num), one_mul] at hd
  simpa only [mul_one] using l.down l.tilt (u := 1) (by
    rw [one_mul, h.diff_sub, l.constA, sub_zero]; exact hd)

theorem inv_rate : h.diff t⁻¹ = -L * t⁻¹ := by
  rw [h.diff_inv _ (pole_ne l.pole), l.speed, mul_div_cancel_left₀ _ (pole_ne l.pole)]

theorem second : v (t ^ 2 * (2 * (x - A) + N * t⁻¹)) ≤ 1 := by
  have hv := l.place
  have ht := l.pole
  have hx : v x ≤ 1 := by simpa using v.map_add_le l.tilt.le l.bounded
  have hs : v (2 * (x - A) + N * t⁻¹) < 1 :=
    v.map_add_lt (mul_small (hv.num 2) l.tilt) (mul_small l.unit.le (limit_zero.mp (limit_inv_pole ht)))
  rw [sq]
  apply l.down hs
  have h₂ : h.diff 2 = 0 := by simpa only [map_ofNat] using h.diff_const 2
  rw [h.diff_add, h.diff_mul, h.diff_mul, h₂, l.constN, h.diff_sub, l.constA, l.inv_rate]
  have hr := lower_power ht (by simpa only [sq, mul_assoc] using l.rest :
    v (t * (t * (2 * h.diff x - 2 * (x ^ 2 - A ^ 2) - N))) ≤ 1)
  have ha := v.map_sub_le (v.map_add_le hr.le
    (reg_mul (hv.num 2) (reg_mul l.first (v.map_add_le hx l.bounded))))
    (reg_mul l.unit.le (lower_power ht l.error).le)
  convert ha using 2
  have hn := pole_ne ht
  field_simp
  ring

theorem third :
    v (t ^ 3 * (2 * (x - A) + N * t⁻¹ - A * N * (t⁻¹) ^ 2)) ≤ 1 := by
  have hv := l.place
  have ht := l.pole
  have hu := limit_zero.mp (limit_inv_pole ht)
  have hs : v (2 * (x - A) + N * t⁻¹ - A * N * (t⁻¹) ^ 2) < 1 :=
    v.map_sub_lt (v.map_add_lt (mul_small (hv.num 2) l.tilt)
      (mul_small l.unit.le hu)) (mul_small (reg_mul l.bounded l.unit.le) (sq_zero hu))
  rw [show t ^ 3 = t * t ^ 2 by ring]
  apply l.down hs
  have h₂ : h.diff 2 = 0 := by simpa only [map_ofNat] using h.diff_const 2
  simp only [h.diff_add, h.diff_mul, h.diff_sub, h.diff_sq, h₂, l.constA, l.constN, l.inv_rate]
  have he := reg_mul (hv.num 2) l.bounded
  have ha := v.map_add_le (v.map_sub_le (v.map_add_le
    (v.map_add_le l.rest (reg_mul he l.second)) (reg_mul (hv.num 2) (reg_pow l.first 2)))
      (reg_mul l.unit.le l.error))
    (reg_mul (reg_mul he l.unit.le) (lower_power ht l.error).le)
  convert ha using 2
  have hn := pole_ne ht
  field_simp
  ring

end Frame

end QS.PressurePlace.Fast
