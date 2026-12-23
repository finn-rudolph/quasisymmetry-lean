module

public import QS.Lib.ParticularPlaceSpinValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open Rows Cert Formula

variable {u : ℕ → ℂ} {X L Z : ℂ}

theorem high_value (hn : u 2 ≠ 0) (hr : X ^ 2 + u 2 ^ 2 + 2 * u 2 * Z = 0)
    (q : eval (amplitudes u 1 X (X + L) Z 0 (L * 2)) (top (spinW 2) flat 4 0 rowQ) = 0)
    (c : eval (amplitudes u 1 X (X + L) Z 0 (L * 2)) (top (spinW 2) flat 6 0 rowC) = 0)
    (m : eval (amplitudes u 1 X (X + L) Z 0 (L * 2)) (top (spinW 2) flat 6 0 rowM) = 0) :
    Z = 0 := by
  by_contra hz
  have hq := check_ok high_q (args u 1 2 X L Z)
  have hc := check_ok high_c (args u 1 2 X L Z)
  have hm := check_ok high_m (args u 1 2 X L Z)
  have he := spin_match (u := u) (X := X) (L := L) (Z := Z) (b := Formula.c 2)
    (D := 2) 2 (by norm_num [val])
  rw [he, q] at hq
  rw [he, c] at hc
  rw [he, m] at hm
  norm_num only [highSpin, highTerm, power, val, args] at hq hc hm
  apply no_high (L := L) hn hr
  · have ht := (mul_eq_zero.mp hq.symm).resolve_left (by simp [hz])
    linear_combination ht
  · have ht := (mul_eq_zero.mp hc.symm).resolve_left (by simp [hz])
    linear_combination ht
  · have ht := (mul_eq_zero.mp hm.symm).resolve_left (by simp [hz])
    linear_combination ht

theorem open_value (hn : u 2 ≠ 0) (hx : X ^ 2 + u 2 ^ 2 = 0) (d : ℚ) (hd : 1 < d)
    (q : eval (amplitudes u 1 X (X + L) 1 0 (L * d)) (top (spinW 1) spinZ 2 2 rowQ) = 0)
    (c : eval (amplitudes u 1 X (X + L) 1 0 (L * d)) (top (spinW 1) spinZ 3 3 rowC) = 0) :
    False := by
  have hq := check_ok open_q (args u 1 d X L 1)
  have hc := check_ok open_c (args u 1 d X L 1)
  have he := spin_match (u := u) (X := X) (L := L) (Z := 1) (b := x 19) (D := d) d rfl
  rw [he, q] at hq
  rw [he, c] at hc
  norm_num only [highSpin, openSpin, power, val, args] at hq hc
  apply no_open (L := L) hn hx d hd rfl
  · linear_combination hq / 2
  · linear_combination hc / 12

end QS.PressurePlace.Face
