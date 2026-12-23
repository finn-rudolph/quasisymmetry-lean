module

public import QS.Lib.ParticularPlaceDropC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace.Face

open Cert Formula

variable {u : ℕ → ℂ} {J S Z B D : ℂ} {b d : ℚ}

theorem drop_match {a : Formula}
    (ha : a.val (putSign J (amplitudes u 1 S 1 Z B D)) = D) :
    (fun i => (dropModel a i).val (putSign J (amplitudes u 1 S 1 Z B D))) =
      putSign J (amplitudes u 1 S 1 Z B D) := by
  funext i
  match i with
  | 0 | 1 => norm_num [dropModel, unitK, val, putSign, amplitudes]
  | 2 | 3 | 4 | 12 | _ + 19 => rfl
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 =>
    norm_num [dropModel, unitK, nominal, jetF_val, ha, val, putSign, amplitudes, rise]

theorem drop_zero (hj : J ^ 2 = -1) (hb : b < -2)
    (hc : eval (putSign J (amplitudes u 1 S 1 Z b (-b)))
      (top (smallW (-2)) fallW 6 3 moveC) = 0) : Z = 0 := by
  have he := check_ok drop_c_check (putSign J (amplitudes u 1 S 1 Z b (-b)))
  rw [drop_match (by norm_num [val, putSign, amplitudes, rise]), hc] at he
  have h1 : (b : ℂ) ≠ 0 := by exact_mod_cast (by linarith : b ≠ 0)
  have h2 : (b : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : b + 2 ≠ 0)
  by_contra hz
  norm_num [zeroSpeedC, power, val, putSign, amplitudes, rise, sign_ne hj, h1, h2, hz] at he

theorem drop_middle (hb : b < -2) (hd : 0 < d) (hd' : d < 2)
    (hq : eval (putSign J (amplitudes u 1 S 1 (1 / 2) b (d - b)))
      (top3 (smallW (-2)) normW fallW 4 (-1) 2 moveQ) = 0) : False := by
  have he := check_ok drop_q_check (putSign J (amplitudes u 1 S 1 (1 / 2) b (d - b)))
  rw [drop_match (by norm_num [val, putSign, amplitudes, rise]; ring), hq] at he
  norm_num only [dropQ, val, putSign, amplitudes, rise, ↓reduceIte] at he
  have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (b : ℂ) + d - 2 ≠ 0 := by exact_mod_cast (by linarith : b + d - 2 ≠ 0)
  apply mul_ne_zero h1 h2
  linear_combination -he / 4

theorem drop_end (hj : J ^ 2 = -1) (hb : b < -2)
    (hq : eval (putSign J (amplitudes u 1 S 1 Z b (2 - b)))
      (top (smallW (-4)) fallW 2 2 moveQ) = 0)
    (hc : eval (putSign J (amplitudes u 1 S 1 Z b (2 - b)))
      (top (smallW (-4)) fallW 4 3 moveC) = 0) : False := by
  have he := check_ok drop_q_end_check (putSign J (amplitudes u 1 S 1 Z b (2 - b)))
  have hf := check_ok drop_c_end_check (putSign J (amplitudes u 1 S 1 Z b (2 - b)))
  have hm := drop_match (u := u) (J := J) (B := b) (S := S) (Z := Z) (D := 2 - b)
    (a := offset 2) (by norm_num [offset, val, putSign, amplitudes, rise]; ring)
  rw [hm, hq] at he
  rw [hm, hc] at hf
  norm_num only [endSpeedQ, endSpeedC, power, val, putSign, amplitudes, rise, ↓reduceIte] at he hf
  have h1 : (b : ℂ) ≠ 0 := by exact_mod_cast (by linarith : b ≠ 0)
  have h2 : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : b + 1 ≠ 0)
  have h3 : (b : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : b + 2 ≠ 0)
  have hz : Z = -1 / 8 := by
    apply mul_left_cancel₀ h1
    linear_combination -he / 16
  rw [hz] at hf
  apply mul_ne_zero (sign_ne hj) (mul_ne_zero (mul_ne_zero h1 h2) h3)
  linear_combination hf / 12

end QS.PressurePlace.Face
