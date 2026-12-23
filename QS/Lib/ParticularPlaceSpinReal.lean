module

public import QS.Lib.ParticularPlaceSpinShift
public import QS.Lib.ParticularPlaceSelect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open Face Cert Rows Formula

theorem spin_real {E B D : ℝ} {J g : ℂ} (hj : J ^ 2 = -1)
    (he : (E : ℂ) = 1 / 2 + -1 + J * B + (1 + 4 * -1) * g)
    (hd : ((D : ℂ) - 3 * J * B + 9 * g) * (2 * g - 1) + g = 0) :
    B = 0 ∧ ∃ w : ℝ, g = w := by
  let a : ℝ := D - 3 * E - 1
  have ha : (a : ℂ) * (2 * g - 1) = -1 / 2 := by
    unfold a
    push_cast
    linear_combination hd - 3 * (2 * g - 1) * he
  have hn : (a : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha
    norm_num at ha
  let w : ℝ := (1 - 1 / (2 * a)) / 2
  have hw : g = w := by
    unfold w; push_cast
    field_simp
    linear_combination 2 * ha
  refine ⟨?_, w, hw⟩
  apply (real_sign (a := E) (c := -1 / 2 - 3 * w) (b := B) hj ?_).1
  rw [hw] at he
  push_cast
  linear_combination he

theorem spin_shift {u : ℕ → ℂ} {J r E t : ℂ} (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hu : u 27 = u 25 + E) (hb : u 26 = 0)
    (hm : eval (spinning u J r t 1) (top (spinW 1) flat 2 0 rowM) = 0) :
    (r = -1 → E = -1 / 2 - 3 * t ^ 2 →
      shiftCoef u J = (58 * (t ^ 2) ^ 2 + 8 * t ^ 2 + 1) / 6) ∧
    (r = -2 / 3 → t ^ 2 = -1 → E = 3 / 2 → shiftCoef u J = 7 / 2) := by
  have he := checked_ok spin_shift_check (args u 1 J r E t) (by simp [args]) hn hj
  have hv : (fun i => (realSpin i).val (args u 1 J r E t)) = spinning u J r t 1 := by
    have h1 : u 27 = u 25 + E + J * u 26 := by rw [hb, mul_zero, add_zero, hu]
    rw [← linear_match h1]
    funext i
    by_cases h26 : i = 26
    · subst i; norm_num [realSpin, zeroF, linearSpin, spinLow, unitK, nominal, val, args, hb]
    by_cases h27 : i = 27
    · subst i; norm_num [realSpin, linearSpin, spinLow, val, args, hb]
    simp [realSpin, h26, h27]
  rw [hv, hm, mSpin, val] at he
  have hn' := left_ne_zero_of_mul_eq_one hn
  have hf := (mul_eq_zero.mp he.symm).resolve_left (by norm_num [power, val, args, hn'])
  norm_num only [mixTerm, evenTerm, val, val_power, args] at hf
  unfold shiftCoef
  constructor
  · rintro rfl rfl
    linear_combination hf / 144
  · rintro rfl h2 rfl
    rw [h2] at hf
    linear_combination hf / 144

end QS.PressurePlace
