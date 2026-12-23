module

public import QS.Lib.ParticularPlaceLinearValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

theorem mid_sign {c : ℚ} (hc : 0 < c) (hd : c < 1) {g : ℂ}
    (hg : g = -4 / 9 ∨ g = 20 / 583)
    (hf : g * (2 * (c : ℂ) ^ 3 + 21 * (c : ℂ) ^ 2 + 42 * (c : ℂ) - 49) +
        (c : ℂ) ^ 2 - 2 * (c : ℂ) - 28 = 0) : False := by
  rcases hg with rfl | rfl
  · have he : 8 * (c : ℂ) ^ 3 + 75 * (c : ℂ) ^ 2 + 186 * (c : ℂ) + 56 = 0 := by
      linear_combination -9 * hf
    have ht : 8 * c ^ 3 + 75 * c ^ 2 + 186 * c + 56 ≠ 0 := ne_of_gt (by positivity)
    exact ht (by exact_mod_cast he)
  have he : 40 * (c : ℂ) ^ 3 + 1003 * (c : ℂ) ^ 2 - 326 * (c : ℂ) - 17304 = 0 := by
    linear_combination 583 * hf
  have ht : 40 * c ^ 3 + 1003 * c ^ 2 - 326 * c - 17304 ≠ 0 := by
    have h2 : c ^ 2 < 1 := pow_lt_one₀ hc.le hd (by decide)
    have h3 : c ^ 3 < 1 := pow_lt_one₀ hc.le hd (by decide)
    linarith
  exact ht (by exact_mod_cast he)

theorem mid_value {u : ℕ → ℂ} {c : ℚ} {a : ℂ} (hc : 0 < c) (hd : c < 1)
    (ha : a ≠ 0) (hn : u 2 * u 3 = 1) (hg : a ^ 2 = -1 / 9 ∨ a ^ 2 = 5 / 583)
    (hq : eval (amplitudes u 1 a (2 * a) 0 a a) (top jumpW flat 4 0 rowQ) = 0)
    (hm : eval (amplitudes u 1 a (2 * a) 1 a (a * (c : ℂ))) (top jumpW middleW 5 4 rowC) = 0) :
    False := by
  have eq := checked_ok line_Q_test (args u 1 Complex.I a 0 0) (by simp [args]) hn Complex.I_sq
  have em := checked_ok mid_test (args u 1 Complex.I a c 0) (by simp [args]) hn Complex.I_sq
  rw [lineVal, line_match (t := 0) (d := a) rfl rfl, hq, val] at eq
  rw [midVal, line_match (t := 1) (d := a * (c : ℂ)) (by norm_num [val]) rfl, hm, midC, val] at em
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, args, power, ha])
  have f := (mul_eq_zero.mp em.symm).resolve_left (by norm_num [val, args, power, ha])
  norm_num only [lineQ, lineG, sideD, highParam, val, val_power, tri, args] at e f
  apply mid_sign hc hd (g := 4 * a ^ 2)
  · rcases hg with hg | hg
    · left; linear_combination 4 * hg
    right; linear_combination 4 * hg
  linear_combination f + 3 * e

end QS.PressurePlace.Face
