module

public import QS.Lib.ParticularPlaceLinearShift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open Formula Cert Rows Pole

theorem line_profile {a : ℂ} {u : ℕ → ℂ}
    (ha : a ≠ 0) (hn : u 2 * u 3 = 1) (hb : u 26 = 0)
    (hg : a ^ 2 = -1 / 9 ∨ a ^ 2 = 5 / 583)
    (hd : 2 - 4 * u 25 + 2 * u 27 - u 37 = 8 + 80 * a ^ 2)
    (hm : eval (amplitudes u 1 a (2 * a) 0 a a) lineM = 0) :
    TiltProfile (u 27 - u 25) (2 - 4 * u 25 + 2 * u 27 - u 37)
      (u 32 / u 2) (u 28 - u 30) (a ^ 2) := by
  have em := checked_ok line_const_check (args u 1 Complex.I a 0 0) (by simp [args]) hn Complex.I_sq
  rw [line_match (t := 0) (d := a) (by simp [zeroF, val]) rfl, hm, lineConst, val] at em
  have e := (mul_eq_zero.mp em.symm).resolve_left (by norm_num [val, args, power, ha])
  have hd' : (add sideD (add (c (-8)) (mul (c (-80)) (power (x 4) 2)))).val
      (args u 1 Complex.I a 0 0) = 0 := by
    norm_num only [sideD, highParam, val, val_power, args]
    linear_combination hd
  rw [val, val, hd', mul_zero, zero_add, val] at e
  have h := (mul_eq_zero.mp e).resolve_left (by norm_num [val])
  norm_num only [linePart, lineE, val, val_power, tri, args] at h
  have hi : u 3 = (u 2)⁻¹ := eq_inv_of_mul_eq_one_right hn
  change 3144 * (a ^ 2) ^ 2 + (476 * a ^ 2 + 17) +
      (12 * (u 27 + -1 * u 25) ^ 2 + -18 * (u 27 + -1 * u 25)) +
      (-240 * (a ^ 2 * (u 27 + -1 * u 25)) + -6 * u 26 ^ 2) +
      (2 * (u 32 * u 3) + (-6 * u 28 + 6 * u 30)) = 0 at h
  rw [hi, hb] at h
  refine ⟨hd, ?_⟩
  rw [div_eq_mul_inv (u 32)]
  rcases hg with hg | hg <;> rw [hg] at h
  · exact .inl ⟨hg, by linear_combination -h / 6⟩
  exact .inr ⟨hg, by linear_combination -h / 6⟩

end QS.PressurePlace.Face
