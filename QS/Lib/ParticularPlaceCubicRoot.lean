module

public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Rational-root argument for the second indicial equation. -/

public section

namespace QS.PressurePlace

theorem cubic_integer {z : ℚ} (a b c : ℤ)
    (he : z ^ 3 = a * z ^ 2 + b * z + c) : ∃ k : ℤ, z = k := by
  have hd : (z.den : ℤ) ∣ z.num ^ 3 := by
    refine ⟨a * z.num ^ 2 + b * z.num * z.den + c * z.den ^ 2, ?_⟩
    have hn : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [← z.num_div_den] at he
    field_simp at he
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination he
  have h : z.den ∣ z.num.natAbs ^ 3 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hd' : z.den = 1 := Nat.eq_one_of_dvd_coprimes (z.reduced.pow_left 3) h dvd_rfl
  exact ⟨z.num, by simpa [hd'] using z.num_div_den.symm⟩

theorem indicial_cubic {d : ℚ} (h0 : 0 < d) (h6 : d < 6)
    (he : 3 * d ^ 3 - 46 * d ^ 2 + 200 * d - 144 = 0) : False := by
  obtain ⟨k, hk⟩ := cubic_integer (z := 3 * d) 46 (-600) 1296
    (by norm_num; linear_combination 9 * he)
  have h1 : 0 < k := by exact_mod_cast (show (0 : ℚ) < k by linarith)
  have h2 : k < 18 := by exact_mod_cast (show (k : ℚ) < 18 by linarith)
  have hh : k ^ 3 - 46 * k ^ 2 + 600 * k - 1296 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hk]
    linear_combination 9 * he
  interval_cases k <;> norm_num at hh

end QS.PressurePlace
