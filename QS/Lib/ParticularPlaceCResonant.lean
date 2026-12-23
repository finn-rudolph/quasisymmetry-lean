module

public import QS.Lib.ParticularPlaceCTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The resonance tests at finite curvature. The scale factors for the
interior test are 1/Y and Y/x. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}

open Face Rows

variable {c : ℕ → ℂ} {K T : ℂ}

theorem CIdentity.equal (hc : CIdentity h c x p Y)
    (l : Scale h v x⁻¹) (hk : v k = 1) (hx : 1 < v x)
    (hp : HasLimit v (x⁻¹ * p) 1) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1)
    (hy : HasLimit v (x⁻¹ * Y) T) : T * (T ^ 2 + 1) = 0 := by
  obtain ⟨K, hk0, hK⟩ := residue_unit h l.place hk
  have hu := l.finite_chart (c := c) (y := 1) (T := T) (b := 1) hx hk0 hK hp
    (by simpa using hy) hd (by simpa using h.log_inv (pole_ne hx) hd)
  have he := hu.vanish c_bound_equal hc
  rw [equal_value] at he
  linear_combination -he / 216

theorem CIdentity.fractional (hc : CIdentity h c x p Y)
    (l : Scale h v x⁻¹) (hk : v k = 1) (hx : 1 < v x)
    (hp : HasLimit v (x⁻¹ * p) 1) (hd : HasLimit v (x⁻¹ * (h.diff x / x)) 1)
    (hy : 1 < v Y) (hs : v Y < v x) :
    let q := ord v Y / ord v x
    (2 * q + 7) * (q ^ 2 + 5 * q - 4) = 0 := by
  obtain ⟨K, hk0, hK⟩ := residue_unit h l.place hk
  let q := ord v Y / ord v x
  have hl := l.log (pole_ne hx) (ord_ne_of_pole hx) hd (pole_ne hy)
  rw [one_mul] at hl
  have ht0 := limit_zero.mp (limit_inv_pole hy)
  have hs0 : v (Y / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hx)]
    exact hs
  have he : Y⁻¹ * (Y / x) = x⁻¹ := by
    rw [← mul_div_assoc, inv_mul_cancel₀ (pole_ne hy), one_div]
  have hu : Chart v Y⁻¹ (Y / x) (weight 0 1 1) (weight 0 1 0) (jet h x p Y c)
      (amplitudes c K 1 1 1 1 q) := by
    apply chart c (inv_ne_zero (pole_ne hy)) (div_ne_zero (pole_ne hy) (pole_ne hx)) ht0 hs0
    all_goals try simp only [zpow_zero, zpow_one, mul_one, one_mul, he]
    · exact l
    · exact h.log_inv (pole_ne hx) hd
    · unfold q
      rw [Rat.cast_div]
      exact h.log_inv (pole_ne hy) hl
    · exact hk0
    · exact hK
    · exact limit_inv_mul v (pole_ne hx)
    · exact hp
    · exact limit_inv_mul v (pole_ne hy)
  have hq := hu.vanish c_bound_frac hc
  rw [frac_value] at hq
  have hq' : (2 * (q : ℂ) + 7) * ((q : ℂ) ^ 2 + 5 * q - 4) = 0 := by
    linear_combination -hq / 12
  change (2 * q + 7) * (q ^ 2 + 5 * q - 4) = 0
  exact_mod_cast hq'

end QS.PressurePlace
