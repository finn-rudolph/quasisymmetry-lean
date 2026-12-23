module

public import QS.Lib.ParticularPlaceFastZ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Remove the principal parts at infinity. -/

public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t L N A z W K b : F}

namespace Frame

variable (l : Frame h v t L N A x)
include l

theorem z_square (hk : K = -4 * t ^ 2) :
    v (coord K N x ^ 2 - 2 * N * K) ≤ 1 := by
  have he := l.slope hk
  have hv := l.place
  have ha := v.map_add_le (reg_pow (lower_power l.pole he).le 2)
    (reg_mul (reg_mul (hv.num 8) l.bounded) he)
  convert ha using 2
  rw [hk]
  linear_combination 8 * t ^ 2 * l.root

theorem remainder (hb : v b ≤ 1) (hw : W = L + (1 - b) * x) :
    v (W - t) ≤ 1 ∧ v (t * (W - t - (1 - b) * A)) ≤ 1 := by
  have hb' := v.map_sub_le (show v 1 ≤ 1 by simp) hb
  have hx : v x ≤ 1 := by simpa using v.map_add_le l.tilt.le l.bounded
  constructor
  · rw [hw, add_sub_right_comm]
    exact v.map_add_le (lower_power l.pole l.error).le (reg_mul hb' hx)
  · convert v.map_add_le l.error (reg_mul hb' l.first) using 2
    rw [hw]
    ring

theorem w_square (hk : K = -4 * t ^ 2) (hb : v b ≤ 1) (hw : W = L + (1 - b) * x) :
    v (4 * W ^ 2 + K - 2 * (1 - b) * coord K N x) ≤ 1 := by
  obtain ⟨hr, hr'⟩ := l.remainder hb hw
  have hb' := v.map_sub_le (show v 1 ≤ 1 by simp) hb
  have hv := l.place
  have hz := (lower_power l.pole (l.slope hk)).le
  convert v.map_sub_le (v.map_add_le (reg_mul (hv.num 4) (reg_pow hr 2))
    (reg_mul (hv.num 8) hr')) (reg_mul (reg_mul (hv.num 2) hb') hz) using 2
  rw [hk]
  ring

theorem mixed (hk : K = -4 * t ^ 2) (hb : v b ≤ 1) (hw : W = L + (1 - b) * x) :
    v (K * x - (2 * b * N - coord K N x) * W) ≤ 1 := by
  obtain ⟨hr, hr'⟩ := l.remainder hb hw
  have hv := l.place
  have hs := l.slope hk
  have hz := (lower_power l.pole hs).le
  have ht := v.map_add_le hs (reg_mul hz hr)
  have ha := v.map_sub_le (v.map_add_le (v.map_sub_le (reg_mul (reg_mul (hv.num 4)
    l.bounded) hr') (reg_mul (hv.num 2) l.second)) ht)
    (reg_mul (reg_mul (reg_mul (hv.num 2) hb) l.unit.le) hr)
  convert ha using 2
  have hn := pole_ne l.pole
  rw [hk]
  field_simp
  linear_combination 2 * (1 - b) * t * l.root

end Frame

end QS.PressurePlace.Fast
