module

public import QS.Lib.ParticularPlaceSpinTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The spin grows at most linearly if both tilt and speed are
bounded. At the same time recover the sign of the tilt. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {X L Z : ℂ}

open Face Rows Cert

theorem Motion.quadratic_res (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : 1 < v k) (hl : v (p - x) ≤ 1) (hx : HasLimit v x X) :
    ∃ Z : ℂ, HasLimit v (Y / k ^ 2) Z ∧ X ^ 2 + n ^ 2 + 2 * n * Z = 0 := by
  have h1 := m.small_deriv hv hk hl (hx.reg hv)
  have h2 := small_of_reg_div_pole (reg_pow (hv.const_le n) 2) (sq_pole (sq_pole hk))
  have hn := mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) m.nn
  have he := ((limit_zero.mpr (v.map_add_lt h1 h2)).sub
    ((hx.pow hv 2).add ((limit_const v n).pow hv 2))).div (limit_const v (2 * n)) hv hn
  have hk0 := m.nk
  have hn0 := (map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr m.nn
  rw [m.tilt, map_mul, map_ofNat, show (x ^ 2 + algebraMap ℂ F n ^ 2 * (1 - ((k ^ 2) ^ 2)⁻¹) +
    2 * algebraMap ℂ F n * Y / k ^ 2 + algebraMap ℂ F n ^ 2 / (k ^ 2) ^ 2 -
    (x ^ 2 + algebraMap ℂ F n ^ 2)) / (2 * algebraMap ℂ F n) = Y / k ^ 2 by field_simp; ring] at he
  exact ⟨_, he, by rw [mul_div_cancel₀ _ hn]; ring⟩

theorem Motion.quadratic_bound (m : Motion h (u 2) x p Y)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hv : IsPlace v) (hk : 1 < v k)
    (hx : HasLimit v x X) (hl : HasLimit v (p - x) L) :
    v (Y / k ^ 2) < 1 ∧ X ^ 2 + u 2 ^ 2 = 0 := by
  obtain ⟨Z, hZ, hr⟩ := m.quadratic_res hv hk (hl.reg hv) hx
  have hd : HasLimit v (h.diff (k ^ 2) / k ^ 2) (L * 2) := by
    rw [m.speed_sq, mul_right_comm (2 : F), mul_div_cancel_right₀ _ (pow_ne_zero _ m.nk),
      mul_comm L]
    exact (limit_num v 2).mul hl hv
  have hp := hx.add hl
  rw [add_sub_cancel] at hp
  have l := m.spin_chart u hv hk (hl.reg hv) hx hp (y := 2) (z := 0)
    (inv_ne_zero m.nk) (limit_zero.mp (limit_inv_pole hk)) (pow_ne_zero _ m.nk)
    (by simp) hd hZ
  rw [← flat_eq] at l
  have hz := high_value m.nn hr (l.vanish high_q_bound hq) (l.vanish high_c_bound hc)
    (l.vanish high_m_bound hm)
  rw [hz, mul_zero, add_zero] at hr
  exact ⟨limit_zero.mp (hz ▸ hZ), hr⟩

theorem Motion.spin_bound (m : Motion h (u 2) x p Y)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hv : IsPlace v) (hk : 1 < v k)
    (hx : HasLimit v x X) (hl : HasLimit v (p - x) L) :
    v Y ≤ v k ∧ X ^ 2 + u 2 ^ 2 = 0 := by
  obtain ⟨hr, he⟩ := m.quadratic_bound hq hc hm hv hk hx hl
  refine ⟨le_of_not_gt fun hy => ?_, he⟩
  have hY := pole_ne (hk.trans hy)
  have hk' := m.nk
  have hs : v (k / Y) < 1 := by rw [map_div₀]; exact (div_lt_one₀ (zero_lt_one.trans (hk.trans hy))).mpr hy
  have hp := hx.add hl
  rw [add_sub_cancel] at hp
  have l := m.spin_chart u hv hk (hl.reg hv) hx hp (y := 1) (z := 1) (div_ne_zero hk' hY)
    hs hY (by rw [zpow_one, zpow_one]; field_simp) (m.log_factor hv hk hl hY)
    (T := 1) (by rw [div_self hY]; simpa using limit_const v 1)
  have hd : v (k⁻¹ ^ (1 : ℤ) / (k / Y)) < 1 := by
    rw [zpow_one, show k⁻¹ / (k / Y) = Y / k ^ 2 by field_simp]
    exact hr
  let d := ord v Y / ord v k
  have hd' : 1 < d := by
    unfold d
    rw [lt_div_iff_of_neg ((ord_neg hk').mpr hk), one_mul]
    exact (ord_lt hY hk').mpr hy
  apply open_value (u := u) (L := L) m.nn he d hd'
  · simpa only [d, Rat.cast_div, spinW, spinZ] using l.interval hd open_q_bound hq
  · simpa only [d, Rat.cast_div, spinW, spinZ] using l.interval hd open_c_bound hc

end QS.PressurePlace
