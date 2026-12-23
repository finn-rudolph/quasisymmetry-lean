module

public import QS.Lib.ParticularPlaceSpeedLast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A pole of speed with bounded tilt cannot have order strictly
between zero and one. At order one, the speed amplitude squares to
−1/4 and Y/k vanishes. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ} {Z S : ℂ}

open Face Rows Cert

theorem Motion.no_sublinear (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : 1 < v k) (hx : v x ≤ 1)
    (hl : 1 < v (p - x)) (hl' : v (p - x) < v k) (hy : HasLimit v (Y / k) Z)
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y) : False := by
  let b := ord v (p - x) / ord v k
  have hb : 0 < b := div_pos_of_neg_of_neg ((ord_neg (pole_ne hl)).mpr hl) ((ord_neg m.nk).mpr hk)
  have ht := limit_zero.mp (limit_inv_pole hk)
  have hs := limit_zero.mp (limit_inv_pole hl)
  have l := m.speed_chart hv (ord_ne_of_pole hk) hl (hx.trans_lt hl) ((sq_zero ht).trans hl)
  have hh := h.log_inv m.nk l.vel
  have hu : Chart v k⁻¹ (p - x)⁻¹ belowW belowV (jet h x p Y u)
      (amplitudes u 1 0 1 Z b 1) := by
    apply chart u (inv_ne_zero m.nk) (inv_ne_zero (pole_ne hl)) ht hs <;>
      try simp only [zpow_zero, zpow_one, one_mul, mul_one]
    · exact l.scale
    · exact l.log
    · exact hh
    · exact limit_inv_mul v m.nk
    · exact one_ne_zero
    · exact l.tilt
    · exact l.rate
    · rwa [← div_eq_inv_mul]
  have hd : v (k⁻¹ ^ (1 : ℤ) / (p - x)⁻¹) < 1 := by
    rw [zpow_one, div_inv_eq_mul, ← div_eq_inv_mul, map_div₀, div_lt_one₀ (zero_lt_one.trans hk)]
    exact hl'
  exact below_false (by exact_mod_cast hb.ne') (hu.interval hd below_q_bound hq)
    (hu.interval hd below_c_bound hc) (by exact_mod_cast (by linarith : 3 * b + 9 ≠ 0))

theorem Motion.linear_speed (m : Motion h (r.n : ℂ) x p Y)
    (hv : IsPlace v) (hk : 1 < v k) (hx : v x ≤ 1)
    (hl : HasLimit v ((p - x) / k) S) (hs : S ≠ 0) (hy : HasLimit v (Y / k) Z)
    (hq : QIdentity h r x p Y) (hc : CIdentity h u x p Y) :
    Z = 0 ∧ S ^ 2 = -1 / 4 := by
  have ht := limit_zero.mp (limit_inv_pole hk)
  have hl' : HasLimit v (k⁻¹ * (h.diff k / k)) S := by rwa [m.log_k, ← div_eq_inv_mul]
  have l := h.scale hv (inv_ne_zero m.nk) ht m.nk (ord_ne_of_pole hk) (hl'.reg hv)
  have hX : HasLimit v (k⁻¹ * x) 0 := limit_zero.mpr (by rw [mul_comm]; exact mul_small hx ht)
  have hP := hX.add hl'
  rw [m.log_k, ← mul_add, add_sub_cancel, zero_add] at hP
  have hY : HasLimit v (k⁻¹ * Y) Z := by rwa [← div_eq_inv_mul]
  have hd := h.log_inv m.nk hl'
  have he := hq.diagonal l hd hX hP hY (limit_zero.mpr (mul_small ht.le (sq_zero ht)))
    (R := 1) (by rw [← mul_pow, mul_inv_cancel₀ m.nk, one_pow]; exact limit_one v)
  have hu : Chart v k⁻¹ k⁻¹ jumpW flat (jet h x p Y u)
      (amplitudes u 1 0 S Z S S) := by
    rw [flat_eq]
    apply chart u l.ne l.ne ht ht <;> try simp only [zpow_zero, zpow_one, mul_one]
    · exact l
    · exact hd
    · exact hd
    · exact limit_inv_mul v m.nk
    · exact one_ne_zero
    · exact hX
    · exact hP
    · exact hY
  apply jump_value hs _ (hu.vanish jump_c_bound hc)
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  linear_combination he / 2

end QS.PressurePlace
