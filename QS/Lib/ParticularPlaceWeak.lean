module

public import QS.Lib.ParticularPlaceDropFinal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {r : PressureProfiles} {u : ℕ → ℂ}

open Rows Face Cert

theorem weak_of_small_x (m : Motion h (r.n : ℂ) x p Y) (hi : u 2 = r.n)
    (hq : QIdentity h r x p Y) (hq' : eval (jet h x p Y u) rowQ = 0)
    (hc : CIdentity h u x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hx : v x ≤ v (k⁻¹ ^ 2)) :
    v (k ^ 2 * p) ≤ 1 ∧ v (k ^ 2 * Y) ≤ 1 := by
  have hl : v (p - x) ≤ v (k⁻¹ ^ 2) := le_of_not_gt fun hL =>
    no_drop m hi hq hq' hc hv hk (hx.trans_lt hL) hL
  have h1 : v (k ^ 2 * x) ≤ 1 := by
    rw [inv_pow, map_inv₀] at hx
    rw [map_mul]
    apply (mul_le_mul_right hx (v (k ^ 2))).trans
    rw [mul_inv_cancel₀ (v.ne_zero_iff.mpr (pow_ne_zero 2 m.nk))]
  have h2 : v (k ^ 2 * (p - x)) ≤ 1 := by
    rw [inv_pow, map_inv₀] at hl
    rw [map_mul]
    apply (mul_le_mul_right hl (v (k ^ 2))).trans
    rw [mul_inv_cancel₀ (v.ne_zero_iff.mpr (pow_ne_zero 2 m.nk))]
  have h3 := v.map_add_le h2 h1
  rw [← mul_add, sub_add_cancel] at h3
  refine ⟨h3, ?_⟩
  have l := h.scale hv (pow_ne_zero 2 m.nk) (sq_zero hk) m.nk ((ord_pos m.nk).mpr hk).ne'
    (by rwa [m.log_k])
  have he := (l.kills h1).le
  rw [m.scaled] at he
  have hn := reg_mul (reg_pow (hv.const_le r.n) 2)
    (v.map_sub_le (sq_zero (sq_zero hk)).le (map_one v).le)
  have h4 := reg_mul (v.map_sub_le (reg_mul hv.two.le h3) h1) h1
  have hh := v.map_sub_le (v.map_sub_le he h4) hn
  rwa [add_sub_cancel_left, add_sub_cancel_left, map_mul, hv.two_n m.nn, one_mul] at hh

end QS.PressurePlace
