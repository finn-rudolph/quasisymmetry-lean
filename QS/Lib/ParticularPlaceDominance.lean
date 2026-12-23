module

public import QS.Lib.ParticularPlaceFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The singular derivative dominates the tilt at a finite
nonzero curvature. Both G and x must be regular. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : F} {r : PressureProfiles}

theorem Rows.QIdentity.dominant_norm (hq : Rows.QIdentity h r x p Y)
    (m : Motion h (r.n : ℂ) x p Y) (hv : IsPlace v) (hk : v k = 1)
    (hu : u ≠ 0) (hu0 : v u < 1) (hd : 1 < v (h.diff u / u))
    (hx : v x < v (h.diff u / u)) : v (p ^ 2 + Y ^ 2) ≤ 1 := by
  let t := (h.diff u / u)⁻¹
  let w := (p ^ 2 + Y ^ 2)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (pole_ne hd)
  have ht0 : v t < 1 := limit_zero.mp (limit_inv_pole hd)
  have hl := limit_inv_mul v (pole_ne hd)
  have ho := (ord_pos hu).mpr hu0
  have l := h.scale hv ht ht0 hu ho.ne' (hl.reg hv)
  have ax : HasLimit v (t * x) 0 := by
    rw [show t * x = x / (h.diff u / u) from (div_eq_inv_mul _ _).symm]
    exact limit_zero.mpr (by rw [map_div₀]; exact (div_lt_one₀ (zero_lt_one.trans hd)).mpr hx)
  by_contra! hg
  have hw : w ≠ 0 := inv_ne_zero (pole_ne hg)
  have hw0 : v w < 1 := limit_zero.mp (limit_inv_pole hg)
  have he := hq.finite_equation m l hk hg (l.log hu ho.ne' hl ht) ax (l.log hu ho.ne' hl hw)
  have hp := div_pos ((ord_pos ht).mpr ht0) ho
  have hp' := div_pos ((ord_pos hw).mpr hw0) ho
  simp only [one_mul, zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at he
  have hf : 4 * (ord v w / ord v u) ^ 2 + 4 * (ord v t / ord v u) * (ord v w / ord v u) = 0 :=
    by exact_mod_cast he
  exact (ne_of_gt (show 0 < 4 * (ord v w / ord v u) ^ 2 +
      4 * (ord v t / ord v u) * (ord v w / ord v u) from
    add_pos (mul_pos (by norm_num) (pow_pos hp' 2)) (mul_pos (mul_pos (by norm_num) hp) hp'))) hf

theorem scaled_spin_reg {t : F} (ht : v t ≤ 1) (hp : v (t * p) ≤ 1)
    (hg : v (p ^ 2 + Y ^ 2) ≤ 1) : v (t * Y) ≤ 1 := by
  apply reg_of_sq
  have he := v.map_sub_le (reg_mul (reg_pow ht 2) hg) (reg_pow hp 2)
  rwa [mul_add, mul_pow, add_sub_cancel_left, ← mul_pow] at he

theorem Motion.dominant_tilt (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : v k = 1) (hu : u ≠ 0) (hu0 : v u < 1)
    (hd : 1 < v (h.diff u / u)) (hx : v x < v (h.diff u / u))
    (hg : v (p ^ 2 + Y ^ 2) ≤ 1) : v x ≤ 1 := by
  let t := (h.diff u / u)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (pole_ne hd)
  have ht0 : v t < 1 := limit_zero.mp (limit_inv_pole hd)
  have hl := limit_inv_mul v (pole_ne hd)
  have ho := (ord_pos hu).mpr hu0
  have l := h.scale hv ht ht0 hu ho.ne' (hl.reg hv)
  have ax : HasLimit v (t * x) 0 := by
    rw [show t * x = x / (h.diff u / u) from (div_eq_inv_mul _ _).symm]
    exact limit_zero.mpr (by rw [map_div₀]; exact (div_lt_one₀ (zero_lt_one.trans hd)).mpr hx)
  have hy := scaled_spin_reg ht0.le ((l.same_rate m hk ax).reg hv) hg
  by_contra! hx'
  have hd' : v (t * h.diff x) = v x := by
    rw [map_mul, h.log_eq hv hu ho.ne' (pole_ne hx') (ord_ne_of_pole hx'), ← mul_assoc,
      ← map_mul, hl.unit hv one_ne_zero, one_mul]
  have hc := reg_mul ht0.le (reg_mul (reg_pow (hv.const_le n) 2)
    (v.map_sub_le (map_one v).le (unit_inv (unit_square (unit_square hk))).le))
  have he : v (t * (2 * algebraMap ℂ F n * Y / k ^ 2)) ≤ 1 := by
    rw [← mul_div_assoc, mul_left_comm, map_div₀, unit_square hk, div_one,
      map_mul, hv.two_n m.nn, one_mul]
    exact hy
  have hs : v (t * x ^ 2) < v x := by
    rw [sq x, ← mul_assoc, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_one.trans hx') (limit_zero.mp ax)
  rw [m.tilt, mul_add, mul_add] at hd'
  exact (v.map_add_lt (v.map_add_lt hs (hc.trans_lt hx')) (he.trans_lt hx')).ne hd'

end QS.PressurePlace
