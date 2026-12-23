module

public import QS.Lib.ParticularPlaceNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The weak scaled Riccati equation over a curvature zero.
A pole of Kx would give opposite signs for the two orders in an Euler
ratio with residue one. This uses bounds only on Kp and KY. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}

theorem limit_one (v : Valuation F ℤᵐ⁰) : HasLimit v 1 1 := by simp [HasLimit]

theorem limit_two (v : Valuation F ℤᵐ⁰) : HasLimit v 2 2 := by simpa only [map_ofNat] using limit_const v 2

theorem Motion.scaled (m : Motion h n x p Y) :
    k ^ 2 * h.diff (k ^ 2 * x) =
      (2 * (k ^ 2 * p) - k ^ 2 * x) * (k ^ 2 * x) +
      ((algebraMap ℂ F n) ^ 2 * ((k ^ 2) ^ 2 - 1) + 2 * algebraMap ℂ F n * (k ^ 2 * Y)) := by
  rw [h.diff_mul, m.speed_sq, m.tilt]
  field_simp [m.nk]
  ring

theorem Motion.zero_bound (m : Motion h n x p Y) (hv : IsPlace v) (hk : v k < 1)
    (hp : v (k ^ 2 * p) ≤ 1) (hy : v (k ^ 2 * Y) ≤ 1) :
    v (k ^ 2 * x) ≤ 1 := by
  let N := algebraMap ℂ F n
  let A := k ^ 2 * x
  let P := k ^ 2 * p
  let R := N ^ 2 * ((k ^ 2) ^ 2 - 1) + 2 * N * (k ^ 2 * Y)
  have hn := hv.const_le n
  have hr : v R ≤ 1 := v.map_add_le
    (reg_mul (reg_pow hn 2) (v.map_sub_le (sq_zero (sq_zero hk)).le (map_one v).le))
    (reg_mul (reg_mul ((limit_two v).reg hv) hn) hy)
  by_contra! ha
  have hA : A ≠ 0 := pole_ne ha
  have ho := (ord_pos m.nk).mpr hk
  obtain ⟨_, he⟩ := h.euler hv m.nk ho.ne' hA
  rw [m.log_k] at he
  have hp' : HasLimit v (P / A) 0 := limit_zero.mpr (small_of_reg_div_pole hp ha)
  have hr' := limit_zero.mpr (small_of_reg_div_pole hr (sq_pole ha))
  have ht := ((((limit_two v).mul hp' hv).sub (limit_one v)).add hr').div
    (hp'.sub (limit_one v)) hv (by norm_num)
  norm_num at ht
  have hid : h.diff A / A / (p - x) = (2 * (P / A) - 1 + R / A ^ 2) / (P / A - 1) := by
    have e : P / A - 1 = k ^ 2 * (p - x) / A := by
      rw [div_sub_one hA, mul_sub]
    have e' : 2 * (P / A) - 1 + R / A ^ 2 = k ^ 2 * h.diff A / A ^ 2 := by
      rw [show k ^ 2 * h.diff A = (2 * P - A) * A + R from m.scaled]
      field_simp
    rw [e, e']
    have hl : p - x ≠ 0 := by
      rw [← m.log_k]
      exact div_ne_zero (h.euler hv m.nk ho.ne' hA).1 m.nk
    field_simp [m.nk]
  rw [← hid] at ht
  have eq := he.unique ht hv
  have e : ord v A / ord v k = 1 := by exact_mod_cast eq
  exact (div_neg_of_neg_of_pos ((ord_neg hA).mpr ha) ho).not_ge (by rw [e]; exact zero_le_one)

theorem Motion.zero_leading {a b t : ℂ} (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : v k < 1) (hx : HasLimit v (k ^ 2 * x) a)
    (hp : HasLimit v (k ^ 2 * p) b) (hy : HasLimit v (k ^ 2 * Y) t) :
    (2 * b - a) * a - n ^ 2 + 2 * n * t = 0 := by
  have hl := (hp.sub hx).reg hv
  rw [← mul_sub, map_mul] at hl
  have hd := h.log_lt_of_reg hv m.nk ((ord_pos m.nk).mpr hk).ne' (hx.reg hv)
  rw [m.log_k] at hd
  have h0 : v (k ^ 2 * h.diff (k ^ 2 * x)) < 1 := by
    rw [map_mul]
    exact (mul_lt_mul_of_pos_left hd (pos_iff_ne_zero.mpr
      (v.ne_zero_iff.mpr (pow_ne_zero _ m.nk)))).trans_le hl
  rw [m.scaled] at h0
  have hn := limit_const v n
  have he := ((((limit_two v).mul hp hv).sub hx).mul hx hv).add
    (((hn.pow hv 2).mul ((limit_zero.mpr (sq_zero (sq_zero hk))).sub (limit_one v)) hv).add
      (((limit_two v).mul hn hv).mul hy hv))
  linear_combination he.unique (limit_zero.mpr h0) hv

end QS.PressurePlace
