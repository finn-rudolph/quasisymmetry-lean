module

public import QS.Defs.CurvaturePlaces
import Mathlib.Tactic.Ring

/-! Residue calculations for the multiplicative convention of `ParticularPlaces`.
All statements allow valuations whose value group is a proper subgroup. -/

public section

namespace QS.PressurePlace

open scoped WithZero

variable {F : IntermediateField ℂ (LaurentSeries ℂ)} {v : Valuation F ℤᵐ⁰}
  {x y : F} {a b : ℂ}

theorem IsPlace.const_eq (hv : IsPlace v) (ha : a ≠ 0) :
    v (algebraMap ℂ F a) = 1 :=
  hv.2.eq_one a ha

theorem IsPlace.const_le (hv : IsPlace v) (a : ℂ) :
    v (algebraMap ℂ F a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  exact (hv.const_eq h).le

theorem limit_const (v : Valuation F ℤᵐ⁰) (a : ℂ) : HasLimit v (algebraMap ℂ F a) a := by
  simp [HasLimit]

theorem limit_zero : HasLimit v x 0 ↔ v x < 1 := by simp [HasLimit]

theorem HasLimit.reg (hx : HasLimit v x a) (hv : IsPlace v) : v x ≤ 1 := by
  have := v.map_add_le (le_of_lt hx) (hv.const_le a)
  rwa [sub_add_cancel] at this

theorem HasLimit.unit (hx : HasLimit v x a) (hv : IsPlace v) (ha : a ≠ 0) : v x = 1 := by
  have h : v (x - algebraMap ℂ F a) < v (algebraMap ℂ F a) := by
    rw [hv.const_eq ha]
    exact hx
  simpa only [sub_add_cancel, hv.const_eq ha] using v.map_add_eq_of_lt_right h

theorem HasLimit.unique (hx : HasLimit v x a) (hy : HasLimit v x b) (hv : IsPlace v) : a = b := by
  by_contra h
  have hlt := v.map_sub_lt hy hx
  rw [sub_sub_sub_cancel_left, ← map_sub, hv.const_eq (sub_ne_zero.mpr h)] at hlt
  exact lt_irrefl _ hlt

theorem HasLimit.add (hx : HasLimit v x a) (hy : HasLimit v y b) : HasLimit v (x + y) (a + b) := by
  unfold HasLimit
  rw [map_add, add_sub_add_comm]
  exact v.map_add_lt hx hy

theorem HasLimit.neg (hx : HasLimit v x a) : HasLimit v (-x) (-a) := by
  unfold HasLimit
  rw [map_neg, show -x - -algebraMap ℂ F a = -(x - algebraMap ℂ F a) by ring, v.map_neg]
  exact hx

theorem HasLimit.sub (hx : HasLimit v x a) (hy : HasLimit v y b) : HasLimit v (x - y) (a - b) :=
  hx.add hy.neg

theorem HasLimit.mul (hx : HasLimit v x a) (hy : HasLimit v y b) (hv : IsPlace v) :
    HasLimit v (x * y) (a * b) := by
  unfold HasLimit
  rw [map_mul, show x * y - algebraMap ℂ F a * algebraMap ℂ F b =
    (x - algebraMap ℂ F a) * y + algebraMap ℂ F a * (y - algebraMap ℂ F b) by ring]
  apply v.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hy.reg hv)).trans_lt hx
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hv.const_le a)).trans_lt hy

theorem HasLimit.pow (hx : HasLimit v x a) (hv : IsPlace v) (j : ℕ) :
    HasLimit v (x ^ j) (a ^ j) := by
  induction j with
  | zero => simpa using limit_const v 1
  | succ j ih => simpa only [pow_succ] using ih.mul hx hv

theorem HasLimit.inv (hx : HasLimit v x a) (hv : IsPlace v) (ha : a ≠ 0) :
    HasLimit v x⁻¹ a⁻¹ := by
  have hu := hx.unit hv ha
  have hn : x ≠ 0 := v.ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hm : algebraMap ℂ F a ≠ 0 := (map_ne_zero _).mpr ha
  unfold HasLimit
  rw [map_inv₀, show x⁻¹ - (algebraMap ℂ F a)⁻¹ =
      (algebraMap ℂ F a - x) / (x * algebraMap ℂ F a) by field_simp,
      map_div₀, map_mul, hu, hv.const_eq ha, one_mul, div_one, v.map_sub_swap]
  exact hx

theorem HasLimit.div (hx : HasLimit v x a) (hy : HasLimit v y b) (hv : IsPlace v) (hb : b ≠ 0) :
    HasLimit v (x / y) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hv hb) hv

theorem HasLimit.congr (hx : HasLimit v x a) (hy : v (y - x) < 1) : HasLimit v y a := by
  have h := v.map_add_lt hy hx
  rwa [sub_add_sub_cancel] at h

theorem reg_mul (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hy).trans hx

theorem reg_pow (hx : v x ≤ 1) (j : ℕ) : v (x ^ j) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le hx

theorem small_of_reg_div_pole (hx : v x ≤ 1) (hy : 1 < v y) : v (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ (zero_lt_one.trans hy)).mpr (hx.trans_lt hy)

theorem mul_small (hx : v x ≤ 1) (hy : v y < 1) : v (x * y) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hx).trans_lt hy

theorem sq_zero (hx : v x < 1) : v (x ^ 2) < 1 := by
  rw [sq]
  exact mul_small hx.le hx

theorem sq_pole (hx : 1 < v x) : 1 < v (x ^ 2) := by
  rw [map_pow]
  exact one_lt_pow₀ hx (by decide)

end QS.PressurePlace
