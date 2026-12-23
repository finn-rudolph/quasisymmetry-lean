module

public import QS.Lib.ParticularPlaceFastPole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Regular functions over finite values of curvature. -/

@[expose] public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

structure FiniteData {F : IntermediateField ℂ ℂ⸨X⸩} (n : ℂ) (k x p Y : F) : Prop where
  unit : ∀ {v : Valuation F ℤᵐ⁰}, IsPlace v → v k = 1 → v x ≤ 1 ∧ v p ≤ 1 ∧ v Y ≤ 1
  zero : ∀ {v : Valuation F ℤᵐ⁰}, IsPlace v → v k < 1 → ZeroBounds v n (k ^ 2) x p Y

namespace FiniteData

open Fast

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F}
  {n t b : ℂ} {v : Valuation F ℤᵐ⁰}

theorem coord_finite (hv : IsPlace v) (hn : n ≠ 0) (hk : v k = 1) (hx : v x ≤ 1) :
    v (coord (k ^ 2) (algebraMap ℂ F (n ^ 2)) x) ≤ 1 := by
  have h₂ : v (2 : F) = 1 := by
    simpa only [map_ofNat] using hv.const_eq (show (2 : ℂ) ≠ 0 by norm_num)
  have hu := hv.const_eq (pow_ne_zero 2 hn)
  have hK : v (k ^ 2) = 1 := by rw [map_pow, hk, one_pow]
  apply reg_div_unit_or_pole _ (by rw [map_mul, h₂, hu, one_mul])
  exact v.map_sub_le (v.map_add_le (reg_mul hK.le (v.map_add_le
    (reg_mul h₂.le (reg_pow hx 2)) hu.le))
    (reg_div_unit_or_pole (reg_mul h₂.le hu.le) hK.ge)) (reg_mul h₂.le (reg_pow hu.le 2))

theorem coord_zero {J : ℂ} (hv : IsPlace v) (hn : n ≠ 0) (hk : k ≠ 0)
    (hk' : v k < 1) (hj : J ^ 2 = -1)
    (hs : v (x - algebraMap ℂ F (J * n) / k ^ 2) ≤ 1) :
    v (coord (k ^ 2) (algebraMap ℂ F (n ^ 2)) x) ≤ 1 := by
  have h₂ : v (2 : F) = 1 := by
    simpa only [map_ofNat] using hv.const_eq (show (2 : ℂ) ≠ 0 by norm_num)
  have hu := hv.const_eq (pow_ne_zero 2 hn)
  have hJ : (algebraMap ℂ F (J * n)) ^ 2 = -algebraMap ℂ F (n ^ 2) := by
    rw [← map_pow, mul_pow, hj, neg_one_mul, map_neg]
  apply reg_div_unit_or_pole _ (by rw [map_mul, h₂, hu, one_mul])
  have hr := v.map_sub_le (v.map_add_le
    (reg_mul (sq_zero hk').le (v.map_add_le (reg_mul h₂.le (reg_pow hs 2)) hu.le))
    (reg_mul (reg_mul (hv.num 4) (hv.const_le (J * n))) hs)) (reg_mul h₂.le (reg_pow hu.le 2))
  convert hr using 2
  simp only [map_mul] at hJ ⊢
  field_simp
  linear_combination 2 * hJ

variable (f : FiniteData n k x p Y)
include f

theorem regular (hv : IsPlace v) (hk : v k ≤ 1) :
    v (k ^ 2 * x) ≤ 1 ∧ v (k ^ 2 * Y) ≤ 1 ∧ v (p ^ 2 + Y ^ 2) ≤ 1 := by
  rcases hk.eq_or_lt with he | he
  · obtain ⟨hx, hp, hy⟩ := f.unit hv he
    exact ⟨reg_mul (reg_pow hk 2) hx, reg_mul (reg_pow hk 2) hy,
      v.map_add_le (reg_pow hp 2) (reg_pow hy 2)⟩
  obtain ⟨_, _, _, hx, _, _, hg, hy, _⟩ := f.zero hv he
  exact ⟨hx.reg hv, hy.reg hv, hg⟩

theorem z_reg (hv : IsPlace v) (hk : v k ≤ 1) (hn : n ≠ 0) (hnk : k ≠ 0) :
    v (coord (k ^ 2) (algebraMap ℂ F (n ^ 2)) x) ≤ 1 := by
  rcases hk.eq_or_lt with he | he
  · exact coord_finite hv hn he (f.unit hv he).1
  obtain ⟨_, _, hj, _, hs, _⟩ := f.zero hv he
  exact coord_zero hv hn hnk he hj hs

theorem w_reg (hv : IsPlace v) (hk : v k ≤ 1) (hnk : k ≠ 0)
    (ha : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F b * algebraMap ℂ F n) :
    v (p - algebraMap ℂ F b * x) ≤ 1 := by
  rcases hk.eq_or_lt with he | he
  · obtain ⟨hx, hp, _⟩ := f.unit hv he
    exact v.map_sub_le hp (reg_mul (hv.const_le b) hx)
  obtain ⟨J, _, _, _, hs, hq, _⟩ := f.zero hv he
  convert v.map_sub_le (v.map_add_le hq.le (reg_mul (hv.const_le J) (hv.const_le t)))
    (reg_mul (hv.const_le b) hs) using 2
  rw [map_mul]
  field_simp
  linear_combination algebraMap ℂ F J * ha

end FiniteData

end QS.PressurePlace
