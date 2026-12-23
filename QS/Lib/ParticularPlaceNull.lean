module

public import QS.Lib.ParticularPlaceSelect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! All places on the zero-norm branch, using only Riccati and Q₂.
No uniformization of the full-speed conic is needed. -/

public section

namespace QS.PressurePlace

open Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x : F} {J n : ℂ}
  {h : Curve F k} {v : Valuation F ℤᵐ⁰} {r : PressureProfiles}

theorem reg_of_sq (hx : v (x ^ 2) ≤ 1) : v x ≤ 1 :=
  le_of_not_gt fun hg => (sq_pole hg).not_ge hx

theorem reg_div_unit_or_pole {y : F} (hx : v x ≤ 1) (hy : 1 ≤ v y) : v (x / y) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (zero_lt_one.trans_le hy)]
  exact hx.trans hy

theorem sign_correction {K : F} (hv : IsPlace v) (hk : K ≠ 0) (hn : n ≠ 0)
    (hj : J ^ 2 = -1) (hx : HasLimit v (K * x) (J * n))
    (he : v ((K * x) ^ 2 + (algebraMap ℂ F n) ^ 2) ≤ v K) :
    v (x - algebraMap ℂ F (J * n) / K) ≤ 1 := by
  have hs : J * n + J * n ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (sign_ne hj) hn)
  have hu := (hx.add (limit_const v (J * n))).unit hv hs
  have hj' : (algebraMap ℂ F (J * n)) ^ 2 = -(algebraMap ℂ F n) ^ 2 := by
    rw [← map_pow, mul_pow, hj, neg_one_mul, map_neg, map_pow]
  rw [← neg_neg ((algebraMap ℂ F n) ^ 2), ← hj', ← sub_eq_add_neg, sq_sub_sq, map_mul, hu,
    one_mul] at he
  rw [show x - algebraMap ℂ F (J * n) / K = (K * x - algebraMap ℂ F (J * n)) / K by field_simp,
    map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hk))]
  exact he

theorem Motion.energy (m : Motion h n x 0 0) :
    ∃ c : ℂ, k ^ 2 * (x ^ 2 + (algebraMap ℂ F n) ^ 2) +
      (algebraMap ℂ F n) ^ 2 / k ^ 2 = algebraMap ℂ F c := by
  let N := algebraMap ℂ F n
  have hk := m.nk
  have hN : h.diff (N ^ 2) = 0 := by rw [h.diff_sq, show h.diff N = 0 from h.diff_const _, mul_zero]
  have he := h.diff_mul (N ^ 2 / k ^ 2) (k ^ 2)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk), hN, m.speed_sq] at he
  have hq : h.diff (N ^ 2 / k ^ 2) = 2 * (N ^ 2 / k ^ 2) * x := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hk)
    linear_combination -he
  apply h.eq_const
  rw [h.diff_add, h.diff_mul, h.diff_add, hN, hq, m.speed_sq, h.diff_sq, m.tilt]
  unfold N
  field_simp
  ring

theorem Motion.null_regular (m : Motion h n x 0 0) (hv : IsPlace v) (hk : 1 ≤ v k) :
    v x ≤ 1 := by
  obtain ⟨c, hc⟩ := m.energy
  have hk' : 1 ≤ v (k ^ 2) := by rw [map_pow]; exact one_le_pow₀ hk
  have hn := reg_pow (hv.const_le n) 2
  apply reg_of_sq
  have h1 := reg_div_unit_or_pole hn hk'
  have h2 := v.map_sub_le (hv.const_le c) h1
  rw [← hc, add_sub_cancel_right] at h2
  have h3 := reg_div_unit_or_pole h2 hk'
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ m.nk)] at h3
  simpa using v.map_sub_le h3 hn

theorem Motion.null_zero (m : Motion h n x 0 0) (hv : IsPlace v) (hk : v k < 1) :
    ZeroBounds v n (k ^ 2) x 0 0 := by
  obtain ⟨c, hc⟩ := m.energy
  have hn := reg_pow (hv.const_le n) 2
  have hh := sq_zero hk
  have hne := pow_ne_zero 2 m.nk
  have he : (k ^ 2 * x) ^ 2 + (algebraMap ℂ F n) ^ 2 =
      k ^ 2 * (algebraMap ℂ F c - k ^ 2 * (algebraMap ℂ F n) ^ 2) := by
    rw [← hc]
    field_simp [m.nk]
    ring
  have hb : v ((k ^ 2 * x) ^ 2 + (algebraMap ℂ F n) ^ 2) ≤ v (k ^ 2) := by
    rw [he, map_mul]
    exact mul_le_of_le_one_right zero_le (v.map_sub_le (hv.const_le c) (reg_mul hh.le hn))
  have hx : v (k ^ 2 * x) ≤ 1 :=
    reg_of_sq (by simpa using v.map_sub_le (hb.trans hh.le) hn)
  obtain ⟨a, ha⟩ := h.residue hv hx
  have hs := ((ha.pow hv 2).add ((limit_const v n).pow hv 2)).unique
    (limit_zero.mpr (hb.trans_lt hh)) hv
  obtain ⟨j, hj, rfl⟩ := sign_of_sq m.nn hs
  refine ⟨j, 0, hj, ha, sign_correction hv hne m.nn hj ha hb, ?_⟩
  simp [HasLimit]

theorem null_pole (m : Motion h (r.n : ℂ) x 0 0) (hq : QIdentity h r x 0 0)
    (hv : IsPlace v) (hk : 1 < v k) : BoundedInfinity v r x (0 - x) 0 := by
  have hx := m.null_regular hv hk.le
  have hl : v (0 - x) ≤ 1 := by rwa [zero_sub, v.map_neg]
  have hy : v 0 ≤ 1 := by simp
  obtain ⟨j, hj, hlx⟩ := m.infinity_sign hv hk hx hl hy
  apply hq.bounded_of_speed m hv hk hj hlx hy
  left
  rw [zero_sub, neg_mul]
  exact hlx.neg

end QS.PressurePlace
