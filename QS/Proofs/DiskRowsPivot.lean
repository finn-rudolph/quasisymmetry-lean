module

public import QS.Proofs.DiskRowsFree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The two affected curl columns and the exact free pivot at every order. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

def var0 (d : PressureData) (m : ℕ) (f : ℝ → ℝ) (l : ℝ) :=
  (m:ℝ) * (d.k l * deriv f l + (2 * d.profiles.n * d.k l * d.σ l - deriv d.k l) * f l)

def var1 (d : PressureData) (m : ℕ) (f : ℝ → ℝ) (l : ℝ) :=
  (m:ℝ) * ((m:ℝ)-1) * d.profiles.n * d.k l * f l

theorem variation_eq (d : PressureData) {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    variation d m f = axial (var0 d m f) * u^(m-1) - axial (var1 d m f) * u^(m-2) * v := by
  have e0 : axial (var0 d m f) = scalar m * (axial d.k * axial (deriv f) +
      (scalar 2 * scalar d.profiles.n * axial d.k * axial d.σ - axial (deriv d.k)) * axial f) := by
    simp only [axial, scalar, ← map_mul, ← map_add, ← map_sub]; rfl
  have e1 : axial (var1 d m f) = scalar m * scalar ((m:ℝ)-1) * scalar d.profiles.n *
      axial d.k * axial f := by
    simp only [axial, scalar, ← map_mul]; rfl
  rw [e0, e1, variation, delta, scalar_two, scalar_sub, scalar_one, scalar_natCast]
  simp only [du_sub, du_mul, du_pow, du_u, du_v, du_axial, du_scalar, du_one, du_zero,
    du_natCast, du_add, dv_sub, dv_mul, dv_pow, dv_u, dv_v, dv_axial, dv_scalar, dv_one,
    dv_zero, dv_natCast, dv_add]
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, show m-1-1=m-2 by omega]
  ring

theorem cf_mul_v (P : Poly) (i j : ℕ) : coeff (P * v) i j =
    if j = 0 then 0 else coeff P i (j-1) := by
  rw [mul_comm]
  cases j with
  | zero => rw [cf_v_mul_zero, ite_eq_left rfl]
  | succ j => rw [cf_v_mul_succ, ite_eq_right (by omega)]; rfl

theorem variation_coeff (d : PressureData) {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) (i : ℕ) :
    coeff (variation d m f) (m-1-i) i =
      if i = 0 then var0 d m f else if i = 1 then -var1 d m f else 0 := by
  rw [variation_eq d hm, cf_sub, cf_mul_v, cf_free, cf_free]
  split_ifs <;> first | omega | simp_all only [sub_zero, zero_sub]

theorem column_trial (d : PressureData) {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ)
    {i : ℕ} (hi : i < m) (l : ℝ) :
    column d (trial (pre d m) m f) m i l = column d (pre d m) m i l +
      (if i = 0 then var0 d m f l else if i = 1 then -var1 d m f l else 0) / ((m:ℝ)+1) := by
  obtain ⟨hx,h0⟩ := pre_bounds d hm
  rw [cf_column d _ hi, cf_column d _ hi, cf_eq_of_highOrder (trial_curl hm hx h0 f) (by omega),
    cf_add, variation_coeff d hm]
  split_ifs <;> simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] <;> ring

theorem var_pivot {d : PressureData} {m : ℕ} (hm : 2 ≤ m) {l : ℝ} (hk : 0 < d.k l)
    (hn : d.profiles.n ≠ 0) (f : ℝ → ℝ) :
    column d (trial (pre d m) m f) m 1 l = 0 ↔ f l = free d m (pre d m) l := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hm1 : (m:ℝ)-1 ≠ 0 := by linarith
  have hm2 : (m:ℝ)+1 ≠ 0 := by linarith
  rw [column_trial d hm f (by omega), ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left rfl,
    var1, free, eq_div_iff (by positivity : (m:ℝ) * ((m:ℝ)-1) * d.profiles.n * d.k l ≠ 0),
    add_div' _ _ _ hm2, div_eq_zero_iff, or_iff_left hm2]
  constructor <;> intro h <;> linear_combination -h

theorem pivot {d : PressureData} {m : ℕ} (hm : 2 ≤ m) {l : ℝ} (hk : 0 < d.k l)
    (hn : d.profiles.n ≠ 0) : C d m 1 l = 0 := by
  rw [C, shape_eq d hm]
  exact (var_pivot hm hk hn _).mpr rfl

end

end QS.DiskRows
