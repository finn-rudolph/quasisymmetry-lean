module

public import QS.Lib.ActiveClockFieldCorrectionValues
public import QS.Lib.ActiveClockFieldCorrectionCheck
import Mathlib.Tactic.Ring

/-! The first-order corrections determined over the square-zero quotient. -/

public section

namespace QS.ActiveClock.Polar

open Packed RowLift

variable {R : Type*} [CommRing R] {x : ℕ → R} {e j w s : R} {D : Derivation ℤ R R}

namespace Corrected

variable (c : Corrected x)
include c

theorem l_eq : x 50 * (2 * x 44 - lNum x (x 49)) = 0 := by
  have he := certified_sound ((var x 50).mul ((num x 2).mul (c.shift c.l)))
    ((var x 50).mul (L₂_value x)) c.short correction_L
  push_cast at he
  rw [mul_sub, he, sub_self]

theorem s_eq (hu : IsUnit (48 : R)) : x 50 * (4 * x 52 - sNum x (x 49)) = 0 := by
  have he := certified_sound (c.trim3_value (c.shift c.m)) (mTarget_value x) c.short correction_M
  have hf : IsUnit (factor x) := hu.mul ((c.unit_k.pow 2).mul c.unit_g)
  have hq := he.symm
  rw [mul_left_comm, hf.mul_right_eq_zero, mul_left_comm, (unit_sqrt c.j).mul_right_eq_zero] at hq
  exact hq

theorem w_eq (hu : IsUnit (48 : R)) (h₂ : IsUnit (2 : R)) :
    x 50 * (128 * x 51 - wNum x (x 49)) = 0 := by
  have he := certified_sound ((num x 4).mul (c.trim5_value (c.shift c.v)))
    (vTarget_value x) c.short correction_V
  have hf : IsUnit (factor x) := hu.mul ((c.unit_k.pow 2).mul c.unit_g)
  have hq := he.symm
  rw [mul_zero, mul_left_comm, hf.mul_right_eq_zero, mul_add, mul_left_comm,
    c.s_eq hu, mul_zero, zero_add, mul_left_comm, h₂.neg.mul_right_eq_zero,
    mul_left_comm, (unit_sqrt c.j).mul_right_eq_zero, mul_left_comm,
    (c.unit_B c.j).mul_right_eq_zero] at hq
  exact hq

end Corrected

theorem cancel_first [IsDomain R] {a : R} (he : e ≠ 0)
    (h : reduce (e^2) e * reduce (e^2) a = 0) : reduce e a = 0 := by
  rw [← map_mul, reduce_zero, pow_two] at h
  exact (reduce_zero _ _).mpr ((mul_dvd_mul_iff_left he).mp h)

theorem Radial.first_values [IsDomain R] (r : Radial x e D)
    (hj : j ^ 2 = -1) (hw : x 41 = -j + e*w) (hs : x 42 = 2*j + e*s) :
    2 * residue e x 44 = lNum (residue e x) (reduce e j) ∧
    4 * reduce e s = sNum (residue e x) (reduce e j) ∧
    128 * reduce e w = wNum (residue e x) (reduce e j) := by
  let f := reduce (e ^ 2)
  let z := fun i => f (x i)
  have c : Corrected (extend z (f j) (f e) (f w) (f s)) := by
    refine ⟨(r.toChart.map f).extend_vars _ _ _ _, ?_, ?_, ?_, ?_⟩
    · change f j ^ 2 = -1
      rw [← map_pow, hj, map_neg, map_one]
    · change f e ^ 2 = 0
      rw [← map_pow]; exact reduce_self _
    · change f (x 41) = -f j + f e * f w
      rw [hw, map_add, map_neg, map_mul]
    · change f (x 42) = 2 * f j + f e * f s
      rw [hs, map_add, map_mul, map_ofNat, map_mul]
  have hu : IsUnit (48 : Reduction (e^2)) := by
    simpa only [map_ofNat] using (show IsUnit (48 : R) from r.numbers 48 (by decide)).map f
  have h₂ : IsUnit (2 : Reduction (e^2)) := by
    simpa only [map_ofNat] using (show IsUnit (2 : R) from r.numbers 2 (by decide)).map f
  have h₁ := cancel_first (a := 2 * x 44 - lNum x j) r.ne (by
    simp only [lNum, map_sub, map_add, map_neg, map_ofNat, map_mul, map_pow]
    exact c.l_eq)
  have h₃ := cancel_first (a := 4 * s - sNum x j) r.ne (by
    simp only [sNum, map_sub, map_add, map_ofNat, map_mul, map_pow]
    exact c.s_eq hu)
  have h₄ := cancel_first (a := 128 * w - wNum x j) r.ne (by
    simp only [wNum, map_sub, map_add, map_neg, map_ofNat, map_mul, map_pow]
    exact c.w_eq hu h₂)
  simp only [lNum, sNum, wNum, map_sub, map_add, map_neg, map_ofNat, map_mul, map_pow,
    sub_eq_zero] at h₁ h₃ h₄
  exact ⟨h₁, h₃, h₄⟩

end QS.ActiveClock.Polar
