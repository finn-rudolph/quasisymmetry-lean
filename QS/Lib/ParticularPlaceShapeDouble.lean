module

public import QS.Lib.ParticularPlaceTiltGlobal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! At b = 2 use the derivative of the global norm identity and
the Riccati equation to fix x² on the entire curve. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {y t M : ℂ}

namespace Tilt

theorem double_curve (m : Motion h n x p Y)
    (ht : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F 2 * algebraMap ℂ F n)
    (hg : p ^ 2 + Y ^ 2 - 4 * algebraMap ℂ F y * k ^ 2 = algebraMap ℂ F M)
    (hp : p = 2 * x) :
    x ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F n ^ 2 -
      algebraMap ℂ F n * algebraMap ℂ F t / k ^ 2 - algebraMap ℂ F n ^ 2 / (k ^ 2) ^ 2 := by
  have hk := m.nk
  have hL : p - x = x := by rw [hp]; ring
  have hx : x ≠ 0 := by
    intro hz
    apply h.diff_k_ne
    rw [m.speed, hL, hz, mul_zero]
  rw [map_ofNat] at ht
  have h₂ : h.diff 2 = 0 := by simpa only [map_ofNat] using h.diff_const 2
  have h₄ : h.diff 4 = 0 := by simpa only [map_ofNat] using h.diff_const 4
  have dy : k ^ 2 * h.diff Y = -4 * algebraMap ℂ F n * x := by
    have he := congrArg h.diff ht
    simp only [h.diff_mul, h.diff_sub, h.diff_const, h₂, m.speed_sq, hL] at he
    linear_combination he - 2 * x * ht
  have dx : k ^ 2 * h.diff x - algebraMap ℂ F n * Y - algebraMap ℂ F y * (k ^ 2) ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : F) ≠ 0) hx)
    have he := congrArg h.diff hg
    rw [hp] at he
    rw [h.diff_sub, h.diff_add, h.diff_sq, h.diff_sq] at he
    simp only [h.diff_mul, h.diff_const, h₂, h₄, m.speed_sq, hL] at he
    linear_combination k ^ 2 * he - 2 * Y * dy
  rw [m.tilt] at dx
  field_simp at dx ⊢
  linear_combination dx - algebraMap ℂ F n * ht

end Tilt

end QS.PressurePlace
