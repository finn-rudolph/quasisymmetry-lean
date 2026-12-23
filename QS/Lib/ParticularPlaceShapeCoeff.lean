module

public import QS.Lib.ParticularPlaceShape
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {z : F} {b c e f y t M : ℂ}

namespace Tilt

theorem norm_cubic (hz : h.diff z ≠ 0) (hy : y ≠ 0)
    (hk : z ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F c)
    (hp : p - algebraMap ℂ F b * x = (2 - algebraMap ℂ F b) * z)
    (hx : k ^ 2 * (x - z) = algebraMap ℂ F e * z + algebraMap ℂ F f)
    (ht : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F b * algebraMap ℂ F n)
    (hg : p ^ 2 + Y ^ 2 - 4 * algebraMap ℂ F y * k ^ 2 = algebraMap ℂ F M) :
    b * f = 0 := by
  have hh := scaled_norm hk hp hx ht hg
  let a := t ^ 2 - M - 4 * c
  have h1 := (Curve.coeff4 (a := a + 4 * b * e * y) (b := 4 * b * f * y)
    (c := 2 * a * c + (4 * b * e * c + 2 * b * n * t) * y + (b * y * e) ^ 2)
    (d := 4 * b * f * c * y + 2 * (b * y) ^ 2 * e * f)
    (e := a * c ^ 2 + 2 * b * n * t * y * c + (b * y) ^ 2 * (f ^ 2 + n ^ 2))
    hz (by
      unfold a
      simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
      linear_combination hh)).2.1
  apply mul_right_cancel₀ hy
  linear_combination h1 / 4

-- Normalize the three top coefficients and the unused lower
-- coefficients of the quintic together.
set_option maxHeartbeats 500000 in
theorem riccati_top (hz : h.diff z ≠ 0) (hy : y ≠ 0)
    (m : Motion h n x p Y)
    (hk : z ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F c)
    (hp : p - algebraMap ℂ F b * x = (2 - algebraMap ℂ F b) * z)
    (hx : k ^ 2 * (x - z) = algebraMap ℂ F e * z + algebraMap ℂ F f)
    (ht : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F b * algebraMap ℂ F n)
    (hf : b * f = 0) :
    f = 0 ∧ c + (b - 4) * e * y = n ^ 2 ∧ 2 * n * t = 4 * e * c - b * e ^ 2 * y := by
  let i := algebraMap ℂ F
  have hd : z * h.diff z = i y * k ^ 2 * (p - x) := by
    have H := congrArg h.diff hk
    rw [h.diff_sq, h.diff_sub, h.diff_mul, h.diff_const, h.diff_const, m.speed_sq] at H
    unfold i
    linear_combination H / 2
  have he := congrArg h.diff hx
  rw [h.diff_mul, h.diff_sub, h.diff_add, h.diff_mul, h.diff_const, h.diff_const, m.speed_sq,
    zero_mul, zero_add, add_zero, add_comm] at he
  have hr : (k ^ 2) ^ 2 * h.diff x =
      (k ^ 2 * x) ^ 2 + i n ^ 2 * ((k ^ 2) ^ 2 + (2 * i b - 1)) +
      2 * i n * i t * k ^ 2 := by
    rw [m.tilt]
    have h1 := m.nk
    unfold i
    field_simp
    linear_combination 2 * algebraMap ℂ F n * ht
  have HH := scaled_riccati hk (L := p - x) (by rw [sub_add_cancel]; exact hp) hx hd he hr
  have hh := Curve.coeff5 (a := b * e * y + c - 4 * e * y - n ^ 2)
    (b := b * f * y - 5 * f * y)
    (c := 2 * b * c * e * y - b * e ^ 2 * y ^ 2 + 2 * c ^ 2 - 4 * c * e * y -
      2 * c * n ^ 2 - 2 * n * t * y)
    (d := 2 * b * c * f * y - 3 * b * e * f * y ^ 2 - 6 * c * f * y + e * f * y ^ 2)
    (e := b * c ^ 2 * e * y + b * c * e ^ 2 * y ^ 2 - 2 * b * f ^ 2 * y ^ 2 -
      2 * b * n ^ 2 * y ^ 2 + c ^ 3 - c ^ 2 * n ^ 2 - c * e ^ 2 * y ^ 2 -
      2 * c * n * t * y + f ^ 2 * y ^ 2 + n ^ 2 * y ^ 2)
    (f := b * c ^ 2 * f * y + b * c * e * f * y ^ 2 - c ^ 2 * f * y - c * e * f * y ^ 2)
    hz (by
      unfold i at HH
      simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
      linear_combination HH)
  obtain ⟨h₅, h₄, h₃⟩ := hh
  refine ⟨?_, by linear_combination h₅, ?_⟩
  · apply mul_right_cancel₀ hy
    linear_combination (y * hf - h₄) / 5
  apply mul_right_cancel₀ hy
  linear_combination 2 * c * h₅ - h₃

end Tilt

end QS.PressurePlace
