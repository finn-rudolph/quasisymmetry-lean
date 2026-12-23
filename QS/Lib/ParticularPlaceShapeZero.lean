module

public import QS.Lib.ParticularPlaceShapeCoeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {z : F} {b c e f y t M : ℂ}

namespace Tilt

theorem shape_zero (h : Curve F k) (fd : FiniteData n k x p Y)
    (hk : z ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F c)
    (hx : k ^ 2 * (x - z) = algebraMap ℂ F e * z) : e ^ 2 * c = n ^ 2 := by
  obtain ⟨v, hv, hl⟩ := h.takes h.diff_k_ne 0
  obtain ⟨j, _, hj, hK, _⟩ := fd.zero hv (limit_zero.mp hl)
  have h1 := hl.pow hv 2
  have hz := ((limit_const v y).mul h1 hv).sub (limit_const v c)
  rw [← hk] at hz
  have he := ((h1.add (limit_const v e)).pow hv 2).mul hz hv
  rw [← mul_pow, show (k ^ 2 + algebraMap ℂ F e) * z = k ^ 2 * x by linear_combination -hx] at he
  have h2 := he.unique (hK.pow hv 2) hv
  rw [mul_pow j, hj] at h2
  linear_combination -h2

theorem shape (m : Motion h n x p Y) (fd : FiniteData n k x p Y) (hy : y ≠ 0)
    (hk : z ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F c)
    (hp : p - algebraMap ℂ F b * x = (2 - algebraMap ℂ F b) * z)
    (hx : k ^ 2 * (x - z) = algebraMap ℂ F e * z + algebraMap ℂ F f)
    (ht : k ^ 2 * (Y - algebraMap ℂ F t) = algebraMap ℂ F b * algebraMap ℂ F n)
    (hg : p ^ 2 + Y ^ 2 - 4 * algebraMap ℂ F y * k ^ 2 = algebraMap ℂ F M) :
    k ^ 2 * (x - z) = algebraMap ℂ F e * z ∧ e ^ 2 * c = n ^ 2 ∧
    c + (b - 4) * e * y = n ^ 2 ∧ 2 * n * t = 4 * e * c - b * e ^ 2 * y := by
  have hz := h.diff_quadratic (N := y / 2) (c := -c) (f := z) m.nk (by simp [hy]) (by
    rw [map_div₀, map_ofNat, map_neg]
    linear_combination hk)
  obtain ⟨rfl, h₁, h₂⟩ := riccati_top hz hy m hk hp hx ht (norm_cubic hz hy hk hp hx ht hg)
  rw [map_zero, add_zero] at hx
  exact ⟨hx, shape_zero h fd hk hx, h₁, h₂⟩

end Tilt

end QS.PressurePlace
