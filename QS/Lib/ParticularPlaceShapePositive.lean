module

public import QS.Lib.ParticularPlaceShapeReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {b t e y c : ℂ} {z : F}

open TaylorField PowerSeries
namespace Tilt

theorem real_const (r : ℝ) :
    realToLaurent (algebraMap ℝ ℝ⟦X⟧ r) = algebraMap ℂ ℂ⸨X⸩ (r : ℂ) := by
  rw [realToLaurent_algebraMap, mapR]

theorem real_z {P X : ℝ⟦X⟧}
    (hb : (b.re : ℂ) = b) (nb : b ≠ 2)
    (hp : p - algebraMap ℂ F b * x = (2 - algebraMap ℂ F b) * z)
    (hr : (p : ℂ⸨X⸩) = realToLaurent P) (hx : (x : ℂ⸨X⸩) = realToLaurent X) :
    ∃ Z : ℝ⟦X⟧, (z : ℂ⸨X⸩) = realToLaurent Z := by
  refine ⟨(P - algebraMap ℝ ℝ⟦X⟧ b.re * X) * algebraMap ℝ ℝ⟦X⟧ (2 - b.re)⁻¹, ?_⟩
  have he := congrArg (fun w : F => (w : ℂ⸨X⸩)) hp
  push_cast at he
  rw [map_mul, real_const, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_ofNat,
    map_inv₀, map_sub, map_sub, map_ofNat, map_mul, real_const, ← hr, ← hx, hb]
  have hn := (map_ne_zero (algebraMap ℂ ℂ⸨X⸩)).mpr (sub_ne_zero.mpr nb.symm)
  rw [map_sub, map_ofNat] at hn
  rw [show (p : ℂ⸨X⸩) - algebraMap ℂ ℂ⸨X⸩ b * (x : ℂ⸨X⸩) =
    (2 - algebraMap ℂ ℂ⸨X⸩ b) * (z : ℂ⸨X⸩) from he]
  field_simp

theorem y_positive {K Z : ℝ⟦X⟧} {m : ℝ}
    (hn : m ≠ 0) (he : (e.re : ℂ) = e)
    (hr : (k : ℂ⸨X⸩) = realToLaurent K) (hz : (z : ℂ⸨X⸩) = realToLaurent Z)
    (hc : e ^ 2 * c = (m : ℂ) ^ 2)
    (hk : z ^ 2 = algebraMap ℂ F y * k ^ 2 - algebraMap ℂ F c) : y ≠ -1 / 9 := by
  rintro rfl
  have ht : 9 * algebraMap ℂ F e ^ 2 * z ^ 2 + algebraMap ℂ F e ^ 2 * k ^ 2 +
      9 * algebraMap ℂ F (m : ℂ) ^ 2 = 0 := by
    have hu := congrArg (algebraMap ℂ F) hc
    rw [map_mul, map_pow, map_pow] at hu
    rw [hk, map_div₀, map_neg, map_one, map_ofNat]
    linear_combination -9 * hu
  have hs : 9 * algebraMap ℝ ℝ⟦X⟧ e.re ^ 2 * Z ^ 2 + algebraMap ℝ ℝ⟦X⟧ e.re ^ 2 * K ^ 2 +
      9 * algebraMap ℝ ℝ⟦X⟧ m ^ 2 = 0 := by
    apply realToLaurent_injective
    simp only [map_add, map_mul, map_pow, map_zero, map_ofNat, real_const, he, ← hr, ← hz]
    have h1 := congrArg (fun w : F => (w : ℂ⸨X⸩)) ht
    push_cast at h1
    exact h1
  have h0 := congrArg (constantCoeff (R := ℝ)) hs
  simp only [map_add, map_mul, map_pow, map_zero, map_ofNat, PowerSeries.algebraMap_eq,
    constantCoeff_C] at h0
  nlinarith [sq_nonneg (e.re * constantCoeff Z), sq_nonneg (e.re * constantCoeff K), sq_pos_of_ne_zero hn]

end Tilt

end QS.PressurePlace
