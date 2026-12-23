module

public import QS.Lib.ParticularPlaceCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Comparing coefficients in a meromorphic parameter. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {z : F} {a b c d e : ℂ}

theorem Curve.coeff4 (hz : h.diff z ≠ 0)
    (he : algebraMap ℂ F a * z ^ 4 + algebraMap ℂ F b * z ^ 3 +
      algebraMap ℂ F c * z ^ 2 + algebraMap ℂ F d * z + algebraMap ℂ F e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have hh (t : ℂ) : a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e = 0 := by
    obtain ⟨v, hv, ht⟩ := h.takes hz t
    have hf (s : ℂ) (j : ℕ) := (limit_const v s).mul (ht.pow hv j) hv
    have hu := ((((hf a 4).add (hf b 3)).add (hf c 2)).add
      ((limit_const v d).mul ht hv)).add (limit_const v e)
    rw [he] at hu
    exact hu.unique (limit_zero.mpr (by simp)) hv
  refine ⟨?_, ?_, ?_, ?_, by simpa using hh 0⟩
  · linear_combination (hh 2 + hh (-2) - 4 * hh 1 - 4 * hh (-1) + 6 * hh 0) / 24
  · linear_combination (hh 2 - hh (-2) - 2 * hh 1 + 2 * hh (-1)) / 12
  · linear_combination (16 * hh 1 + 16 * hh (-1) - hh 2 - hh (-2) - 30 * hh 0) / 24
  · linear_combination (8 * hh 1 - 8 * hh (-1) - hh 2 + hh (-2)) / 12

theorem Curve.coeff2 (hz : h.diff z ≠ 0)
    (he : algebraMap ℂ F c * z ^ 2 + algebraMap ℂ F d * z + algebraMap ℂ F e = 0) :
    c = 0 ∧ d = 0 ∧ e = 0 :=
  (Curve.coeff4 (a := 0) (b := 0) (c := c) (d := d) (e := e) hz (by simpa using he)).2.2

end QS.PressurePlace
