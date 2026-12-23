module

public import QS.Lib.ParticularPlaceFiniteData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {s b : ℂ} {f : F}

theorem FiniteData.affine (a : FiniteData n k x p Y) (m : Motion h n x p Y)
    (hs : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k →
      v (k ^ 2 * (Y - algebraMap ℂ F s)) ≤ 1) :
    ∃ b : ℂ, k ^ 2 * (Y - algebraMap ℂ F s) = algebraMap ℂ F b * algebraMap ℂ F n := by
  obtain ⟨c, hc⟩ := h.constant (f := k ^ 2 * (Y - algebraMap ℂ F s)) (by
    intro v hv
    rcases le_or_gt (v k) 1 with hk | hk
    · rw [mul_sub]
      exact v.map_sub_le (a.regular hv hk).2.1 (reg_mul (reg_pow hk 2) (hv.const_le _))
    exact hs v hv hk)
  exact ⟨c / n, by rw [hc, ← map_mul, div_mul_cancel₀ _ m.nn]⟩

theorem Curve.constant_four (h : Curve F k) (hf : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → v f ≤ 1) :
    ∃ c : ℂ, f = 4 * algebraMap ℂ F c := by
  obtain ⟨c, hc⟩ := h.constant hf
  exact ⟨c / 4, by rw [hc, map_div₀, map_ofNat]; ring⟩

theorem Curve.diff_quadratic {N c : ℂ} (h : Curve F k) (hk : k ≠ 0) (hn : N ≠ 0)
    (he : f ^ 2 = 2 * algebraMap ℂ F N * k ^ 2 + algebraMap ℂ F c) : h.diff f ≠ 0 := by
  intro hf
  have e := congrArg h.diff he
  have hd : h.diff 2 = 0 := by simpa only [map_ofNat] using h.diff_const 2
  simp [h.diff_add, h.diff_mul, h.diff_sq, h.diff_const, hf, hd, h.diff_k_ne, hk, hn] at e

end QS.PressurePlace
