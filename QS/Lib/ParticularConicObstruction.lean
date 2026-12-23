module

public import QS.Lib.ParticularConicRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a pole of k the Riccati rate excludes a pole of the energy.
The only allowed leading ratios of p to x force the logarithmic derivative
of such a pole to be either zero or a negative multiple of that of k. -/

public section

namespace QS.ParticularConic

open PressurePlace
open scoped WithZero LaurentSeries

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y n : F} {b : ℚ}

private theorem signConflict (hv : IsPlace v) (hb : b = 0 ∨ b = 1 / 2)
    (hx : v x = 1) (h : v (p - (b : F) * x) < 1)
    {q : ℚ} (hq : 0 < q) (he : v (2 * p - (q : F) * (p - x)) < 1) : False := by
  have hc : (2 - q) * b + q ≠ 0 := by rcases hb with rfl | rfl <;> linarith
  have h' := v.map_sub_lt he (valMul_lt (valRat_le hv (2 - q)) h)
  have hid : 2 * p - (q : F) * (p - x) - ((↑(2 - q : ℚ) : F) * (p - (b : F) * x)) =
      (↑((2 - q) * b + q) : F) * x := by push_cast; ring
  rw [hid, v.map_mul, hx, valRat hv hc, mul_one] at h'
  exact lt_irrefl _ h'

private theorem boundedRemainder (hv : IsPlace v) (hvK : 1 < v k) (hx : v x = 1)
    (hp : v p ≤ 1) (hy : v Y ≤ 1) (hn : v n = 1) : v (remainder k x p Y n) ≤ 1 := by
  have h4 : v 4 ≤ 1 := by simpa using valRat_le hv 4
  have hki : v (k⁻¹) ≤ 1 := by
    rw [v.map_inv]
    exact (inv_le_one_of_one_le₀ hvK.le)
  refine v.map_sub_le (valMul (valMul (valMul h4 hn.le) hx.le) hy) ?_
  rw [div_eq_mul_inv, ← inv_pow]
  exact valMul (valMul (valMul h4 hp) (valSq hn.le)) (valSq hki)

/-- Given the power rule at a hypothetical pole, the energy cannot diverge. -/
theorem noEnergyPole (h : Bounds k x p Y n b) (hb : b = 0 ∨ b = 1 / 2)
    (hv : IsPlace v) (hH : 1 < v (energy k x n))
    (hlog : 1 < v k → v (p - x) ≤ 1 →
      ∃ q : ℚ, 0 < q ∧ v (2 * p + remainder k x p Y n / energy k x n -
        (q : F) * (p - x)) < 1) : False := by
  have hvk : 1 < v k := lt_of_not_ge (fun hle => (not_lt_of_ge (h.finite v hv hle)) hH)
  obtain ⟨hx, hp, hy, he⟩ := h.pole v hv hvk
  obtain ⟨q, hq, hs⟩ := hlog hvk (v.map_sub_le hp hx.le)
  have hr : v (remainder k x p Y n / energy k x n) < 1 := by
    rw [v.map_div, div_lt_one₀ (zero_lt_one.trans hH)]
    exact (boundedRemainder hv hvk hx hp hy (h.unit v hv)).trans_lt hH
  apply signConflict hv hb hx he hq
  convert v.map_sub_lt hs hr using 2
  ring

end QS.ParticularConic
