module

public import QS.Lib.ParticularPlaceBoundTest

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {V T : ℂ}

open Face Rows

theorem Motion.jet_small (m : Motion h n x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hl : v (p - x) ≤ 1) {f : F} (hf : v f ≤ 1) (i : ℕ) :
    HasLimit v (h.diff^[i+1] f) 0 := by
  apply limit_zero.mpr
  induction i with
  | zero => exact m.small_deriv hv hk hl hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact m.small_deriv hv hk hl ih.le

theorem Motion.fixed_chart (m : Motion h (u 2) x p Y) (hv : IsPlace v) (hk : 1 < v k)
    (hl : v (p - x) ≤ 1)
    (hx : HasLimit v x (J * u 2)) (hp : HasLimit v p (J * u 2 * V))
    (hy : HasLimit v Y T) :
    Chart v k⁻¹ k⁻¹ fixedW flat (jet h x p Y u)
      (amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0) := by
  have ht := limit_zero.mp (limit_inv_pole hk)
  refine ⟨hv, inv_ne_zero m.nk, inv_ne_zero m.nk, ht, ht, fun i => ?_⟩
  have hP := m.jet_small hv hk hl (hp.reg hv)
  have hT := m.jet_small hv hk hl (hy.reg hv)
  match i with
  | 0 => simpa [cap, fixedW, weight, flat, jet, amplitudes] using limit_inv_mul v m.nk
  | 1 => simpa [cap, fixedW, weight, flat, jet, amplitudes] using limit_mul_inv v m.nk
  | 2 | 3 => simp [cap, fixedW, weight, flat, jet, amplitudes, HasLimit]
  | 4 => simpa [cap, fixedW, weight, flat, jet, amplitudes] using hx
  | 5 => simpa [cap, fixedW, weight, flat, jet, amplitudes] using hp
  | 12 => simpa [cap, fixedW, weight, flat, jet, amplitudes] using hy
  | 6 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hP 0
  | 7 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hP 1
  | 8 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hP 2
  | 9 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hP 3
  | 10 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hP 4
  | 11 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hP 5
  | 13 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hT 0
  | 14 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hT 1
  | 15 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hT 2
  | 16 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hT 3
  | 17 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hT 4
  | 18 => simpa [cap, fixedW, weight, flat, jet, amplitudes, rise] using hT 5
  | 19 | 20 | 21 | 22 | 23 | 24 => simp [cap, jet, amplitudes, HasLimit]
  | i + 25 =>
    have hi : ¬i + 25 < 19 := by omega
    simp only [cap, hi, ↓reduceIte, zpow_zero, one_mul]
    exact limit_const v (u (i + 25))

end QS.PressurePlace
