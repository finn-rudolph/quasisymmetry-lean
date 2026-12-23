module

public import QS.Proofs.PlaceSpinLiftDropOrder
import Mathlib.Tactic.LinearCombination

/-! All the equations now hold at a common tuple of coefficients,
including the unrestricted C₄₃ residual. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case}

theorem Data.with_band (l : Data h v x p Y e j t .seven)
    (hb : v (k⁻¹ ^ (2 : ℤ) * eval (jet h x p Y e) Drop.band) ≤ 1) :
    ∃ c, Data h v x p Y c j t .seven ∧ eval (jet h x p Y c) exactN = 0 ∧
      v (k⁻¹ ^ (2 : ℤ) * eval (jet h x p Y c) Drop.band) ≤ 1 := by
  obtain ⟨c,hc,hn,he⟩ := extend l.rows
  refine ⟨c,⟨hc,l.hj,l.ht,l.hg,?_,?_,?_,l.spin⟩,hn,?_⟩
  · rw [← he 27 (by decide),← he 25 (by decide),← he 26 (by decide)]
    exact l.gap
  · rw [← he 2 (by decide)]; exact l.tilt
  · rw [← he 2 (by decide)]; exact l.speed
  · rw [← change_slots he Drop.band_small]; exact hb

theorem Coeff.seventh (m : Coeff h v x p Y e j t .seven X P U) :
    25 * (args e j t X P U 8) = 32 := by
  have hx := m.tilt_eq
  rw [Case.speed] at hx
  change 25*X = 32
  linear_combination 16*hx

end
end QS.PressurePlace.LiftJet.Spin
