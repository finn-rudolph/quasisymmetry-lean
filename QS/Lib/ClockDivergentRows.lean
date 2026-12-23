module

public import QS.Lib.ClockDivergentSlots
public import QS.Lib.ClockDivergentRead
import QS.Lib.ClockDivergentGuards
import QS.Lib.ClockDivergentCubic

/-! Read the actual projected rows at the one Taylor center. The support checks for the lower rows
use their original numbering. -/

public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock Packed IntegerJet Coeffs PressurePlace.DiskWeight Rates
open Cert RowLift Envelope PressurePlace

variable {u : Curve} {w : EndPlace u} {J : IntegerJet w 1 3} {t b : ℂ}

theorem pilots (u : Curve) : eval (pilot u) jet_Q2_0 = 0 ∧
    eval (pilot u) jet_C32_0 = 0 ∧ eval (pilot u) jet_Q3_0 = 0 := by
  have he := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active) u.two_le u.rows
  have ha (p : CPoly) (hh : absence 23 p = true) :
      eval (pilot u) p = eval (jetVars u.d u.s) p := by
    apply eval_match
    intro i hi
    apply pilot_eq
    constructor
    · rintro rfl
      exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp hh 0 (by decide)))
    · rintro rfl
      exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp hh 1 (by decide)))
  exact ⟨(ha _ (by decide +kernel : absence 23 jet_Q2_0 = true)).trans he.q2,
    (ha _ (by decide +kernel : absence 23 jet_C32_0 = true)).trans he.c32,
    (ha _ (by decide +kernel : absence 23 jet_Q3_0 = true)).trans he.q3⟩

namespace Frame

variable (h : Frame J t b)
include h

theorem pilot_zero {l : CPoly} {m : ℕ} (hg : DiskWeight.check m l = true ∧ within 39 l = true)
    (he : eval (pilot u) l = 0) (j : ℕ) (hj : j ≤ 3) :
    Gives (env J t b) (row slots (gapD m) 39 l j) 0 := by
  have hh := (row_fits h.pilot_fits (gapD m) hg.2).get j hj
  rw [IntegerJet.H,pow_one,scaledPilot,← scale_divergent hg.1 (inv_ne_zero u.nk),he,
    mul_zero,J.high (Higher.zero _ _)] at hh
  exact hh

theorem paired (hr : 1/3 < w.index u.k) : Gives (env J t b) leading 0 := by
  have hu := (row_fits h.four_fits (gapD 4) upper.1).get 3 le_rfl
  have hv := (row_fits h.four_fits (gapD 4) upper.2).get 3 le_rfl
  have he := u.c42_charts.2
  have he' := u.c43_charts.2
  rw [IntegerJet.H,pow_one,scaledFour,he] at hu
  rw [IntegerJet.H,pow_one,scaledFour,he'] at hv
  rw [← cubic_drop J hr]
  exact gives_sub hu ((var _ 0).mul hv)

theorem rows (hr : 1/3 < w.index u.k) : Rows (env J t b) :=
  ⟨h.pilot_zero lower.1 (pilots u).1 0 (by decide),
   h.pilot_zero lower.1 (pilots u).1 1 (by decide),
   h.pilot_zero lower.2.1 (pilots u).2.1 2 (by decide),
   h.pilot_zero lower.2.1 (pilots u).2.1 3 le_rfl,
   h.pilot_zero lower.2.2 (pilots u).2.2 2 (by decide),
   h.pilot_zero lower.2.2 (pilots u).2.2 3 le_rfl,
   h.paired hr⟩

end Frame

end QS.ClockCurve.Curve.Divergent
