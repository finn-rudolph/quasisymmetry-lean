module

public import QS.Proofs.MixedArcField
import QS.Proofs.MixedArcFastTest
import QS.Proofs.MixedArcSlowTest
import Mathlib.Tactic.NormNum

/-! A moving system cannot lie on an algebraic curve. The proof uses a valuation trivial on ℝ(i)
with ord(w) = -1. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

theorem no_curve {D : K → K} {I w iw m f x y : K} {c : Profile}
    (hC : IsComplexConstants D I) (h : IsMovingArc D c w iw m f x y)
    (he : c.e ≠ 0) (hv : 0 < c.higher 0 4) (hx0 : x ≠ 0)
    (hm : IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) m)
    (hx : IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) x)
    (hy : IsAlgebraic (IntermediateField.adjoin ℝ ({I,w} : Set K)) y) : False := by
  have hw := left_ne_zero_of_mul_eq_one h.inv
  have hdw : D w ≠ 0 := by rw [h.dw]; exact mul_ne_zero (mul_ne_zero two_ne_zero hw) hx0
  have htr : Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) w := fun h =>
    hdw (hC.deriv_eq_zero_of_isAlgebraic h)
  obtain ⟨L, hfg, hi, hwL, hmL, hxL, hyL, hfL, hcl, ha⟩ := curve_field hC h he hm hx hy
  obtain ⟨ord, ho, hk, hw'⟩ := exists_order_pole htr
  obtain ⟨u, θ, σ, hp⟩ := exists_power_rule hC.deriv hC.I_sq hC.deriv_I hi hfg hcl
    hwL hdw ha ho hk ⟨w, hwL, hw, by rw [hw']; norm_num⟩
  let v : Place K := ⟨D, hC.deriv, L, I, ord, ho, hk, u, θ, σ, hp⟩
  have p : Pole v c w iw m f x y := ⟨h, he, hv, ⟨hw,hw'⟩, hwL, hmL, hfL, hxL, hyL⟩
  exact (le_or_gt v.θ 0).elim p.slow_false p.regular_false

end
end QS.RankMixed.MixedArc
