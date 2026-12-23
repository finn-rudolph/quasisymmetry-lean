module

public import QS.Lib.IndependentClockExclusionMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.IntermediateField

/-! Eliminate the small factors without dividing by a derivative.
Use the W minor if W attains the weight, and the w minor otherwise. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

variable {w : Window}

theorem Good.line (h : w.Good) :
    w.Small (A w.u.p w.u.h*w.u.W + B w.u.p w.u.h*w.u.w) (w.weight+w.s) := by
  have hl : w.m ≤ w.weight := le_max_left _ _
  have hu : 4*w.s - 2*(2+w.m) ≤ w.weight := le_max_right _ _
  have he := h.residual.deriv.sub (h.residual.mul h.ell_g)
  have ha := he.add ((h.DW.num 10).mono (by linarith))
  have hb := ha.add ((h.DX.num 13).mono (by linarith))
  have hc := hb.sub (((h.Ks.error.mul h.wg).num 2).mono (by push_cast; linarith))
  have hd (n : ℕ) [n.AtLeastTwo] : derivative ℂ (OfNat.ofNat n:Ser) = 0 := by
    rw [← map_ofNat c n]; exact derivative_C _
  rw [map_add,map_sub,derivative_mul,derivative_mul,derivative_mul _ w.u.w,h.Dw,
    derivative_mul (2:Ser),map_neg,hd 10,hd 13,hd 2] at hc
  rw [← A_eq,← B_eq]
  convert hc using 1
  ring

theorem Good.lineD (h : w.Good) :
    w.Small (C w.u.p w.u.h*w.u.W + D w.u.p w.u.h*w.u.w) (w.weight+w.s+w.s) := by
  have hl : w.m ≤ w.weight := le_max_left _ _
  have hu : 4*w.s - 2*(2+w.m) ≤ w.weight := le_max_right _ _
  have he := h.line.deriv
  have ha := he.sub ((h.As.error.mul h.W).mono (by push_cast; linarith))
  have hb := ha.sub ((h.DW.mul h.As.bound).mono (by push_cast; linarith))
  have hc := hb.sub ((h.Bs.error.mul h.wg).mono (by push_cast; linarith))
  rw [map_add,derivative_mul,derivative_mul,h.Dw] at hc
  convert hc using 1
  unfold C D
  ring

theorem Good.Cg (h : w.Good) : w.Grows (C w.u.p w.u.h) (2*w.s) := by
  have ha := h.derivatives.2.sub (h.derivatives.1.num 2)
  exact (h.As.actual.right.mono (by push_cast; linarith)).add
    ((h.As.bound.mul ha).mono (by push_cast; linarith))

theorem Good.Dg (h : w.Good) : w.Grows (D w.u.p w.u.h) (6*w.s) := by
  have hb := (h.derivatives.2.num 2).neg
  exact (h.Bs.actual.right.mono (by push_cast; linarith)).add
    ((h.Bs.bound.mul hb).mono (by push_cast; linarith))

theorem Good.det (h : w.Good) :
    ∃ r z, w.Factor r z ∧ w.Small (R w.u.p w.u.h*z) (7*w.s+r) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hc : (64:Ser)⁻¹ ∈ w.u.d.pairClockField w.u.s := inv_mem (ofNat_mem _ _)
  rcases le_total (4*w.s - 2*(2+w.m)) w.m with e|e
  · refine ⟨_,_,h.big_factor,?_⟩
    have he : w.weight = w.m := max_eq_left e
    have ha := (h.line.mul h.Dg).mono (show w.weight+w.s+6*w.s ≤ 7*w.s+w.m by linarith)
    have hb := (h.lineD.mul h.Bs.bound).mono
      (show w.weight+w.s+w.s+(↑(5:ℕ):ℚ)*w.s ≤ 7*w.s+w.m by push_cast; linarith)
    have hm := (ha.sub hb).scalar hc
    convert hm using 1
    linear_combination (-w.u.W/64)*minor w.u.p w.u.h
  refine ⟨_,_,h.little_factor,?_⟩
  have he : w.weight = 4*w.s - 2*(2+w.m) := max_eq_right e
  have ha := (h.lineD.mul h.As.bound).mono
    (show w.weight+w.s+w.s+(↑(1:ℕ):ℚ)*w.s ≤ 7*w.s+ -2*(2+w.m) by push_cast; linarith)
  have hb := (h.line.mul h.Cg).mono
    (show w.weight+w.s+2*w.s ≤ 7*w.s+ -2*(2+w.m) by linarith)
  convert (ha.sub hb).scalar hc using 1
  linear_combination (-w.u.w/64)*minor w.u.p w.u.h

end
end QS.ClockExclusion.Window
