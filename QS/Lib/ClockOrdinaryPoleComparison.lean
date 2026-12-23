module

public import QS.Lib.ClockOrdinaryPoleCombo
public import QS.Lib.ClockOrdinaryPoleComboCheck
public import QS.Lib.ClockOrdinaryPoleLinearCheck
public import QS.Lib.ClockOrdinaryPoleSignedCheck
public import QS.Lib.ClockOrdinaryPoleCorrections
import Mathlib.Tactic.Ring

/-! Use the common leading balance once, then read the required
coefficient table or cancel the polar terms with the correct F. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

variable {u : Curve} {v : Place}

/-- Split after excluding the steep faces. -/
theorem split_pole (h : OrdinaryPole u v) :
    (∃ r, Middle u v 0 r 0 ∧ r^2 = -1/4) ∨ ∃ r y, LinearTilt u v r y := by
  obtain ⟨x,r,y,hg⟩ := h.middle Signed.Row.verified Signed.Combo.verified
  rcases h.residue_x (Chart.X hg) with hx|hx
  · change x = 0 at hx
    subst x
    obtain ⟨hr,hy⟩ := Middle.fast hg
    subst y
    exact Or.inl ⟨r,hg,hr⟩
  change x = _ at hx
  subst x
  exact Or.inr ⟨r,y,hg⟩

theorem table (h : OrdinaryPole u v)
    (ha : ¬ u.present 1 1) (hb : u.B = 0) (hc : u.C₂₁ = 0) :
    u.OrdinaryTable := by
  rcases h.split_pole with ⟨r,g,hr⟩|⟨r,y,g⟩
  · obtain ⟨a,ht,he⟩ := fast_second g hr
    have hh := (fast_real ht he).2
    exact ⟨hb,hc,Or.inl ⟨hh,fast_third g hr hb hc hh⟩⟩
  exact Linear.table g Linear.verified ha hb hc

theorem partner (h : OrdinaryPole u v)
    (hf : u.Full) :
    u.AtPole v := by
  obtain ⟨_,_,ht⟩ := hf (Classical.choice u.infinity)
  have hc := ht.toCoeff
  rcases h.split_pole with ⟨r,g,hr⟩|⟨r,y,g⟩
  · obtain ⟨a,hj,he⟩ := fast_second g hr
    obtain ⟨hb,hh⟩ := fast_real hj he
    have hm := hc.real_C (u.real_g.mpr hb)
    exact ⟨hb,hm,-1/2,1,Or.inl ⟨⟨hh,fast_third g hr hb hm hh⟩,rfl,rfl⟩,hj.cancel h hr⟩
  obtain ⟨hs,ho,he,a,_,hm⟩ := Linear.obtain_rows g Linear.verified
  rcases ho with ⟨hr,rfl⟩|⟨hr,rfl⟩|⟨hr,hy⟩
  · exact (Linear.negative_false hc hr hm).elim
  · obtain ⟨hb,hj⟩ := linear_first g hs hr he
    exact ⟨hb,hc.real_C (u.real_g.mpr hb),20/583,0,
      Or.inr ⟨Linear.positive hb hr hm he,rfl,rfl⟩,hj.cancel h hr⟩
  exact (divergent_false g hs hr hy (by rw [he,hy]; ring) hc).elim

end

end QS.ClockCurve.Curve.OrdinaryPole
