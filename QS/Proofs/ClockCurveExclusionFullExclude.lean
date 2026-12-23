module

public import QS.Proofs.ClockCurveExclusionSpin

/-! Exclude the full-speed divergent case with or without an early pair. -/

public section

namespace QS.ClockCurve.Curve

open scoped ComplexConjugate

variable {u : Curve}

theorem Full.exclude (h : u.Full) : False := by
  by_cases ha : u.present 1 1 ∨ u.present 2 2
  · obtain ⟨r',L',hc⟩ := h.shared ha
    have ht := hc.chart hc.clean
    by_cases hg : conj u.g = u.g
    · exact ht.real_filter (u.real_g.mp hg) (hc.coeff.real_C hg)
    exact ht.nonreal_filter hg
  obtain ⟨_,_,hc⟩ := h (Classical.choice u.infinity)
  have h₁ : ¬ u.present 1 1 := fun hh => ha (.inl hh)
  have h₂ : ¬ u.present 2 2 := fun hh => ha (.inr hh)
  have ho := h.regular.clean u.finite_bounds fun _ _ he => (h₁ he.1).elim
  exact h.filter ⟨h₁,h₂,mt hc.toCoeff.paired.mpr h₂⟩ h.regular ho
    (h.regular.G_ord u.finite_bounds)

end QS.ClockCurve.Curve
