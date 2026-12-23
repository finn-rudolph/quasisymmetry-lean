module

public import QS.Statements.IndependentClockDimension
public import QS.Proofs.IndependentClockDimensionData

/-! The three comparisons suffice for `IndependentClockDimension`. In particular
the transcendence of x in the higher-dimensional case is explicit. -/

public section

namespace QS

open Pressure IndependentClock

theorem IndependentClockDimension.of_comparisons
    (bounds : ∀ {d : PressureData} {J : Set ℝ} {s : ℝ}, Chart d J s →
      NormBound d s ∧ ConicBound d s ∧ ThirdBound d s) :
    IndependentClockDimension := by
  intro d J hr hc s hs h ha
  obtain ⟨p, b, hw, hb, hp⟩ := reduced hc hs ha
  refine ⟨⟨p, b, hw, hb, hp⟩, compare_clocks hw hp _, ?_⟩
  intro hk
  have hc' := chart hr hc hs h ha hk
  obtain ⟨hn, hcon, ht⟩ := bounds hc'
  refine ⟨fun h0 => (hc'.norm_ne h0).elim, ?_⟩
  by_cases hx : IsAlgebraic (base d s) (taylorAt d.x s)
  · obtain ⟨le, hf⟩ := finite_base hr hs h hc'.rates ht hx
    exact Or.inl ⟨(trdeg_finite le hf).trans (trdeg_base hr.transverse hk), le, hf⟩
  · obtain ⟨le, hf⟩ := finite_tilt hr hs h hc'.rates hn hcon hx
    exact Or.inr ⟨(trdeg_finite le hf).trans (trdeg_tilt hr.transverse hk hx), hx, le, hf⟩

end QS
