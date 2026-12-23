module

public import QS.Statements.ParticularAlgebraicity
import QS.Proofs.ParticularAlgPositive

open QS QS.ParticularAlg QS.PressureRowModel

public theorem QS.ParticularAlgebraicity.proof : QS.ParticularAlgebraicity := by
  intro d J hj hr hm hp h4 hf
  obtain ⟨U, hu, hne, ho, hc, hk, hg⟩ := subarc hj hr hm
  have hru := regular_restrict hr hu ho
  have h4u := p4_restrict hu h4
  have hu' : d.AnalyticOn U ∧ ∀ s ∈ U, d.LowerAlgebraicAt s := by
    rcases hg with hpos | hz
    · have ha := Rows.regular_analytic hru h4u hpos
      exact ⟨ha, fun s hs => regular_algebraic
        ⟨hc, hru, hs, hk, hpos, particular_restrict hu hp, h4u, ha⟩ (trig_restrict hu hf)⟩
    · have hR := ratesOn_of_riccatiOn hru h4u.1
      exact ⟨zero_analytic hru hR hz, fun _ hs => zero_algebraic hru hR hz hs⟩
  refine ⟨?_, U, hu, hne, ho, hc, hk, hg, hu'⟩
  intro ha
  obtain ⟨s, hs⟩ := hne
  exact propagate hj hr hm ha (hu hs) (hu'.2 s hs)
