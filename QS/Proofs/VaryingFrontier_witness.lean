module

public import QS.Statements.VaryingFrontier_witness
import QS.Proofs.FamilyTranslation_witness
import QS.Proofs.IsodynamicContinuation_witness
import QS.Proofs.RotationExampleFillings

namespace QS

open FillingExample RotationExample

public theorem VaryingFrontier_witness.proof : VaryingFrontier_witness := by
  intro p₀
  obtain ⟨band, X, tr, phase⟩ := FamilyTranslation_witness.proof p₀
  obtain ⟨_, qs, unit, _⟩ := IsodynamicContinuation_witness.proof p₀
  have matchOn : ∀ D, MatchesRotationOn (U \ Γ) s D (cross north) 0 north := by
    intro D t _ x _
    rw [rotationField, sub_zero]
  refine ⟨X, fun t ht => ⟨⟨band, qs, tr, unit, ht, .inl (matchOn _)⟩,
    matchOn _, matchOn _, ?_⟩⟩
  obtain ⟨b, hb⟩ := phase t ht
  have chart := tr.family.chart t ht
  have rep : IsPrimitiveRepresentation (leaf (U \ Γ) s t) resonant s (X t) 1 0 b :=
    ⟨chart, hb⟩
  obtain ⟨x, hx, y, hy, hne⟩ := exists_strengthSq_ne rep
  rw [← chart.range_eq] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  intro jet
  exact hne (by simpa only [iteratedDeriv_zero] using jet 0 le_rfl u w)

end QS
