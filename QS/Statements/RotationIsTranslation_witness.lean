module

public import QS.Defs.FamilyTranslation
public import QS.Defs.FillingExamples

@[expose] public section

namespace QS

open FillingExample

/-- The resonant example has full rotation symmetry with the azimuthal
derivative parallel to the field.
See `statements/RotationIsTranslation.md`. -/
def RotationIsTranslation_witness : Prop :=
  ∀ p₀ : ℝ,
    IsRegularBand (U \ Γ) resonant (fun _ => p₀) s I ∧
    ‖north‖ = 1 ∧ IsRotationSymmetry (U \ Γ) ∅ resonant s I 0 north ∧
    ∃ X : ℝ → ℝ × ℝ → E3, IsJointFamily (U \ Γ) resonant s I X ∧
      ∀ t ∈ I, ∀ u : ℝ × ℝ, fderiv ℝ (X t) u (0, 1) = q (X t u) • resonant (X t u)

end QS
