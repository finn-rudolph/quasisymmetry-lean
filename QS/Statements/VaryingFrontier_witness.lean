module

public import QS.Defs.FamilyTranslation
public import QS.Defs.FillingExamples

@[expose] public section

namespace QS

open FillingExample

/-- In the resonant example strength varies on every leaf and both one-sided
matches hold in one family.
See `statements/VaryingFrontier.md`. -/
def VaryingFrontier_witness : Prop :=
  ∀ p₀ : ℝ, ∃ X : ℝ → ℝ × ℝ → E3, ∀ t₀ ∈ I,
    FrontierSetting (U \ Γ) resonant (fun _ => p₀) s I X 1 0
      (rotatePoint 0 north) (cross north) 0 north t₀ ∧
    MatchesRotationOn (U \ Γ) s (I ∩ Set.Iio t₀) (cross north) 0 north ∧
    MatchesRotationOn (U \ Γ) s (I ∩ Set.Ioi t₀) (cross north) 0 north ∧
    ¬ HasFluxStrengthJet resonant X t₀ 0

end QS
