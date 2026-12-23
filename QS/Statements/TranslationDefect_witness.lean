module

public import QS.Defs.FamilyTranslation
public import QS.Defs.FillingExamples

@[expose] public section

namespace QS

open FillingExample

/-- Translation of the first angle in the resonant example gives nonzero σ
somewhere on every leaf.
See `statements/TranslationDefect.md`. -/
def TranslationDefect_witness : Prop :=
  ∀ p₀ : ℝ,
    IsRegularBand (U \ Γ) resonant (fun _ => p₀) s I ∧
    ∃ (X : ℝ → ℝ × ℝ → E3) (Φ : ℝ → E3 → E3) (Z : E3 → E3),
      IsFamilyTranslation (U \ Γ) resonant s I X 0 1 Φ Z ∧
      ∀ t ∈ I, ∃ x ∈ leaf (U \ Γ) s t, translationSigma resonant Z x ≠ 0

end QS
