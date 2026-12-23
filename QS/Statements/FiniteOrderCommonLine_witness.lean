module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

/-- The vacuum collar has agreement on the lower side and a join of order one.
See `statements/FiniteOrderCommonLine.md`. -/
def FiniteOrderCommonLine_witness : Prop :=
  ∃ (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3),
    FrontierSetting V B (fun _ => 0) s I X M N Φ Z o e 0 ∧
    MatchesRotationOn V s (I ∩ Set.Iio 0) Z o e ∧
    (∀ x ∈ V, angularPairing B Z x = 0) ∧ (∀ x ∈ leaf V s 0, strengthSq B x = 1) ∧
    HasFluxStrengthJet B X 0 0 ∧ ¬ HasFluxStrengthJet B X 0 1

end QS
