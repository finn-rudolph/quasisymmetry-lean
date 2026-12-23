module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

/-- The unit-strength shell agrees with rotation below zero and realizes the
flux jet through order one.
See `statements/IsodynamicJoinGeometry.md`. -/
def IsodynamicJoinGeometry_witness : Prop :=
  ∃ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3),
    FrontierSetting V B p s I X M N Φ Z o e 0 ∧
    MatchesRotationOn V s (I ∩ Set.Iio 0) Z o e ∧
    (∀ x ∈ V, strengthSq B x = 1 ∧ angularPairing B Z x ≠ 0) ∧
    HasFluxStrengthJet B X 0 1

end QS
