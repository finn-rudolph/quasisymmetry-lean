module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

/-- An entire unit-strength band with nonvanishing pairing realizes the flat case.
See `statements/FlatFrontier.md`. -/
def FlatFrontier_witness : Prop :=
  ∃ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3),
    FrontierSetting V B p s I X M N Φ Z o e 0 ∧
    (∀ x ∈ V, strengthSq B x = 1 ∧ angularPairing B Z x ≠ 0) ∧
    ∀ n, HasFluxStrengthJet B X 0 n

end QS
