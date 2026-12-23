module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

/-- A rotation preserving the field and the leaves acts by one primitive
translation throughout the chosen joint family.
See `statements/RotationIsTranslation.md`. -/
def RotationIsTranslation : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I →
    ∀ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s I X →
    ∀ o e : E3, ‖e‖ = 1 → IsRotationSymmetry V ∅ B s I o e →
      ∃ M N : ℤ, IsFamilyTranslation V B s I X M N (rotatePoint o e) (rotationField o e)

end QS
