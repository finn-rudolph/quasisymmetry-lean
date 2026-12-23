module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

/-- On an open subinterval where the generators agree, rotation preserves
the field and each leaf and equals the translation at every time.
See `statements/SymmetryOfMatch.md`. -/
def SymmetryOfMatch : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I →
    ∀ (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3),
    IsFamilyTranslation V B s I X M N Φ Z →
    ∀ o e : E3, ‖e‖ = 1 →
    ∀ E : Set ℝ, IsBandInterval I E → MatchesRotationOn V s E Z o e →
      IsRotationSymmetry {x ∈ V | s x ∈ E} ∅ B s E o e ∧
      ∀ v : ℝ, Set.EqOn (Φ v) (rotatePoint o e v) {x ∈ V | s x ∈ E}

end QS
