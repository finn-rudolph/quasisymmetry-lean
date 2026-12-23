module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

open scoped ContDiff

/-- Every primitive direction gives a translation preserving B/F and F times
volume, with smooth pairing and speed profiles that never vanish together.
See `statements/FamilyTranslation.md`. -/
def FamilyTranslation : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I →
    ∀ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s I X →
    ∀ M N : ℤ, Nat.Coprime M.natAbs N.natAbs →
      (∃ (Φ : ℝ → E3 → E3) (Z : E3 → E3), IsFamilyTranslation V B s I X M N Φ Z) ∧
      ∀ (Φ : ℝ → E3 → E3) (Z : E3 → E3), IsFamilyTranslation V B s I X M N Φ Z →
        let F := strengthSq B
        let Y := fun x => (F x)⁻¹ • B x
        (∀ x ∈ V, ∀ v : ℝ, s (Φ v x) = s x ∧ fderiv ℝ s x (Z x) = 0 ∧
          fderiv ℝ (Φ v) x (Y x) = Y (Φ v x) ∧
          LinearMap.det (fderiv ℝ (Φ v) x).toLinearMap = F x / F (Φ v x)) ∧
        ∃ A w : ℝ → ℝ, ContDiffOn ℝ ∞ A I ∧ ContDiffOn ℝ ∞ w I ∧
          (∀ x ∈ V, angularPairing B Z x = A (s x) ∧
            cross (B x) (Z x) = w (s x) • gradient s x) ∧
          ∀ t ∈ I, 0 < A t ^ 2 + w t ^ 2

end QS
