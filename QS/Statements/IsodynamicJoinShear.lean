module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

/-- A flux jet through order two forces nonzero shear of the second Boozer row.
See `statements/IsodynamicJoinShear.md`. -/
def IsodynamicJoinShear : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ),
    FrontierSetting V B p s I X M N Φ Z o e t₀ →
    MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e →
    HasFluxStrengthJet B X t₀ 2 →
      let c := fun (v : ℝ × ℝ) (t : ℝ) =>
        let y := X t 0
        inner ℝ (gradient s y) (cross (B y) (fderiv ℝ (X t) 0 v)) / ‖gradient s y‖ ^ 2
      let c₁ := c (1, 0)
      let c₂ := c (0, 1)
      c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀ ≠ 0

end QS
