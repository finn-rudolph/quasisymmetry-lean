module

public import QS.Defs.AngularAction
public import QS.Defs.RotationMatch

@[expose] public section

namespace QS

/-- On an interval of zero phase speed one oriented rotation gives K.
The field is a constant times the azimuthal gradient, and current and dp vanish.
See `statements/ResonantAzimuthal.md`. -/
def ResonantAzimuthal : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ D : Set ℝ, IsBandInterval I D → (∀ t ∈ D, a t = 0) →
            ∃ (o e : E3) (c : ℝ), ‖e‖ = 1 ∧ c ≠ 0 ∧ MatchesRotationOn V s D K o e ∧
              ∀ t ∈ D, A t = c ∧
                (∀ v : ℝ, rotatePoint o e v '' leaf V s t = leaf V s t) ∧
                ∀ x ∈ leaf V s t,
                  let R := rotationField o e x
                  R ≠ 0 ∧ B x = (c / ‖R‖ ^ 2) • R ∧ curl B x = 0 ∧ fderiv ℝ p x = 0

end QS
