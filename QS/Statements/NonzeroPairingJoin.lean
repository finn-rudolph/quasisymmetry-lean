module

public import QS.Defs.AngularAction
public import QS.Defs.RotationMatch

@[expose] public section

namespace QS

/-- At a torus of nonzero pairing, agreement from either side with a fixed
unit rotation extends through a collar, including when phase speed vanishes.
See `statements/NonzeroPairingJoin.md`. -/
def NonzeroPairingJoin : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ o e : E3, ‖e‖ = 1 →
            ∀ D : Set ℝ, IsBandInterval I D → ∀ t₀ ∈ D, A t₀ ≠ 0 →
              (MatchesRotationOn V s (D ∩ Set.Iio t₀) K o e ∨
               MatchesRotationOn V s (D ∩ Set.Ioi t₀) K o e) →
              ∃ E : Set ℝ, IsBandInterval D E ∧ t₀ ∈ E ∧ MatchesRotationOn V s E K o e

end QS
