module

public import QS.Defs.AngularAction
public import QS.Defs.RotationJets

@[expose] public section

namespace QS

/-- At a regular torus of zero pairing, flat agreement with a fixed unit rotation
gives equality on a two-sided collar, with no condition on nearby pairing zeros.
See `statements/ZeroPairingJoin.md`. -/
def ZeroPairingJoin : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ o e : E3, ‖e‖ = 1 →
            ∀ D : Set ℝ, IsBandInterval I D → ∀ t₀ ∈ D, A t₀ = 0 →
              MatchesRotationToAllOrders (leaf V s t₀) K o e →
              ∃ E : Set ℝ, IsBandInterval D E ∧ t₀ ∈ E ∧ MatchesRotationOn V s E K o e

end QS
