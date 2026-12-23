module

public import QS.Defs.CoreAction
public import QS.Defs.CoreRotation
public import QS.Defs.NormalJets

@[expose] public section

namespace QS

/-- On a circle with zero primitive Hessian, agreement with rotation to every
order gives equality with that rotation in a neighbourhood.
See `statements/ZeroHessianRotation.md`. -/
def ZeroHessianRotation : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
          ∀ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r → MatchesRotationToAllOrders Γ K o e →
            (∀ x ∈ Γ, primitiveRank Ψ x = 0) →
              MatchesRotationNearCore U Γ K o e

end QS
