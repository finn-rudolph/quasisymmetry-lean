module

public import QS.Defs.AxialData

@[expose] public section

namespace QS

/-- Strength is constant and pressure is critical on the axis. The pairing is
nonzero on all sufficiently small tori of the punctured solid.
See `statements/AxialStrength.md`. -/
def AxialStrength : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a →
          (∃ F₀ : ℝ, HasAxialStrength Γ B p F₀) ∧
          ∃ t₀ ∈ I, ∀ t ∈ I, t < t₀ → A t ≠ 0

end QS
