module

public import QS.Defs.IsodynamicTests

@[expose] public section

namespace QS

/-- At every point of a finite-order isodynamic join with nonzero pairing,
each of the four high-mode coefficients has a nonvanishing mixed derivative.
See `statements/IsodynamicJoinTests.md`. -/
def IsodynamicJoinTests : Prop :=
  ∀ d : IsoJoin, d.Core → d.Orbit → d.a d.t₀ ≠ 0 →
    ∀ c : ℝ, d.Center c → ∀ (α : ℝ → ℝ) (U : Set E3),
      α c ≠ 0 → d.Adapted α U → d.Jets α →
      ∀ j : ℕ, d.ExactOrder α j → ∀ x ∈ d.S, d.Tests α x

end QS
