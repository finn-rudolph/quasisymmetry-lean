module

public import QS.Defs.Moments

@[expose] public section

namespace QS

/-- Periodicity of all four functions, including m, forces x and y to vanish
for all real coefficients in the two moment equations.
See `statements/PeriodicMomentRigidity.md`. -/
def PeriodicMomentRigidity : Prop :=
  ∀ (L E g lam C α β p₀ p₁ p₂ p₃ : ℝ) (w x y m : ℝ → ℝ),
    IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃ w x y m →
      ∀ s : ℝ, x s = 0 ∧ y s = 0

end QS
