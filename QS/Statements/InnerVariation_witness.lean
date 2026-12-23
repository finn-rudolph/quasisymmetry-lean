module

public import QS.Defs.FillingExamples
public import QS.Defs.QuasisymmetricFilling

@[expose] public section

namespace QS

open FillingExample

/-- Constant pressure on each level is compatible with a nowhere-zero pressure
gradient off the core.
See `statements/InnerVariation.md`. -/
def InnerVariation_witness : Prop :=
  ∀ p₀ : ℝ,
    IsEquilibrium U varying (pressure p₀) ∧ IsMagneticAxis U Γ varying ∧
    IsFluxLabel U Γ varying s ∧
    (∀ t ∈ s '' (U \ Γ), ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t,
      pressure p₀ x = pressure p₀ y) ∧
    ∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0

end QS
