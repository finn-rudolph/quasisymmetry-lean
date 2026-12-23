module

public import QS.Defs.FillingExamples
public import QS.Defs.QuasisymmetricFilling

@[expose] public section

namespace QS

open FillingExample

/-- In the varying-pressure example every label in (0, 1/4) is attained and
strength varies on every level, so every cutoff in this interval works.
See `statements/InnerFilling.md`. -/
def InnerFilling_witness : Prop :=
  ∀ p₀ : ℝ, IsQuasisymmetricFilling U Γ varying (pressure p₀) s ∧
    s '' (U \ Γ) = I ∧
    ∀ t ∈ s '' (U \ Γ), ¬ HasConstantStrength (leaf (U \ Γ) s t) varying

end QS
