module

public import QS.Defs.FillingExamples
public import QS.Defs.QuasisymmetricFilling

@[expose] public section

namespace QS

open FillingExample

/-- The varying-pressure example has a smooth strength profile on each surface
and a nonzero pressure gradient off the axis.
See `statements/FillingBand.md`. -/
def FillingBand_witness : Prop :=
  ∀ p₀ : ℝ, IsQuasisymmetricFilling U Γ varying (pressure p₀) s ∧
    ∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0

end QS
