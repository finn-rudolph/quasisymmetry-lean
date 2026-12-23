module

public import QS.Defs.Filling
public import QS.Defs.FillingExamples

@[expose] public section

namespace QS

open FillingExample

/-- With `p = p₀ - 10s` the pressure gradient is nonzero everywhere on the punctured solid.
See `statements/AngularRigidity.md`. -/
def AngularRigidity_witness_varying : Prop :=
  ∀ p₀ : ℝ,
    IsAngularFilling U Γ varying (pressure p₀) s I ∧
    (∀ x ∈ U, curl varying x = !₂[10 * x 1, -10 * x 0, 0]) ∧
    ∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0

end QS
