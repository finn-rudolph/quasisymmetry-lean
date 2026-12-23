module

public import QS.Statements.AnalyticRigidity
public import QS.Defs.FillingExamples

@[expose] public section

namespace QS

open Filter Topology FillingExample

/-- The witness of `QS.AnalyticRigidity` (`statements/AnalyticRigidity.md`, Witness).
For every `p₀` the varying-pressure filling satisfies all hypotheses of the theorem, and its
pressure gradient does not vanish off the axis. -/
def AnalyticRigidity_witness : Prop :=
  ∀ p₀ : ℝ, IsNestedEquilibrium U Γ varying (pressure p₀) s ∧ AnalyticOnNhd ℝ varying U ∧
    AnalyticOnNhd ℝ s (U \ Γ) ∧
    (∃ t₀ ∈ s '' (U \ Γ), AccPt t₀ (𝓟 (quasisymmetricLabels U Γ varying s))) ∧
    ∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0

end QS
