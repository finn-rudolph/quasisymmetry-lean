module

public import QS.Statements.AnalyticIntervalRigidity
public import QS.Defs.FillingExamples

@[expose] public section

namespace QS

open FillingExample

/-- The witness of `QS.AnalyticIntervalRigidity` (`statements/AnalyticIntervalRigidity.md`,
Witness). For every `p₀` the varying-pressure filling satisfies all hypotheses of the theorem
with the interval `I = (0, 1/4)` of all its labels, and its pressure gradient does not vanish
off the axis. -/
def AnalyticIntervalRigidity_witness : Prop :=
  ∀ p₀ : ℝ, IsNestedEquilibrium U Γ varying (pressure p₀) s ∧ AnalyticOnNhd ℝ varying U ∧
    AnalyticOnNhd ℝ s (U \ Γ) ∧ IsBandInterval (s '' (U \ Γ)) I ∧
    (∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) varying s) ∧
    ∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0

end QS
