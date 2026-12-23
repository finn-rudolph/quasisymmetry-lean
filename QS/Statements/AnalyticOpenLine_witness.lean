module

public import QS.Statements.AnalyticOpenLine
public import QS.Defs.FillingExamples
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace QS

open Filter Topology FillingExample

/-- The witness of `QS.AnalyticOpenLine` (`statements/AnalyticOpenLine.md`, Witness).
The varying-pressure filling with the label `σ = h ∘ s`, which is smooth and not analytic,
satisfies all hypotheses of the theorem: some field line is not closed, and the label `1/8`
is attained and is an accumulation point of quasisymmetric labels. The pressure gradient
does not vanish off the axis. -/
def AnalyticOpenLine_witness : Prop :=
  let h := fun t : ℝ => t + expNegInvGlue (t - 1 / 8)
  let σ := h ∘ s
  ∀ p₀ : ℝ, IsNestedEquilibrium U Γ varying (pressure p₀) σ ∧ AnalyticOnNhd ℝ varying U ∧
    ¬ AnalyticOnNhd ℝ σ (U \ Γ) ∧ (∃ x ∈ U, ¬ OnClosedLine U varying x) ∧
    (1 / 8 : ℝ) ∈ σ '' (U \ Γ) ∧ AccPt (1 / 8 : ℝ) (𝓟 (quasisymmetricLabels U Γ varying σ)) ∧
    ∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0

end QS
