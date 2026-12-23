module

public import QS.Statements.AnalyticAxisymmetry
public import QS.Defs.FillingExamples
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace QS

open FillingExample

/-- The witness of `QS.AnalyticAxisymmetry` (`statements/AnalyticAxisymmetry.md`, Witness).
The varying-pressure filling with the label `σ = h ∘ s`, which is smooth and not analytic,
satisfies all hypotheses of the theorem on the interval `J = (0, h (1/4))` of all its
labels. The pressure gradient does not vanish off the axis. -/
def AnalyticAxisymmetry_witness : Prop :=
  let h := fun t : ℝ => t + expNegInvGlue (t - 1 / 8)
  let σ := h ∘ s
  let J := Set.Ioo 0 (h (1 / 4))
  ∀ p₀ : ℝ, IsNestedEquilibrium U Γ varying (pressure p₀) σ ∧ AnalyticOnNhd ℝ varying U ∧
    ¬ AnalyticOnNhd ℝ σ (U \ Γ) ∧ IsBandInterval (σ '' (U \ Γ)) J ∧
    (∀ t ∈ J, IsQuasisymmetricOn (leaf (U \ Γ) σ t) varying σ) ∧
    ∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0

end QS
