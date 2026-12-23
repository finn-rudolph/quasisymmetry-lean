module

public import QS.Defs.NestedEquilibrium
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.ClusterPt

@[expose] public section

namespace QS

open Filter Topology

/-- Rigidity when some field line is not closed (`statements/AnalyticOpenLine.md`).
Let the field be analytic on the solid, with a smooth label, and let some point of the solid
lie on no closed field line. If the labels of the quasisymmetric flux surfaces accumulate at
an attained label or at `0`, that is at the axis, then the field is quasisymmetric on every
flux surface, the axis is a circle, and the rotations about the normal through its centre
preserve the solid, the field and each flux surface. -/
def AnalyticOpenLine : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ),
    IsNestedEquilibrium U Γ B p s → AnalyticOnNhd ℝ B U → (∃ x ∈ U, ¬ OnClosedLine U B x) →
      (∃ t₀ ∈ insert 0 (s '' (U \ Γ)), AccPt t₀ (𝓟 (quasisymmetricLabels U Γ B s))) →
        (∀ t ∈ s '' (U \ Γ), IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) ∧
        ∃ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r ∧
          IsRotationSymmetry U Γ B s (s '' (U \ Γ)) o e

end QS
