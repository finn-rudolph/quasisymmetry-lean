module

public import QS.Defs.NestedEquilibrium
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.ClusterPt

@[expose] public section

namespace QS

open Filter Topology

/-- Rigidity from accumulating quasisymmetric surfaces (`statements/AnalyticRigidity.md`).
Let the field be analytic on the solid and the label analytic off the axis. If the labels
of the quasisymmetric flux surfaces accumulate at an attained label, then the field is
quasisymmetric on every flux surface, the axis is a circle, and the rotations about the
normal through its centre preserve the solid, the field and each flux surface. -/
def AnalyticRigidity : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ),
    IsNestedEquilibrium U Γ B p s → AnalyticOnNhd ℝ B U → AnalyticOnNhd ℝ s (U \ Γ) →
      (∃ t₀ ∈ s '' (U \ Γ), AccPt t₀ (𝓟 (quasisymmetricLabels U Γ B s))) →
        (∀ t ∈ s '' (U \ Γ), IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) ∧
        ∃ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r ∧
          IsRotationSymmetry U Γ B s (s '' (U \ Γ)) o e

end QS
