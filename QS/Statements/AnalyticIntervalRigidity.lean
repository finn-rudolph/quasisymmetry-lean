module

public import QS.Defs.NestedEquilibrium
public import QS.Defs.RegularBand
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace QS

/-- Rigidity from an interval of quasisymmetric surfaces
(`statements/AnalyticIntervalRigidity.md`). Let the field be analytic on the solid and the
label analytic off the axis. If the field is quasisymmetric on the flux surfaces of a
nonempty open interval of labels, then it is quasisymmetric on every flux surface, the axis
is a circle, and the rotations about the normal through its centre preserve the solid, the
field and each flux surface. -/
def AnalyticIntervalRigidity : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsNestedEquilibrium U Γ B p s → AnalyticOnNhd ℝ B U → AnalyticOnNhd ℝ s (U \ Γ) →
      IsBandInterval (s '' (U \ Γ)) I →
        (∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) →
          (∀ t ∈ s '' (U \ Γ), IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) ∧
          ∃ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r ∧
            IsRotationSymmetry U Γ B s (s '' (U \ Γ)) o e

end QS
