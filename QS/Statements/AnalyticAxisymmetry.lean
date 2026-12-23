module

public import QS.Defs.NestedEquilibrium
public import QS.Defs.RegularBand
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace QS

/-- Axisymmetry of an analytic field with a smooth label
(`statements/AnalyticAxisymmetry.md`). Let the field be analytic on the solid, with a smooth
label. If the field is quasisymmetric on the flux surfaces of a nonempty open interval of
labels, then it commutes with a rotation field on the solid. Nothing is claimed about the
axis, the solid or the flux surfaces. -/
def AnalyticAxisymmetry : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsNestedEquilibrium U Γ B p s → AnalyticOnNhd ℝ B U → IsBandInterval (s '' (U \ Γ)) I →
      (∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) → IsAxisymmetric U B

end QS
