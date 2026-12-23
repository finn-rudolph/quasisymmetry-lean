module

public import QS.Defs.QuasisymmetricFilling
public import QS.Defs.RegularBand

@[expose] public section

namespace QS

/-- The same rotation preserving the field and prescribed surfaces on an open
subinterval extends to the whole regular band, even across isodynamic levels.
See `statements/IsodynamicContinuation.md`. -/
def IsodynamicContinuation : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I →
      (∀ t ∈ I, IsQuasisymmetricOn (leaf V s t) B s) →
        ∀ o e : E3, ‖e‖ = 1 →
          ∀ D : Set ℝ, IsBandInterval I D →
            IsRotationSymmetry {x ∈ V | s x ∈ D} ∅ B s D o e →
              IsRotationSymmetry V ∅ B s I o e

end QS
