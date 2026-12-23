module

public import QS.Defs.Rotation

@[expose] public section

namespace QS

/-- The axis of an angular filling is a circle. Every rotation about the normal
through its centre preserves the domain, the field and each given torus.
See `statements/AngularRigidity.md`. -/
def AngularRigidity : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∃ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r ∧ IsRotationSymmetry U Γ B s I o e

end QS
