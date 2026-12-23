module

public import QS.Defs.Marking
public import QS.Defs.Rotation

@[expose] public section

namespace QS

/-- For any circle and rotation supplied by `AngularRigidity`, each leaf admits
the preferred marking. Every primitive phase agrees with linking up to sign,
giving helicity ±(1,0) in that marking.
See `statements/PreferredHelicity.md`. -/
def PreferredHelicity : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r → IsRotationSymmetry U Γ B s I o e →
        ∀ t ∈ I, HasPreferredHelicity (leaf (U \ Γ) s t) B s o e r

end QS
