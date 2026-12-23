module

public import QS.Defs.QuasisymmetricFilling

@[expose] public section

namespace QS

/-- For a given circle and rotation the preferred marking gives helicity ±(1,0)
on varying surfaces and a choice of first-angle phase on constant surfaces.
See `statements/QuasisymmetricMarking.md`. -/
def QuasisymmetricMarking : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ),
    IsQuasisymmetricFilling U Γ B p s →
      ∀ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r →
        IsRotationSymmetry U Γ B s (s '' (U \ Γ)) o e →
          (∀ t ∈ s '' (U \ Γ), ¬ HasConstantStrength (leaf (U \ Γ) s t) B →
            HasPreferredHelicity (leaf (U \ Γ) s t) B s o e r) ∧
          (∀ t ∈ s '' (U \ Γ), HasConstantStrength (leaf (U \ Γ) s t) B →
            HasPreferredPhase (leaf (U \ Γ) s t) B s o e r)

end QS
