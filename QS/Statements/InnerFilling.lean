module

public import QS.Defs.QuasisymmetricFilling

@[expose] public section

namespace QS

/-- If strength varies below an attained cutoff, the strict sublevel together
with the axis is an angular filling on that part of the original label interval.
See `statements/InnerFilling.md`. -/
def InnerFilling : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ),
    IsQuasisymmetricFilling U Γ B p s →
      ∀ t₁ ∈ s '' (U \ Γ),
        (∀ t ∈ s '' (U \ Γ), t < t₁ → ¬ HasConstantStrength (leaf (U \ Γ) s t) B) →
          IsAngularFilling (Γ ∪ {x ∈ U \ Γ | s x < t₁}) Γ B p s (s '' (U \ Γ) ∩ Set.Iio t₁)

end QS
