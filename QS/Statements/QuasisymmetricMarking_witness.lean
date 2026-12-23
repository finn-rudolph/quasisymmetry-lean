module

public import QS.Defs.FillingExamples
public import QS.Defs.QuasisymmetricFilling

@[expose] public section

namespace QS

open FillingExample

/-- The resonant filling has preferred phases and helicity. A rotational filling
can also have a nowhere-zero force-free multiplier varying away from the core.
See `statements/QuasisymmetricMarking.md`. -/
def QuasisymmetricMarking_witness : Prop :=
  ((∀ p₀ : ℝ, IsQuasisymmetricFilling U Γ resonant (fun _ => p₀) s) ∧
    IsAxisCircle Γ 0 north 1 ∧ IsRotationSymmetry U Γ resonant s (s '' (U \ Γ)) 0 north ∧
    ∀ t ∈ s '' (U \ Γ), ¬ HasConstantStrength (leaf (U \ Γ) s t) resonant ∧
      HasPreferredHelicity (leaf (U \ Γ) s t) resonant s 0 north 1 ∧
      HasPreferredPhase (leaf (U \ Γ) s t) resonant s 0 north 1) ∧
  ∃ (W C : Set E3) (B : E3 → E3) (a : E3 → ℝ) (o e : E3) (r : ℝ) (μ : E3 → ℝ),
    IsQuasisymmetricFilling W C B (fun _ => 0) a ∧
    IsAxisCircle C o e r ∧ IsRotationSymmetry W C B a (a '' (W \ C)) o e ∧
    (∀ x ∈ W, curl B x = μ x • B x ∧ μ x ≠ 0) ∧
    ∃ x ∈ W \ C, ∃ y ∈ W \ C, μ x ≠ μ y

end QS
