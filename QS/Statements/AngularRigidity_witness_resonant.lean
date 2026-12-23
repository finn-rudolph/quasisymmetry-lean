module

public import QS.Defs.FillingExamples
public import QS.Defs.Marking
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- The vacuum example has a preferred joint chart with zero phase speed
on each torus at any constant pressure.
See `statements/AngularRigidity.md`. -/
def AngularRigidity_witness_resonant : Prop :=
  ∀ p₀ : ℝ,
    IsAngularFilling U Γ resonant (fun _ => p₀) s I ∧
    (∀ x ∈ U, curl resonant x = 0) ∧
    IsAxisCircle Γ 0 north 1 ∧ IsRotationSymmetry U Γ resonant s I 0 north ∧
    ∀ t ∈ I, ∃ (X : ℝ × ℝ → E3) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf (U \ Γ) s t) resonant s X 1 0 b ∧
      IsPreferredMarking resonant 0 north 1 X ∧
      ∀ u : ℝ × ℝ, fderiv ℝ X u (0, 1) = q (X u) • resonant (X u)

end QS
