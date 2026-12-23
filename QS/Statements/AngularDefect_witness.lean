module

public import QS.Defs.ActionAverage
public import QS.Defs.FillingExamples
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- Two fillings with explicit extended actions. One has zero speed throughout.
The other has a varying parallel current coefficient on each leaf.
See `statements/AngularDefect.md`. -/
def AngularDefect_witness : Prop :=
  ∀ p₀ : ℝ,
    IsAngularFilling U Γ resonant (fun _ => p₀) s I ∧
    IsExtendedAngularAction U Γ resonant s I
      (rotatePoint 0 north) (cross north) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
    IsAngularFilling U Γ varying (pressure p₀) s I ∧
    IsExtendedAngularAction U Γ varying s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 1) (fun _ => -1) ∧
    (∀ x ∈ U \ Γ, gradient (pressure p₀) x ≠ 0) ∧
    ∀ t ∈ I, ∃ x ∈ leaf (U \ Γ) s t, ∃ y ∈ leaf (U \ Γ) s t,
      parallelCurrentCoeff varying x ≠ parallelCurrentCoeff varying y

end QS
