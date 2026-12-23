module

public import QS.Defs.FillingExamples
public import QS.Defs.RegularBand

@[expose] public section

namespace QS

open FillingExample

/-- In the resonant example, all shears of the marking in a smooth family
give the same waveform on each fixed leaf.
See `statements/JointBoozerAtlas.md`. -/
def JointBoozerAtlas_witness : Prop :=
  ∀ p₀ : ℝ,
    IsRegularBand (U \ Γ) resonant (fun _ => p₀) s I ∧
    HasJointCharts (U \ Γ) resonant s I ∧ HasAngularLeaves (U \ Γ) resonant s I ∧
    ∃ X : ℝ → ℝ × ℝ → E3, IsJointFamily (U \ Γ) resonant s I X ∧
      ∀ t ∈ I, ∃ b : ℝ → ℝ, ∀ m : ℤ,
        IsPrimitiveRepresentation (leaf (U \ Γ) s t) resonant s
          (fun u => X t (u.1 - (m : ℝ) * u.2, u.2)) 1 m b

end QS
