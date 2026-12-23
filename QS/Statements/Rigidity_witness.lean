module

public import QS.Defs.FillingExamples
public import QS.Defs.QuasisymmetricFilling

/-! The field `∇φ` of `QS.FillingExample` satisfies the hypotheses of `QS.Rigidity`.
See the witness in `statements/Rigidity.md`. -/

@[expose] public section

namespace QS

open FillingExample

/-- The field `resonant` with any constant pressure is a quasisymmetric filling of `U` by the
levels of `s`, whose values fill `I`. Its axis is the unit circle, the rotations about
`north` are symmetries, no level has constant strength, and every level has Boozer angles in
the preferred marking in which the strength depends on the first angle alone. -/
def Rigidity_witness : Prop :=
  (∀ p₀ : ℝ, IsQuasisymmetricFilling U Γ resonant (fun _ => p₀) s) ∧
  s '' (U \ Γ) = I ∧
  IsAxisCircle Γ 0 north 1 ∧
  IsRotationSymmetry U Γ resonant s (s '' (U \ Γ)) 0 north ∧
  ∀ t ∈ s '' (U \ Γ), ¬ HasConstantStrength (leaf (U \ Γ) s t) resonant ∧
    HasPreferredPhase (leaf (U \ Γ) s t) resonant s 0 north 1

end QS
