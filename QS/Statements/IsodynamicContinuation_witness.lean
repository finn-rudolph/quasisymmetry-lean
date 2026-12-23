module

public import QS.Defs.FillingExamples
public import QS.Defs.QuasisymmetricFilling
public import QS.Defs.RegularBand

@[expose] public section

namespace QS

open FillingExample

/-- An interior subinterval carries the prescribed rotation even with closed
field lines in the resonant example.
See `statements/IsodynamicContinuation.md`. -/
def IsodynamicContinuation_witness : Prop :=
  ∀ p₀ : ℝ,
    let V := U \ Γ
    let D := Set.Ioo (1 / 16 : ℝ) (3 / 16)
    IsRegularBand V resonant (fun _ => p₀) s I ∧
    (∀ t ∈ I, IsQuasisymmetricOn (leaf V s t) resonant s) ∧
    ‖north‖ = 1 ∧ IsBandInterval I D ∧
    IsRotationSymmetry {x ∈ V | s x ∈ D} ∅ resonant s D 0 north ∧
    ∀ t ∈ I, ∃ (X : ℝ × ℝ → E3) (b : ℝ → ℝ),
      IsPrimitiveRepresentation (leaf V s t) resonant s X 1 0 b ∧
      ∀ u : ℝ × ℝ, fderiv ℝ X u (0, 1) = q (X u) • resonant (X u)

end QS
