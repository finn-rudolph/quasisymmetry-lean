module

public import QS.Defs.CoreAction
public import QS.Defs.CoreRotation
public import QS.Defs.FillingExamples
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace QS

open FillingExample

/-- In the relabeled filling of `CoreActionExtension` the given normal points down
and the nonzero phase speed is unbounded below near the core.
See `statements/FormalRotation.md`. -/
def FormalRotation_witness : Prop :=
  ∀ p₀ C : ℝ,
    let s₂ := fun x => s x ^ 2
    let I₂ := Set.Ioo (0 : ℝ) (1 / 16)
    let a := fun t : ℝ => -(1 / (2 * Real.sqrt t))
    IsAngularFilling U Γ varying (pressure p₀) s₂ I₂ ∧
    HasCoreData U Γ varying (pressure p₀) s₂ I₂
      (rotatePoint 0 north) (cross north) (fun x => -s x - C) (fun _ => 1) a 1 1 (-C) ∧
    IsAxisCircle Γ 0 (-north) 1 ∧ DenseNonzeroSpeedNearCore I₂ a ∧
    ∀ M : ℝ, ∃ t ∈ I₂, a t < M

end QS
