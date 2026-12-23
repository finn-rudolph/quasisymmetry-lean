module

public import QS.Defs.CoreAction
public import QS.Defs.FillingExamples
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- Squaring the label of the varying-pressure filling gives unbounded speed
near the axis. The chosen input action must be reversed.
See `statements/CoreActionExtension.md`. -/
def CoreActionExtension_witness : Prop :=
  ∀ p₀ C : ℝ,
    let s₂ := fun x => s x ^ 2
    let I₂ := Set.Ioo (0 : ℝ) (1 / 16)
    let a := fun t : ℝ => 1 / (2 * Real.sqrt t)
    IsAngularFilling U Γ varying (pressure p₀) s₂ I₂ ∧
    IsRegularAngularAction (U \ Γ) varying s₂ I₂
      (fun v => rotatePoint 0 north (-v)) (-(cross north)) (fun x => s x + C) (fun _ => -1) a ∧
    (∀ M : ℝ, ∃ t ∈ I₂, M < a t) ∧
    HasCoreData U Γ varying (pressure p₀) s₂ I₂
      (rotatePoint 0 north) (cross north) (fun x => -s x - C) (fun _ => 1) (-a) 1 1 (-C) ∧
    HasCoreProducts U Γ varying (rotatePoint 0 north) (cross north) (fun x => -s x - C)

end QS
