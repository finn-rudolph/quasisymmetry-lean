module

public import QS.Defs.CoreAction
public import QS.Defs.NormalJets
public import QS.Defs.FillingExamples
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open FillingExample

/-- The varying-pressure example and its reflection in the equatorial plane
realize both signs of the definite primitive.
See `statements/DefiniteBoozerDisk.md`. -/
def DefiniteBoozerDisk_witness : Prop :=
  ∀ p₀ ε : ℝ, ε = 1 ∨ ε = -1 →
    let B := if ε = -1 then varying else fun x => (2 : ℝ) • resonant x - varying x
    let Ψ := ε • s
    IsAngularFilling U Γ B (pressure p₀) s I ∧
    HasCoreData U Γ B (pressure p₀) s I (rotatePoint 0 north) (cross north)
      Ψ (fun _ => 1) (fun _ => ε) 1 1 0 ∧
    HasPrimitiveSignature Γ (cross north) Ψ 2 ε

end QS
