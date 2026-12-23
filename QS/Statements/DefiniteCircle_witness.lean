module

public import QS.Defs.CoreAction
public import QS.Defs.DefiniteExample
public import QS.Defs.NormalJets
public import QS.Defs.Rotation

@[expose] public section

namespace QS

open DefiniteExample

/-- Force-free examples of both signs at constant pressure with axial strength
four and radius two.
See `statements/DefiniteCircle.md`. -/
def DefiniteCircle_witness : Prop :=
  ∀ p₀ ε : ℝ, ε = 1 ∨ ε = -1 →
    let p := fun _ : E3 => p₀
    let K := cross FillingExample.north
    IsAngularFilling U Γ (field ε) p s FillingExample.I ∧
    HasCoreData U Γ (field ε) p s FillingExample.I (rotatePoint 0 FillingExample.north)
      K (ε • s) pairing (fun _ => ε) 16 8 0 ∧
    HasPrimitiveSignature Γ K (ε • s) 2 ε

end QS
