module

public import QS.Defs.IsodynamicReference

@[expose] public section

namespace QS

/-- The pairing-one vacuum realizes the orbit, joining jets and order-one test.
See `statements/IsodynamicJoinTests.md`. -/
def IsodynamicJoinTests_witness : Prop :=
  ∃ (d : IsoJoin) (U : Set E3) (Y : ℝ × ℝ → E3),
    d.Vacuum 1 ∧ d.Center 0 ∧ d.Adapted (fun _ => 1) U ∧
    IsJointChart d.S d.B d.s Y ∧ HasAngularOrbit d.Φ d.K Y 1 0 1 ∧
    d.Jets (fun _ => 1) ∧ d.ExactOrder (fun _ => 1) 1

end QS
