module

public import QS.Defs.IsodynamicReference

@[expose] public section

namespace QS

/-- The pairing-one vacuum has an adapted reference with constant profile one.
See `statements/IsodynamicJoinFixedModes.md`. -/
def IsodynamicJoinFixedModes_witness : Prop :=
  ∃ (d : IsoJoin) (U : Set E3), d.Vacuum 1 ∧ d.Center 0 ∧ d.Adapted (fun _ => 1) U

end QS
