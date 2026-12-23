module

public import QS.Defs.IsodynamicJoin

@[expose] public section

namespace QS

/-- Pairing can vanish throughout a vacuum collar with a unit-strength join.
See `statements/IsodynamicZeroPairingJoin.md`. -/
def IsodynamicZeroPairingJoin_witness : Prop :=
  ∃ d : IsoJoin, d.Vacuum 0 ∧ IsBandInterval d.I d.I ∧ d.t₀ ∈ d.I

end QS
