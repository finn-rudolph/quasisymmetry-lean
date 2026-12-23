module

public import QS.Defs.IsodynamicJoin

@[expose] public section

namespace QS

/-- At zero pairing, flat agreement on an isodynamic join gives a two-sided
rotation collar with no order assumption.
See `statements/IsodynamicZeroPairingJoin.md`. -/
def IsodynamicZeroPairingJoin : Prop :=
  ∀ d : IsoJoin, d.Valid → d.A d.t₀ = 0 →
    ∀ D : Set ℝ, IsBandInterval d.I D → d.t₀ ∈ D → d.Collar D

end QS
