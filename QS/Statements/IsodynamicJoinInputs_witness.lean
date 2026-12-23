module

public import QS.Defs.IsodynamicReference

@[expose] public section

namespace QS

/-- Vacuum collars with unit joining strength and flux value zero realize
both the zero and nonzero pairing cases.
See `statements/IsodynamicJoinInputs.md`. -/
def IsodynamicJoinInputs_witness : Prop :=
  ∀ m : ℝ, m = 0 ∨ m = 1 → ∃ d : IsoJoin, d.Vacuum m ∧ d.Center 0

end QS
