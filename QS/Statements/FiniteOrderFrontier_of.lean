module

public import QS.Statements.FiniteOrderCommonLine
public import QS.Statements.IsodynamicZeroPairingJoin
public import QS.Statements.IsodynamicNonzeroPairingJoin
public import QS.Statements.FiniteOrderFrontier

@[expose] public section

namespace QS

/-- The common translation line and the two isodynamic joins imply finite-order continuation.
See `statements/FiniteOrderFrontier_of.md`. -/
def FiniteOrderFrontier_of : Prop :=
  FiniteOrderCommonLine ∧ IsodynamicZeroPairingJoin ∧ IsodynamicNonzeroPairingJoin →
    FiniteOrderFrontier

end QS
