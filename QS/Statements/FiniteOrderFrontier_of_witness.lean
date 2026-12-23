module

public import QS.Statements.FiniteOrderFrontier_of
public import QS.Statements.FiniteOrderCommonLine_witness

@[expose] public section

namespace QS

/-- The three premises together with the order-one vacuum collar of `FiniteOrderCommonLine`.
See `statements/FiniteOrderFrontier_of.md`. -/
def FiniteOrderFrontier_of_witness : Prop :=
  (FiniteOrderCommonLine ∧ IsodynamicZeroPairingJoin ∧ IsodynamicNonzeroPairingJoin) ∧
    FiniteOrderCommonLine_witness

end QS
