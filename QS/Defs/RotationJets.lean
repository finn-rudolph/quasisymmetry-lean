module

public import QS.Defs.RotationMatch

@[expose] public section

namespace QS

/-- Flat agreement on S. For K smooth near S, take all ambient derivatives of the
difference, including its value at order zero. The length of e is specified separately. -/
def MatchesRotationToAllOrders (S : Set E3) (K : E3 → E3) (o e : E3) : Prop :=
  ∀ x ∈ S, ∀ m : ℕ, iteratedFDeriv ℝ m (K - rotationField o e) x = 0

end QS
