module

public import QS.Statements.ClosedFrenetCircle
import QS.Proofs.ClosedFrenetCircleClosure
import QS.Proofs.ClosedFrenetCircleOrbit

/-! Closure of a curve with constant Frenet data, and the circular-orbit corollary.
The two conjuncts are `closedFrenetCircle_closure` and `closedFrenetCircle_orbit`. -/

public theorem QS.ClosedFrenetCircle.proof : QS.ClosedFrenetCircle :=
  ⟨QS.closedFrenetCircle_closure, QS.closedFrenetCircle_orbit⟩
