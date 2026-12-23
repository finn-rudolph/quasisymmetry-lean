module

public import QS.Lib.AlgLargeTiltEdge
import QS.Lib.LargeTiltEndpointGuards
import QS.Proofs.LargeTiltEndpointCheck

/-!
Large tilt at the second equilibrium in `TransverseKernelRigidity` and
`ParticularAlgebraicity`. The center and the Euler laws supply a four-slot arc. The pole and
pressure force three relations on the slots. Comparison with the explicit angular model then
identifies the whole series, including a constant solution.
-/

namespace QS.LargeTilt

/-- At dY = −12 only the angular family survives, for either sign of j. -/
public theorem edgeClassification : EdgeClassification :=
  Endpoint.of_tests Endpoint.Rows.first_checked Endpoint.Rows.last_checked

end QS.LargeTilt
