module

public import QS.Lib.AlgLargeTiltEdge
public import QS.Proofs.AlgIsotropicArc
import QS.Proofs.AlgIsotropicRead
import QS.Proofs.LargeTiltSeries
import QS.Proofs.LargeTiltEndpoint

/-! The three series results shared by the large tilt tests in `TransverseKernelRigidity` and
`ParticularAlgebraicity`. -/

public section

namespace QS.LargeTilt.Inputs

/-- Rigidity at the tilted equilibrium in the signed chart. -/
theorem signed : QS.Isotropic.Rigid :=
  QS.Isotropic.Check.rigid QS.Isotropic.Check.direct

/-- The two families of Euler arcs at the origin. -/
theorem origin : Classification := QS.LargeTilt.classification

/-- The angular family at the second equilibrium, where dy = −12. -/
theorem endpoint : EdgeClassification := QS.LargeTilt.edgeClassification

end QS.LargeTilt.Inputs
