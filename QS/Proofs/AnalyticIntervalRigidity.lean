module

public import QS.Proofs.AnalyticIntervalReduction
import QS.Proofs.AnalyticRigidity

/-! The interval form of the theorem on accumulating surfaces: every label of an open
interval of quasisymmetric surfaces is an accumulation point of such labels.
-/

namespace QS

public theorem AnalyticIntervalRigidity.proof : AnalyticIntervalRigidity :=
  AnalyticIntervalRigidity_of AnalyticRigidity.proof

end QS
