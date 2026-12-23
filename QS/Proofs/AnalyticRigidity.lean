module

public import QS.Proofs.AnalyticRigidityReduction
import QS.Proofs.Rigidity

/-! The theorem on accumulating surfaces: the reduction applied to the proof of `QS.Rigidity`. -/

public theorem QS.AnalyticRigidity.proof : QS.AnalyticRigidity :=
  QS.AnalyticRigidity_of QS.Rigidity.proof
