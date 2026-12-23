module

public import QS.Proofs.AnalyticAxisymmetryReduction
import QS.Proofs.Rigidity

/-! The axisymmetry theorem: the reduction applied to the proof of `QS.Rigidity`. -/

public theorem QS.AnalyticAxisymmetry.proof : QS.AnalyticAxisymmetry :=
  QS.AnalyticAxisymmetry_of QS.Rigidity.proof
