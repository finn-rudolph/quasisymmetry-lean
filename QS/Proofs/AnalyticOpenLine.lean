module

public import QS.Proofs.OpenLineReduction
import QS.Proofs.Rigidity

/-! The theorem for a field with an open line: the reduction applied to the proof of `QS.Rigidity`. -/

public theorem QS.AnalyticOpenLine.proof : QS.AnalyticOpenLine :=
  QS.AnalyticOpenLine_of QS.Rigidity.proof
