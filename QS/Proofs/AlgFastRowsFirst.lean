module

public import QS.Proofs.AlgFastRowsResidualChecks

/-! The four direct checks on the order-four jet of the residual of the lower rows. Use the
complete rows with every differentiation and multiplication guard. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

theorem residual_checks : verified = true := by decide +kernel

end QS.ParticularAlg.Fast.Rows.Code.Low
