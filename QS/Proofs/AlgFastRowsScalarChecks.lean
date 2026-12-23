module

public import QS.Proofs.AlgFastRowsScalarInputs

/-! Check the five scalar remainders in the original rows. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

theorem scalarChecks : scalarTests = true := by decide +kernel

end QS.ParticularAlg.Fast.Rows.Code.Low
