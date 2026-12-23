module

public import QS.Statements.CoreActionExtension_witness
import QS.Proofs.CoreExampleSquare

/-! The example for `CoreActionExtension` is constructed in `QS.Proofs.CoreExampleSquare`. -/

open QS.FillingExample QS.RotationExample QS.CoreExample in
public theorem QS.CoreActionExtension_witness.proof : QS.CoreActionExtension_witness := by
  intro p₀ C
  exact ⟨filling_sq p₀, regular_sq_reversed C, sqSpeed_unbounded, coreData_sq p₀ C,
    hasCoreProducts_varying_sub C⟩
