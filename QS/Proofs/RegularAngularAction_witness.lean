module

public import QS.Statements.RegularAngularAction_witness
import QS.Proofs.RotationExamplePoloidal

/-! The purely poloidal band `varying - resonant` with the vertical rotation
(`statements/RegularAngularAction.md`, Witness). The helpers are in `RotationExamplePoloidal`;
the existence theorem `RegularAngularAction` is not used. -/

public theorem QS.RegularAngularAction_witness.proof : QS.RegularAngularAction_witness :=
  fun p₀ =>
    ⟨QS.RotationExample.isRegularBand_poloidal p₀, QS.RotationExample.angularLeaves_poloidal,
      fun _ hx => QS.FillingExample.gradient_pressure_ne_zero p₀ hx,
      QS.RotationExample.regular_poloidal⟩
