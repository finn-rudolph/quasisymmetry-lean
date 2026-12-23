module

public import QS.Statements.AngularDefect_witness
import QS.Proofs.RotationExampleFillings

/-! The two examples of `AngularRigidity` with the vertical rotation as extended action
(`statements/AngularDefect.md`, Witnesses). The helpers are in `RotationExampleFillings`. -/

public theorem QS.AngularDefect_witness.proof : QS.AngularDefect_witness := fun p₀ =>
  ⟨QS.FillingExample.isAngularFilling_resonant p₀, QS.RotationExample.extended_resonant,
    QS.FillingExample.isAngularFilling_varying p₀, QS.RotationExample.extended_varying,
    fun _ hx => QS.FillingExample.gradient_pressure_ne_zero p₀ hx,
    fun _ ht => QS.RotationExample.parallelCurrent_ne ht⟩
