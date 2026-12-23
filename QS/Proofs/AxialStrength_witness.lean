module

public import QS.Statements.AxialStrength_witness
import QS.Proofs.RotationExampleFillings

/-! The two examples of `AngularRigidity` with the actions of `AngularDefect` restricted to the
punctured solid (`statements/AxialStrength.md`, Witnesses). Rotation equivariance gives the axial
data directly via `RotationExampleFillings.axial_of_equivariant`. -/

public theorem QS.AxialStrength_witness.proof : QS.AxialStrength_witness := fun p₀ =>
  ⟨QS.FillingExample.isAngularFilling_resonant p₀, QS.RotationExample.regular_resonant,
    QS.RotationExample.hasAxialStrength_resonant p₀,
    QS.FillingExample.isAngularFilling_varying p₀, QS.RotationExample.regular_varying,
    QS.RotationExample.hasAxialStrength_varying p₀,
    fun _ hx => QS.RotationExample.gradient_ne_zero_of_fderiv
      (QS.FillingExample.gradient_pressure_ne_zero p₀ hx),
    fun _ hx => ⟨QS.RotationExample.fieldCurvature_resonant hx,
      QS.RotationExample.fieldCurvature_varying hx⟩⟩
