module

public import QS.Statements.AxialStrength
import QS.Proofs.AxialStrengthCore
import QS.Proofs.AxialStrengthFlow

/-! Proof of `QS.AxialStrength`. The helper modules are `AxialStrengthLeaves` (opposite rays and
small leaves near the core), `AxialStrengthAxis` (pointwise identities on the axis),
`AxialStrengthCurve` (tangent cone of the axis), `AxialStrengthTangent` (maximum principles
near the core), `AxialStrengthCore` (the undivided identity, the axial data from `G = 0`,
curved points, the pairing) and `AxialStrengthFlow` (straight arcs by integral curves of
`Z_F`, and `G = 0` on the core). -/

public theorem QS.AxialStrength.proof : QS.AxialStrength := by
  intro U Γ B p s I h Φ K Ψ A a hK
  have hG := QS.Axial.field_strength_eq_zero_on_axis h hK
  obtain ⟨F₀, hS⟩ := QS.Axial.hasAxialStrength_of_field_strength_eq_zero h hG
  exact ⟨⟨F₀, hS⟩, QS.Axial.pairing_eventually_ne_zero h hK⟩
