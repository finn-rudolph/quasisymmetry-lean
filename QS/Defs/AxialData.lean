module

public import QS.Defs.AngularAction

/-! Curvature of field lines and values on the axis. See `statements/AxialStrength.md`. -/

@[expose] public section

namespace QS

/-- The arclength tangent field T on the nonvanishing region. -/
noncomputable def fieldTangent (B : E3 → E3) (x : E3) : E3 := ‖B x‖⁻¹ • B x

/-- The curvature vector of a field line, including at straight points. -/
noncomputable def fieldCurvature (B : E3 → E3) (x : E3) : E3 :=
  fderiv ℝ (fieldTangent B) x (fieldTangent B x)

/-- The strength, pressure and curvature identities on the axis, independent of the action. -/
structure HasAxialStrength (Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (F₀ : ℝ) : Prop where
  positive : 0 < F₀
  strength_eq : ∀ x ∈ Γ, strengthSq B x = F₀
  pressure_eq : ∃ p₀ : ℝ, ∀ x ∈ Γ, p x = p₀
  pressure_critical : ∀ x ∈ Γ, fderiv ℝ p x = 0
  gradient_eq : ∀ x ∈ Γ, gradient (strengthSq B) x = (2 * F₀) • fieldCurvature B x
  curved : ∃ x ∈ Γ, 0 < ‖fieldCurvature B x‖

end QS
