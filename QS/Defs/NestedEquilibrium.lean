module

public import QS.Defs.QuasisymmetricFilling
public import QS.Defs.RotationMatch

/-! Equilibria with nested flux surfaces, with no assumption of quasisymmetry, and three
notions for the theorems on analytic fields: the labels of the quasisymmetric surfaces,
axisymmetry of a field, and closed field lines.
See `statements/AnalyticRigidity.md` and `statements/AnalyticAxisymmetry.md`. -/

@[expose] public section

namespace QS

/-- A smooth equilibrium with nowhere-zero field in a solid torus, with a magnetic axis and nested
flux surfaces. `IsQuasisymmetricFilling` is this together with quasisymmetry on every flux surface. -/
structure IsNestedEquilibrium (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) : Prop where
  solid : IsOpenSolidTorus U
  equilibrium : IsMagnetohydrostatic U B p
  nonzero : ∀ x ∈ U, B x ≠ 0
  axis : IsMagneticAxis U Γ B
  label : IsFluxLabel U Γ B s

/-- The labels of the flux surfaces on which the field is quasisymmetric. -/
def quasisymmetricLabels (U Γ : Set E3) (B : E3 → E3) (s : E3 → ℝ) : Set ℝ :=
  {t | t ∈ s '' (U \ Γ) ∧ IsQuasisymmetricOn (leaf (U \ Γ) s t) B s}

/-- A rotation field with unit angular speed about some line commutes with the field on `U`. -/
def IsAxisymmetric (U : Set E3) (B : E3 → E3) : Prop :=
  ∃ o e : E3, ‖e‖ = 1 ∧ ∀ x ∈ U, fderiv ℝ B x (rotationField o e x) = cross e (B x)

/-- The field line of `B` through `x` is closed and lies in `U`. -/
def OnClosedLine (U : Set E3) (B : E3 → E3) (x : E3) : Prop :=
  ∃ Λ : Set E3, x ∈ Λ ∧ IsMagneticAxis U Λ B

end QS
