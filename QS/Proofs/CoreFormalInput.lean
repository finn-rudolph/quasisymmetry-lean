module

public import QS.Defs.ActionAverage
public import QS.Defs.RotationJets

/-! The analytic input of the all-orders argument of `FormalRotation`.

The induction uses only the following data near a circle `Γ` with oriented unit
normal `n`: the vector fields `B` and `K`, the primitive `Ψ` with `∇Ψ = B × K`, a scalar `h`,
and the circle action `Φ` of `K`. The structure `CoreFormal.Input` lists exactly these
hypotheses. Pressure, the label, the tori and the density of nonzero speed do not appear.

* By `strain`, the strain of `K − R` paired with `B` is `−h dΨ`.
* `transport` and `mean` are `Bh = 0` and `⟨h⟩_K = 0`.
* `core_value`, `core_parallel` and `core_defect` are the order-zero facts on the core, and
  `core_orbit` says that the action keeps the core.

The induction uses transverse derivatives (`Tube.Ord` in CoreFormalJets).
CoreFormalAmbient recovers the full ambient derivatives. -/

@[expose] public section

namespace QS

namespace CoreFormal

open scoped ContDiff

/-- The input of the all-orders argument, on an open set `U` around the circle `Γ` of center `o`,
unit normal `n` and radius `r`. The rotation `R = rotationField o n` has unit angular speed. -/
structure Input (U Γ : Set E3) (o n : E3) (r : ℝ) (B K : E3 → E3) (Ψ h : E3 → ℝ)
    (Φ : ℝ → E3 → E3) : Prop where
  isOpen : IsOpen U
  circle : IsAxisCircle Γ o n r
  subset : Γ ⊆ U
  field_smooth : ContDiffOn ℝ ∞ B U
  field_solenoidal : ∀ x ∈ U, divergence B x = 0
  action : IsFreeCircleAction U Φ K
  commute : ∀ x ∈ U, VectorField.lieBracket ℝ K B x = 0
  solenoidal : ∀ x ∈ U, divergence K x = 0
  primitive : IsActionPrimitive U B K Ψ
  defect_smooth : ContDiffOn ℝ ∞ h U
  strain : ∀ x ∈ U, ∀ w : E3,
    inner ℝ (fderiv ℝ (K - rotationField o n) x (B x)) w +
      inner ℝ (B x) (fderiv ℝ (K - rotationField o n) x w) = -h x * fderiv ℝ Ψ x w
  transport : ∀ x ∈ U, fderiv ℝ h x (B x) = 0
  mean : ∀ x ∈ U, actionMean Φ h x = 0
  core_value : ∀ x ∈ Γ, K x = rotationField o n x
  core_parallel : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Γ, B x = c • K x
  core_defect : ∀ x ∈ Γ, h x = 0
  core_orbit : ∀ x ∈ Γ, ∀ v : ℝ, Φ v x ∈ Γ

end CoreFormal

end QS
