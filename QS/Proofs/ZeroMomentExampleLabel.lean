module

public import QS.Defs.RankExamples

/-! The rotational label of the signed witness of `ZeroHessianMoments`
(`statements/ZeroHessianMoments.md`, Witnesses).

`IsSignedLabel W v` records the data at exponent two: a smooth rotation-invariant
`v` near the unit circle `Γ` with `v = (R - 1)² + z² + O₃` and, for `Ψ = v²` and
`B = rankOneField Ψ = (K × ∇Ψ + K)/R²`, the current `curl B = 16 v K`. This is the
Grad–Shafranov equation `Δ*(v²) = 16 R² v` with `G = 8 R²`, written through the
cylindrical formula `curl B = (Δ*Ψ) K / R²`.

`SignedSolid v W b` records the topology of a small solid around `Γ` on which `v` labels
`(0, b)`, and `SignedCharts` the per-leaf primitive representations, in which the vertical
rotation is an angular orbit. These are the geometric inputs of `RankOneGeometry`,
with label `v` instead of the primitive.

A signed label (`exists_signedLabel`) comes from the meridian PDE lemma
`exists_meridianLabel` (`ZeroMomentExampleMeridian`). The small solid and its charts
(`IsMeridianLabel.exists_signedSolid`, `ZeroMomentExampleLeaf`) come from the Taylor star data,
the meridian chart `exists_meridianChart_of_star` (`ZeroMomentExampleChart`) and the leaf charts
`exists_signedCharts_of_star` (`ZeroMomentExampleLeaf`, `ZeroMomentExampleLevel`). -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample
open scoped ContDiff

/-- The rotational label at exponent two on an open rotation-invariant `W ⊇ Γ`.
The second derivative on `Γ` is the Hessian of `(R - 1)² + z²`, since `e_R = x` there. -/
structure IsSignedLabel (W : Set E3) (v : E3 → ℝ) : Prop where
  isOpen : IsOpen W
  axis : Γ ⊆ W
  q_pos : ∀ x ∈ W, 0 < q x
  rot_mem : ∀ θ : ℝ, ∀ x ∈ W, rotatePoint 0 north θ x ∈ W
  smooth : ContDiffOn ℝ ∞ v W
  rot : ∀ θ : ℝ, ∀ x ∈ W, v (rotatePoint 0 north θ x) = v x
  current : ∀ x ∈ W, curl (rankOneField fun y => v y ^ 2) x = (16 * v x) • cross north x
  value : ∀ x ∈ Γ, v x = 0
  critical : ∀ x ∈ Γ, fderiv ℝ v x = 0
  hessian : ∀ x ∈ Γ, ∀ w₁ w₂ : E3,
    fderiv ℝ (fderiv ℝ v) x w₁ w₂ = 2 * (inner ℝ x w₁ * inner ℝ x w₂ + w₁ 2 * w₂ 2)

/-- The topology of the label `v` on a small solid `W` with interval `(0, b)`. -/
structure SignedSolid (v : E3 → ℝ) (W : Set E3) (b : ℝ) : Prop where
  pos : 0 < b
  solid : IsOpenSolidTorus W
  isOpen : IsOpen W
  rot_mem : ∀ θ : ℝ, ∀ x ∈ W, rotatePoint 0 north θ x ∈ W
  axis : Γ ⊆ W
  image_eq : v '' (W \ Γ) = Set.Ioo 0 b
  regular : ∀ x ∈ W \ Γ, gradient v x ≠ 0
  compact : ∀ t ∈ Set.Ioo 0 b, IsCompact (leaf (W \ Γ) v t)
  connected : ∀ t ∈ Set.Ioo 0 b, IsConnected (leaf (W \ Γ) v t)
  enclosed : ∀ t ∈ Set.Ioo 0 b, IsCompact (inside W Γ v t) ∧ Γ ⊆ interior (inside W Γ v t)
  shrinking : ∀ W' : Set E3, IsOpen W' → Γ ⊆ W' → ∃ t ∈ Set.Ioo 0 b, inside W Γ v t ⊆ W'

/-- On each leaf, one primitive representation for the field of sign `ε` in which the vertical
rotation is an angular orbit (the hypothesis `hrep` of `isRegularAngularAction_rot`). -/
def SignedCharts (v : E3 → ℝ) (W : Set E3) (b ε : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo 0 b, ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (c : ℝ → ℝ) (ε₀ : ℝ),
    IsPrimitiveRepresentation (leaf (W \ Γ) v t) (rankOneField fun x => ε * v x ^ 2) v X M N c ∧
    (ε₀ = 1 ∨ ε₀ = -1) ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X M N ε₀

end QS.ZeroMomentExample
