module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Scalar-pressure force balance and the profile of a force-free field. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- A smooth magnetic field `B` and pressure `p` on an open set `U`. The field never
vanishes, has zero divergence and satisfies `(curl B) × B = ∇p`. -/
structure IsEquilibrium (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  field_smooth : ContDiffOn ℝ ∞ B U
  pressure_smooth : ContDiffOn ℝ ∞ p U
  nonzero : ∀ x ∈ U, B x ≠ 0
  solenoidal : ∀ x ∈ U, divergence B x = 0
  balance : ∀ x ∈ U, cross (curl B x) (B x) = gradient p x

/-- For any function `μ` with `curl B = μ B` on `U`, there is a function `L` smooth on
the label interval `I` with `μ = L ∘ s` off the axis `Γ`. No regularity of `μ` is assumed
and no value of `L` at the axis is prescribed. -/
def ForceFreeProfileOn (U Γ : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ μ : E3 → ℝ, (∀ x ∈ U, curl B x = μ x • B x) →
    ∃ L : ℝ → ℝ, ContDiffOn ℝ ∞ L I ∧ ∀ x ∈ U \ Γ, μ x = L (s x)

end QS
