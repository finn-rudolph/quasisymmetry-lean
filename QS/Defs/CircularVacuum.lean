module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The vacuum Grad–Shafranov Cauchy problem on a circle off the axis, in flux coordinates.
This supplies the vacuum collar in `statements/FiniteOrderFrontier.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- A solution of the vacuum Grad–Shafranov Cauchy problem on the meridian circle
`(ρ - 2)² + z² = 1`, in flux coordinates (hodograph form).

`Y (t, θ) = (ρ, z)` is the meridian point with label `t` and poloidal angle `θ`, for
`|t| < δ`. It is `2π`-periodic in `θ`, stays in `ρ > 0`, and starts on the circle at unit speed.
The equation `∂ₜY = ρ⁻¹ (∂_θz, -∂_θρ)` says that `∂ₜY ⊥ ∂_θY` and `|∂_θY| = ρ |∂ₜY|`.
Equivalently, the inverse label `s = t` solves `s_ρρ - s_ρ/ρ + s_zz = 0`, with `s = 0` and
`∂ₙs = ρ` on the circle (outward normal `n`), and `B = ∇θ` is the vacuum field `∇φ × ∇s`
with `|B| = 1` on the circle. This analytic Cauchy–Kovalevskaya problem is in normal form
in `t`, with analytic periodic data. -/
structure IsCircularVacuumSolution (δ : ℝ) (Y : ℝ × ℝ → ℝ × ℝ) : Prop where
  pos : 0 < δ
  smooth : ContDiffOn ℝ ∞ Y (Set.Ioo (-δ) δ ×ˢ Set.univ)
  periodic : ∀ t ∈ Set.Ioo (-δ) δ, ∀ θ : ℝ, Y (t, θ + 2 * Real.pi) = Y (t, θ)
  radius_pos : ∀ t ∈ Set.Ioo (-δ) δ, ∀ θ : ℝ, 0 < (Y (t, θ)).1
  initial : ∀ θ : ℝ, Y (0, θ) = (2 + Real.cos θ, Real.sin θ)
  equation : ∀ t ∈ Set.Ioo (-δ) δ, ∀ θ : ℝ,
    fderiv ℝ Y (t, θ) (1, 0) =
      ((Y (t, θ)).1)⁻¹ • ((fderiv ℝ Y (t, θ) (0, 1)).2, -(fderiv ℝ Y (t, θ) (0, 1)).1)

end QS
