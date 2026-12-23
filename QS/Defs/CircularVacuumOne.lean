module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! The vacuum Cauchy problem in flux coordinates with pairing one.
The meridian circle `(ρ - 3)² + z² = 1` is parametrized by its own angle.
See the vacuum collars in `statements/IsodynamicZeroPairingJoin.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- A hodograph solution with coefficient `a` has `Y (t, θ) = (ρ, z)` on the strip `|t| < δ`,
smooth, `2π`-periodic in `θ`, with `ρ > 0`, and `∂ₜY = a(θ) ρ⁻¹ (∂_θz, -∂_θρ)`.

With `a = 1` this is the equation of `IsCircularVacuumSolution`. Where `a > 0` and `Y` is a chart, `∂ₜY ⊥ ∂_θY`
and `|∂_θY| = ρ |∂ₜY| / a`, so the label `s = t` and the poloidal field
`B_pol = a(θ)⁻¹ ∂_θY / |∂_θY|²` (lifted to the meridian plane at azimuth `φ`) satisfy
`B_pol = ∇φ × ∇s` up to sign, and `B_pol = ∇f(θ)` for `f' = 1/a`, giving a vacuum poloidal field. -/
structure IsHodographSolution (a : ℝ → ℝ) (δ : ℝ) (Y : ℝ × ℝ → ℝ × ℝ) : Prop where
  pos : 0 < δ
  smooth : ContDiffOn ℝ ∞ Y (Set.Ioo (-δ) δ ×ˢ Set.univ)
  periodic : ∀ t ∈ Set.Ioo (-δ) δ, ∀ θ : ℝ, Y (t, θ + 2 * Real.pi) = Y (t, θ)
  radius_pos : ∀ t ∈ Set.Ioo (-δ) δ, ∀ θ : ℝ, 0 < (Y (t, θ)).1
  equation : ∀ t ∈ Set.Ioo (-δ) δ, ∀ θ : ℝ,
    fderiv ℝ Y (t, θ) (1, 0) =
      (a θ / (Y (t, θ)).1) • ((fderiv ℝ Y (t, θ) (0, 1)).2, -(fderiv ℝ Y (t, θ) (0, 1)).1)

/-- The coefficient of the pairing-one problem, `a(θ) = ρ₀/√(ρ₀² - 1)` with `ρ₀ = 3 + cos θ`. -/
noncomputable def pairingOneCoef (θ : ℝ) : ℝ :=
  (3 + Real.cos θ) / √((3 + Real.cos θ) ^ 2 - 1)

/-- The pairing-one vacuum Cauchy problem asks for a hodograph solution with coefficient
`pairingOneCoef` starting on the circle `(3 + cos θ, sin θ)` at unit speed.

On the circle `|∂_θY| = 1`, so the field `B = -a(θ)⁻¹ ∂_θY/|∂_θY|² + e_φ/ρ` has
`|B|² = (ρ² - 1)/ρ² + 1/ρ² = 1` there, pairing `B · (e_z × x) = 1`, and `B × (e_z × x) = ∇s`
for the label `s = t`. Equivalently `s` solves `s_ρρ - s_ρ/ρ + s_zz = 0` with `s = 0`,
`∂ₙs = √(ρ² - 1)` on the circle. This gives the `m = 1` collar in
`statements/IsodynamicZeroPairingJoin.md`, Witness. -/
structure IsPairingOneSolution (δ : ℝ) (Y : ℝ × ℝ → ℝ × ℝ) : Prop
    extends IsHodographSolution pairingOneCoef δ Y where
  initial : ∀ θ : ℝ, Y (0, θ) = (3 + Real.cos θ, Real.sin θ)

end QS
