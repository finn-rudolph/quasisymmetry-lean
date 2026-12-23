module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The analytic solution behind `unitStrengthCollar`
(`QS/Proofs/FlatFrontierEstimates_witness.lean`): the interface between the analytic existence
lemma (`QS/Proofs/UnitShellExistence.lean`) and the geometric construction of the collar
(`QS/Proofs/UnitShellCollar.lean`).

Everything is in the meridian half-plane with coordinates `q = (ρ, z)`,
`ρ > 0` the distance from the rotation axis and `z` the height. No norm of `ℝ × ℝ` is used
(it is the sup norm); lengths are written out.

* `ψ` is the poloidal flux on the open region `D = Y '' (J × ℝ)`, `J = (-δ, δ)`.
  The axisymmetric field is `B = (ψ_z/ρ, A(ψ)/ρ, -ψ_ρ/ρ)` in the orthonormal frame
  `(ρ̂, φ̂, ẑ)`, the pressure is `p(ψ)`.
* `unit` is `|B| = 1`: `ψ_ρ² + ψ_z² + A(ψ)² = ρ²`.
* `shafranov` is the Grad–Shafranov equation of `curl B × B = ∇(p ∘ ψ)` for this field,
  `ψ_ρρ - ψ_ρ/ρ + ψ_zz = -ρ² p'(ψ) - A(ψ) A'(ψ)` (`Δ*ψ = -xP - a'/2`, `x = ρ²`, `a = A²`,
  `P = p'` at unit strength).
* `Y (r, m)` are flux coordinates of the collar: the level curve `ψ = r` is the closed embedded
  curve `m ↦ Y (r, m)` of period `L`, and `r ↦ Y (r, m)` is the normal flow
  `∂ᵣY = ∇ψ / |∇ψ|²`. The central curve `r = 0` has unit speed in `m`.
* `A r ≠ 0` is the nonzero pairing with the rotation. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- The analytic data of a unit-strength rotational shell in the meridian half-plane. -/
structure UnitShell where
  δ : ℝ
  L : ℝ
  A : ℝ → ℝ
  p : ℝ → ℝ
  ψ : ℝ × ℝ → ℝ
  Y : ℝ × ℝ → ℝ × ℝ

namespace UnitShell

noncomputable section

/-- Partial derivative in `ρ` (the first coordinate). -/
def dρ (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ f q (1, 0)

/-- Partial derivative in `z` (the second coordinate). -/
def dz (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ f q (0, 1)

/-- The flux interval `J = (-δ, δ)`. -/
def J (S : UnitShell) : Set ℝ := Set.Ioo (-S.δ) S.δ

/-- The flux-coordinate strip `J × ℝ`. -/
def strip (S : UnitShell) : Set (ℝ × ℝ) := S.J ×ˢ Set.univ

/-- The collar in the meridian half-plane. -/
def D (S : UnitShell) : Set (ℝ × ℝ) := S.Y '' S.strip

/-- Squared length of the flux gradient, `|∇ψ|² = ψ_ρ² + ψ_z²`. -/
def gradSq (S : UnitShell) (q : ℝ × ℝ) : ℝ := dρ S.ψ q ^ 2 + dz S.ψ q ^ 2

end

/-- The conditions on the analytic data. See the module docstring. -/
structure Valid (S : UnitShell) : Prop where
  width : 0 < S.δ
  length : 0 < S.L
  smooth_A : ContDiffOn ℝ ∞ S.A S.J
  smooth_p : ContDiffOn ℝ ∞ S.p S.J
  pairing : ∀ r ∈ S.J, S.A r ≠ 0
  smooth_Y : ContDiffOn ℝ ∞ S.Y S.strip
  open_D : IsOpen S.D
  smooth_ψ : ContDiffOn ℝ ∞ S.ψ S.D
  radius : ∀ q ∈ S.D, 0 < q.1
  regular : ∀ q ∈ S.D, S.gradSq q ≠ 0
  unit : ∀ q ∈ S.D, S.gradSq q + S.A (S.ψ q) ^ 2 = q.1 ^ 2
  shafranov : ∀ q ∈ S.D,
    dρ (dρ S.ψ) q - dρ S.ψ q / q.1 + dz (dz S.ψ) q =
      -(q.1 ^ 2 * deriv S.p (S.ψ q)) - S.A (S.ψ q) * deriv S.A (S.ψ q)
  level : ∀ r ∈ S.J, ∀ m : ℝ, S.ψ (S.Y (r, m)) = r
  periodic : ∀ r m : ℝ, S.Y (r, m + S.L) = S.Y (r, m)
  embedded : ∀ r ∈ S.J, ∀ m m' : ℝ, S.Y (r, m) = S.Y (r, m') → ∃ i : ℤ, m - m' = (i : ℝ) * S.L
  immersed : ∀ r ∈ S.J, ∀ m : ℝ, fderiv ℝ S.Y (r, m) (0, 1) ≠ 0
  flow : ∀ r ∈ S.J, ∀ m : ℝ, fderiv ℝ S.Y (r, m) (1, 0) =
    (S.gradSq (S.Y (r, m)))⁻¹ • (dρ S.ψ (S.Y (r, m)), dz S.ψ (S.Y (r, m)))
  arclength : ∀ m : ℝ,
    (fderiv ℝ S.Y (0, m) (0, 1)).1 ^ 2 + (fderiv ℝ S.Y (0, m) (0, 1)).2 ^ 2 = 1

end UnitShell

end QS
