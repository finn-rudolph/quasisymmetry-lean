module

public import QS.Defs.CoreAction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import QS.Proofs.SingularDefectJet

/-! The analytic lemma behind the relative flatness estimate at a singular Hessian. It is general
analysis, with no magnetic data. Proved in `SingularDefectJet` (the jet induction),
`SingularDefectLift` (the class of transport equations and its closure under differentiation)
and `SingularDefectCircle` (the base estimate on the circle).

* `jet_flat_of_transport`: on the solid cylinder `ℝ × D`, a smooth function `g`, `2π`-periodic
  and of zero mean in the longitude `v`, with `(∂_v + V(z) · ∂_z) g = 0`, `V(0) = 0` and
  `DV(0)² = 0`, has every derivative bounded by every power of `|V(z)|` near `z = 0`. The
  induction on jets uses the class of equations `Dh(u)(1, V z) + 𝒜(z) h(u) = ρ(u)` with
  `𝒜(0)` nilpotent, which is closed under `h ↦ Dh` (the slot actions of `DV` become
  `𝒜₁(z) φ = 𝒜(z) ∘ φ + φ ∘ Â(z)`). Outer induction on the power of `|V|`, inner on the order.
  The base step bounds a periodic zero-mean solution of `k' + 𝒜(z) k = s` on the circle by
  iterating the mean-value bound `‖f‖ ≤ 2π sup ‖f'‖` downwards on `𝒜(z)^l k`, using
  `(2π)^N ‖𝒜(z)^N‖ ≤ 1/2` near `z = 0` (in place of inverting `1 + L_j(z) T`). -/

public section

namespace QS.SingularDefect

open Set
open scoped ContDiff

/-- **Jet flatness for the transport equation on a solid cylinder**. -/
theorem jet_flat_of_transport {g : ℝ × ℝ × ℝ → ℝ} {V : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiffOn ℝ ∞ g solidCover) (hV : ContDiffOn ℝ ∞ V orbitDisk)
    (hV0 : V (0, 0) = 0) (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0)
    (hper : ∀ v : ℝ, ∀ z ∈ orbitDisk, g (v + 2 * Real.pi, z) = g (v, z))
    (hmean : ∀ z ∈ orbitDisk, ∫ v in (0 : ℝ)..2 * Real.pi, g (v, z) = 0)
    (htr : ∀ u ∈ solidCover, fderiv ℝ g u ((1 : ℝ), V u.2) = 0) :
    ∀ m n : ℕ, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ < r →
      ‖iteratedFDeriv ℝ m g (v, z)‖ ≤ C * ‖V z‖ ^ n :=
  jet_flat_core V hg hV hV0 hnil hper hmean htr

end QS.SingularDefect
