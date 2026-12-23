module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
import QS.Proofs.JoinCarlemanContinuation

/-! The unique continuation step of `NonzeroPairingJoin` (`statements/NonzeroPairingJoin.md`), as
a statement about a normalized system alone.

No MHD hypothesis enters: only a smooth nowhere-zero solenoidal `B`, a smooth function `r`
constant along `B` (the label), a smooth `H` (total pressure `p + F/2` in the application) and
a field `U ⊥ B` satisfying the normalized variation system, `div U = ℓ₁(BU) + ℓ₀(U)` and
`B²U = -∇⟪U, ∇H⟫ + M₁(BU) + M₀(U)`, with smooth coefficients. The guard is that the binormal
direction `B × ∇H` is transverse to the levels of `r`, written `dH(∇r × B) ≠ 0`. -/

public section

namespace QS

namespace NonzeroJoin

open Filter Topology
open scoped ContDiff

/-- **Carleman unique continuation for the normalized system**. If `U` vanishes on one side
`r < r(x₀)` or `r > r(x₀)` near `x₀`, it vanishes near `x₀`.

The proof uses `JoinCarleman.System.continuation` with G = ∇H. The trace identity
for B × G gives a transport bound on all components of U. The three weighted
estimates are combined as divergence inequalities before applying a common
cutoff. The general result needs tangency Br = 0 only at x₀, and the guard
already implies B(x₀) ≠ 0. -/
theorem carleman_unique_continuation {W : Set E3} (hW : IsOpen W) {B U : E3 → E3}
    {H r : E3 → ℝ} {ℓ₀ ℓ₁ : E3 → E3 →L[ℝ] ℝ} {M₀ M₁ : E3 → E3 →L[ℝ] E3}
    (hB : ContDiffOn ℝ ∞ B W) (hBne : ∀ x ∈ W, B x ≠ 0)
    (hdivB : ∀ x ∈ W, divergence B x = 0)
    (hH : ContDiffOn ℝ ∞ H W) (hr : ContDiffOn ℝ ∞ r W)
    (hBr : ∀ x ∈ W, fderiv ℝ r x (B x) = 0)
    (hU : ContDiffOn ℝ ∞ U W) (hℓ₀ : ContDiffOn ℝ ∞ ℓ₀ W) (hℓ₁ : ContDiffOn ℝ ∞ ℓ₁ W)
    (hM₀ : ContDiffOn ℝ ∞ M₀ W) (hM₁ : ContDiffOn ℝ ∞ M₁ W)
    (hperp : ∀ x ∈ W, inner ℝ (U x) (B x) = 0)
    (hdiv : ∀ x ∈ W, divergence U x = ℓ₁ x (fderiv ℝ U x (B x)) + ℓ₀ x (U x))
    (hsecond : ∀ x ∈ W, fderiv ℝ (fun y => fderiv ℝ U y (B y)) x (B x) =
      -gradient (fun y => inner ℝ (U y) (gradient H y)) x +
        M₁ x (fderiv ℝ U x (B x)) + M₀ x (U x))
    {x₀ : E3} (hx₀ : x₀ ∈ W) (hT : fderiv ℝ H x₀ (cross (gradient r x₀) (B x₀)) ≠ 0)
    (hside : (∀ᶠ x in 𝓝 x₀, r x < r x₀ → U x = 0) ∨ (∀ᶠ x in 𝓝 x₀, r x₀ < r x → U x = 0)) :
    ∀ᶠ x in 𝓝 x₀, U x = 0 := by
  clear hBne
  let S : JoinCarleman.System W B U (gradient H) :=
    ⟨ℓ₀, ℓ₁, M₀, M₁, hW, hB, hU, contDiffOn_gradient hH hW, hℓ₀, hℓ₁, hM₀, hM₁,
      hperp, hdiv, hsecond⟩
  apply S.continuation hx₀ hdivB hr (hBr x₀ hx₀) _ hside
  rw [fderiv_eq_inner_gradient, ← inner_cross_eq]
  rw [fderiv_eq_inner_gradient, real_inner_comm] at hT
  exact hT

end NonzeroJoin

end QS
