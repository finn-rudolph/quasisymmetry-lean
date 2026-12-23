module

public import QS.Defs.Curves
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Hessian and linear magnetic return. See `statements/PrimitiveRanks.md`. -/

@[expose] public section

namespace QS

/-- The Hessian as a Euclidean operator. -/
noncomputable def primitiveHessian (Ψ : E3 → ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  fderiv ℝ (gradient Ψ) x

/-- At a critical orbit the Hessian kills the orbit direction, so its
ambient rank is exactly the rank on the transverse plane. -/
noncomputable def primitiveRank (Ψ : E3 → ℝ) (x : E3) : ℕ :=
  Module.finrank ℝ (LinearMap.range (primitiveHessian Ψ x).toLinearMap)

/-- Common rank and sign on Γ. Both signs are allowed for the zero form. -/
structure HasPrimitiveSignature (Γ : Set E3) (K : E3 → E3) (Ψ : E3 → ℝ)
    (d : ℕ) (σ : ℝ) : Prop where
  cases : d = 0 ∨ d = 1 ∨ d = 2
  sign : σ = 1 ∨ σ = -1
  rank : ∀ x ∈ Γ, primitiveRank Ψ x = d
  symmetric : ∀ x ∈ Γ, ∀ u v : E3,
    inner ℝ u (primitiveHessian Ψ x v) = inner ℝ v (primitiveHessian Ψ x u)
  tangent : ∀ x ∈ Γ, primitiveHessian Ψ x (K x) = 0
  semidefinite : ∀ x ∈ Γ, ∀ v : E3, 0 ≤ σ * inner ℝ v (primitiveHessian Ψ x v)
  definite : d = 2 → ∀ x ∈ Γ, ∀ v : E3, inner ℝ v (K x) = 0 → v ≠ 0 →
    0 < σ * inner ℝ v (primitiveHessian Ψ x v)

/-- The variational equation over one primitive magnetic period returns each
initial vector modulo the tangent line. The axial orbit itself is given. -/
def HasIdentityTransverseReturn (Γ : Set E3) (B : E3 → E3) : Prop :=
  ∀ (γ : ℝ → E3) (L : ℝ), IsClosedCurve γ L → Set.range γ = Γ →
    (∀ t : ℝ, deriv γ t = B (γ t)) →
      ∀ w : E3, ∃ ξ : ℝ → E3, ξ 0 = w ∧
        (∀ t : ℝ, HasDerivAt ξ (fderiv ℝ B (γ t) (ξ t)) t) ∧
        ∃ c : ℝ, ξ L - w = c • B (γ 0)

end QS
