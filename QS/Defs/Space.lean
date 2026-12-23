module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

/-! Oriented Euclidean three-space. Components are numbered 0, 1, 2 in a right-handed basis. -/

@[expose] public section

namespace QS

/-- Real Euclidean three-space with its usual norm and inner product. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

noncomputable section

/-- The right-handed cross product on `E3`, with `e₀ × e₁ = e₂`. The conversion to functions
on `Fin 3` lets us use Mathlib's `crossProduct`. -/
def cross (v w : E3) : E3 := WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))

/-- The partial derivative `∂ⱼFᵢ(x)`. The direction index `j` precedes the component index `i`. -/
def partialDeriv (F : E3 → E3) (x : E3) (j i : Fin 3) : ℝ := fderiv ℝ F x (EuclideanSpace.single j 1) i

/-- The curl `(∂₁F₂ - ∂₂F₁, ∂₂F₀ - ∂₀F₂, ∂₀F₁ - ∂₁F₀)` of a vector field `F` at `x`. -/
def curl (F : E3 → E3) (x : E3) : E3 :=
  !₂[partialDeriv F x 1 2 - partialDeriv F x 2 1,
    partialDeriv F x 2 0 - partialDeriv F x 0 2,
    partialDeriv F x 0 1 - partialDeriv F x 1 0]

/-- The divergence `∂₀F₀ + ∂₁F₁ + ∂₂F₂` of a vector field `F` at `x`. -/
def divergence (F : E3 → E3) (x : E3) : ℝ := ∑ i : Fin 3, partialDeriv F x i i

end

end QS
