module

public import QS.Proofs.FlatFrontierRowModel

/-! The leading source symbol on the closed semicircle, including its two ends.
The first six normalized homogeneous rows are tested only at zero spectral parameter. -/

@[expose] public section

namespace QS.FrontierRows

open Set FlatCollar FrontierStrip

noncomputable section

def slopeT (d : FlatCollar) (θ γ : Plane → ℝ) (p y : Plane) :=
  p.1 * d.chartT θ y - p.2 * d.chartT γ y

def slopeC (d : FlatCollar) (θ γ : Plane → ℝ) (p y : Plane) :=
  slopeT d θ γ p y - p.2 * d.omega y

def slopeG (d : FlatCollar) (θ γ : Plane → ℝ) (p y : Plane) :=
  d.frame.ℓ (d.base y) ^ 2 *
    ((d.frame.ρ (d.base y) ^ 2)⁻¹ * p.2 ^ 2 + slopeT d θ γ p y ^ 2)

def slopeQ (d : FlatCollar) (y : Plane) :=
  (1 + d.frame.η (d.base y)) / (2 * d.frame.ℓ (d.base y))

def principal (d : FlatCollar) (θ γ : Plane → ℝ) (i : Fin 7) (z : Plane × Plane) : RowV :=
  let α : ℂ := ((-slopeC d θ γ z.1 z.2) ^ i.val * slopeQ d z.2 : ℝ)
  ![α * slopeG d θ γ z.1 z.2,0,α]

end

end QS.FrontierRows
