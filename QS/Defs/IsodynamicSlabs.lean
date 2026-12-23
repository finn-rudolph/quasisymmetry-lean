module

public import QS.Defs.IsodynamicReference
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Slab estimates relative to the reference built from the given action primitive.
See `statements/IsodynamicJoinInputs.md`. -/

@[expose] public section

namespace QS.IsoJoin

open Set Filter Topology Metric
open scoped ContDiff

variable (d : IsoJoin) (α : ℝ → ℝ)

noncomputable section

def strain (x : E3) : E3 →L[ℝ] ℝ :=
  innerSL ℝ (fderiv ℝ d.v x (d.star α x)) +
    (innerSL ℝ (d.star α x)).comp (fderiv ℝ d.v x) + d.h x • fderiv ℝ d.mean x

def transport := along (d.star α) d.h

def errT (x : E3) :=
  (d.strain α x (d.T x) - d.pitch α x * d.strain α x (d.R x)) / (2 * d.b x)
def errU (x : E3) := d.strain α x (d.R x) / (d.b x * d.ρ x ^ 2)
def errX (x : E3) := d.ℓ x * d.strain α x (d.N x) / d.b x
def errD (x : E3) := -(d.ℓ x * d.errT α x)
def errY (x : E3) := d.errT α x + d.L α x * d.errU α x
def errH (x : E3) := d.transport α x / d.b x

end

/-- Uniform control by every strictly smaller positive exponent.
The threshold and constant may depend on the exponent. -/
def Order (D : ℝ → Set E3) (F : ℝ → ℝ) (k : ℝ)
    {G : Type} [NormedAddCommGroup G] (g : E3 → G) : Prop :=
  ∀ q : ℝ, 0 < q → q < k →
    ∃ L ≥ 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ D ε, ‖g x‖ ≤ L * F ε ^ q

/-- Order bounds on all ambient derivatives including order zero. -/
def JetBounds (D : ℝ → Set E3) (F : ℝ → ℝ) (k : ℝ)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E3 → G) : Prop :=
  ∀ i : ℕ, Order D F k (iteratedFDeriv ℝ i g)

def Controlled (U : Set E3) (D : ℝ → Set E3) (F : ℝ → ℝ) (k : ℝ) (g : E3 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g U ∧ Order D F k g

/-- Reach and inward segments for interpolation on closed slabs. -/
structure Slabs (S C U : Set E3) (D : ℝ → Set E3) : Prop where
  compact : IsCompact C
  inside : C ⊆ U
  subset : ∀ ε, D ε ⊆ C
  reach : ∃ M > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ D ε,
    ∃ z ∈ S, ‖x - z‖ ≤ M * ε ∧ segment ℝ z x ⊆ C
  cone : ∃ M > 0, ∃ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ D ε,
    ∃ v : E3, ‖v‖ ≤ M ∧ ∀ w : E3, ‖w‖ ≤ δ → ∀ t ∈ Icc 0 (ε / 4),
      segment ℝ x (x + t • (v + w)) ⊆ D ε

/-- Scalar bounds on the forcing terms and variables of the meridian equations. -/
def Scalars (U : Set E3) (D : ℝ → Set E3) (F : ℝ → ℝ) : Prop :=
  let err := Controlled U D F 2
  let var := Controlled U D F 1
  err (d.errT α) ∧ err (d.errU α) ∧ err (d.errD α) ∧ err (d.errX α) ∧
  err (d.errY α) ∧ err (d.errH α) ∧
  var d.tangential ∧ var d.normal ∧ var d.u ∧ var (d.y α) ∧ var d.h ∧
  var (along (d.P α) d.normal) ∧ var (along d.X d.u) ∧
  var (fun x => d.Astar α x * along d.X d.u x)

/-- Together with Adapted, the inputs of both mode arguments on one side,
for fixed collar radius and varying slab width. -/
structure Inputs (U : Set E3) (c r σ : ℝ) : Prop where
  slabs : Slabs d.S (cthickening r d.S) U (d.slab c r σ)
  smooth_v : ContDiffOn ℝ ∞ d.v U
  smooth_h : ContDiffOn ℝ ∞ d.h U
  nonneg : ∀ ε, 0 ≤ d.amplitude c r σ ε
  rapid : ∀ i : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), d.amplitude c r σ ε ≤ ε ^ i
  departure : JetBounds (d.slab c r σ) (d.amplitude c r σ) 1 d.v
  primitive : JetBounds (d.slab c r σ) (d.amplitude c r σ) 1 (d.Ψ - d.mean)
  field : JetBounds (d.slab c r σ) (d.amplitude c r σ) 1 (d.B - d.star α)
  defect : JetBounds (d.slab c r σ) (d.amplitude c r σ) 1 d.h
  solenoidal : ∀ ε, ∀ x ∈ d.slab c r σ ε, divergence d.v x = 0
  strain : JetBounds (d.slab c r σ) (d.amplitude c r σ) 2 (d.strain α)
  transport : JetBounds (d.slab c r σ) (d.amplitude c r σ) 2 (d.transport α)
  scalars : d.Scalars α U (d.slab c r σ) (d.amplitude c r σ)
  jets : d.Jets α
  flat_h : ∀ x ∈ d.S, ∀ i : ℕ, iteratedFDeriv ℝ i d.h x = 0

end QS.IsoJoin
