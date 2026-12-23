module

public import QS.Defs.ActionAverage
public import QS.Defs.IsodynamicJoin
public import Mathlib.Topology.MetricSpace.Thickening

/-! Rotational reference in the frame and sign conventions of `ZeroJoinMeridian`.
See `statements/IsodynamicJoinInputs.md`. -/

@[expose] public section

namespace QS.IsoJoin

open scoped ContDiff
open Metric

variable (d : IsoJoin)

/-- Translation in the chart on the joining torus alone. -/
def Orbit : Prop :=
  ∃ (Y : ℝ × ℝ → E3) (M N : ℤ),
    IsJointChart d.S d.B d.s Y ∧ HasAngularOrbit d.Φ d.K Y M N 1

def Center (c : ℝ) : Prop := ∀ x ∈ d.S, d.Ψ x = c

noncomputable section

def R := rotationField d.o d.e
def v := d.K - d.R
def h := currentDefect d.B d.Φ

/-- Average with respect to spatial rotations. The defect h uses the action average. -/
def mean (x : E3) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, d.Ψ (rotatePoint d.o d.e φ x)

def along (W : E3 → E3) (u : E3 → ℝ) (x : E3) := fderiv ℝ u x (W x)

def ρ (x : E3) := ‖d.R x‖
def E (x : E3) := (d.ρ x)⁻¹ • d.R x
def b (x : E3) := ‖gradient d.mean x‖ / d.ρ x
def ℓ (x : E3) := ‖gradient d.mean x‖⁻¹
def N (x : E3) := d.ℓ x • gradient d.mean x
def T (x : E3) := cross (d.E x) (d.N x)
def X (x : E3) := d.ℓ x • d.N x

variable (α : ℝ → ℝ)

/-- The actual and averaged fluxes are regular on a common invariant collar.
The profile is specified in actual flux and evaluated at both fluxes. -/
structure Adapted (U : Set E3) : Prop where
  inside : d.S ⊆ U
  subset : U ⊆ d.V
  isOpen : IsOpen U
  stable : ∀ x ∈ U, ∀ φ : ℝ, rotatePoint d.o d.e φ x ∈ U
  axis : ∀ x ∈ U, d.R x ≠ 0
  smooth : ContDiffOn ℝ ∞ d.mean U
  submersion : ∀ x ∈ U, gradient d.mean x ≠ 0
  nonzero : ∀ x ∈ U, gradient d.Ψ x ≠ 0
  profile : ∀ x ∈ U, ContDiffAt ℝ ∞ α (d.mean x)
  actualSmooth : ∀ x ∈ U, ContDiffAt ℝ ∞ α (d.Ψ x)
  actual : ∀ x ∈ U, α (d.Ψ x) = d.A (d.s x)

def Astar (x : E3) := α (d.mean x)
def L (x : E3) := d.Astar α x / d.b x
def pitch (x : E3) := d.L α x / d.ρ x ^ 2
def η (x : E3) := d.L α x * d.pitch α x
def P (x : E3) := d.T x + d.pitch α x • d.R x
def star (x : E3) := d.b x • d.P α x

/-- Ambient derivatives at the join, starting with the values. -/
def Jets : Prop :=
  ∀ x ∈ d.S, ∀ i : ℕ,
    iteratedFDeriv ℝ i d.Ψ x = iteratedFDeriv ℝ i d.mean x ∧
    iteratedFDeriv ℝ i d.B x = iteratedFDeriv ℝ i (d.star α) x

def Λ (x : E3) := d.b x ^ 2 * (1 + d.η α x)

/-- The first nonconstant derivative along the reference normal has this exact order. -/
def ExactOrder (j : ℕ) : Prop :=
  0 < j ∧
    (∀ i < j, ∃ r : ℝ, ∀ x ∈ d.S, (along d.X)^[i] (d.Λ α) x = r) ∧
    ¬ ∃ r : ℝ, ∀ x ∈ d.S, (along d.X)^[j] (d.Λ α) x = r

def tangential (x : E3) := inner ℝ (d.v x) (d.T x)
def normal (x : E3) := inner ℝ (d.v x) (d.N x)
def u (x : E3) := inner ℝ (d.v x) (d.E x) / d.ρ x
def y (x : E3) := d.tangential x + d.L α x * d.u x

/-- The signed one-sided slab, including both boundaries. -/
def slab (c r σ ε : ℝ) : Set E3 :=
  {x | x ∈ cthickening r d.S ∧ 0 ≤ σ * (d.mean x - c) ∧ σ * (d.mean x - c) ≤ ε}

/-- Supremum of the Euclidean departure, extended by zero on an empty slab. -/
def amplitude (c r σ ε : ℝ) : ℝ :=
  sSup (insert 0 ((fun y => ‖d.v y‖) '' d.slab c r σ ε))

end
end QS.IsoJoin
