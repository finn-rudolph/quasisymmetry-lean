module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Field.Periodic

/-! Meridional data of one mode. U and W are the scaled unknowns.
V and R are their transverse derivatives at fixed meridian, before
any normalization. The real phase seen by the transport is a and its
transverse derivative is c. The real periodic function g corrects the
phase derivative by the lift at the aligned slope. -/

@[expose] public section

namespace QS.FrontierOrbit

abbrev Vec := Fin 6 → ℂ

structure Path where
  U : ℝ → Vec
  V : ℝ → Vec
  W : ℝ → ℂ
  R : ℝ → ℂ
  a : ℝ → ℝ
  c : ℝ → ℝ
  g : ℝ → ℝ

noncomputable section

namespace Path

variable (f : Path)

def Z (x : ℝ) := f.R x / f.W x
def Y (x : ℝ) := f.V x - f.Z x • f.U x
def wedge (x : ℝ) := f.W x • f.V x - f.R x • f.U x

def dU (x : ℝ) := deriv f.U x - (Complex.I * f.a x) • f.U x
def dW (x : ℝ) := deriv f.W x - (Complex.I * f.a x) * f.W x
def dV (x : ℝ) := deriv f.V x - (Complex.I * f.a x) • f.V x - (Complex.I * f.c x) • f.U x
def dR (x : ℝ) := deriv f.R x - (Complex.I * f.a x) * f.R x - (Complex.I * f.c x) * f.W x

def dZ (x : ℝ) := (f.dR x - f.Z x * f.dW x) / f.W x
def dY (x : ℝ) := f.dV x - f.Z x • f.dU x - f.dZ x • f.U x

end Path

end

/-- Smoothness, periodicity and shear. L is the period and λ = √|n|. -/
structure Regular (f : Path) (L K Λ : ℝ) : Prop where
  pos : 0 < L
  scale : 1 ≤ Λ
  constant : 1 ≤ K
  fast : Differentiable ℝ f.U
  slow : Differentiable ℝ f.W
  fastX : Differentiable ℝ f.V
  slowX : Differentiable ℝ f.R
  phase : Continuous f.a
  shift : Differentiable ℝ f.g
  period : Function.Periodic f.W L
  periodX : Function.Periodic f.R L
  periodG : Function.Periodic f.g L
  shear : ∀ x, Λ^2 ≤ K * |f.c x + deriv f.g x|

/-- B is the larger of the two uniform norms. ε controls the effect
of lower order terms and transport errors at this amplitude. -/
structure Bounds (f : Path) (K Λ B ε : ℝ) : Prop where
  pos : 0 < B
  nonneg : 0 ≤ ε
  fast : ∀ x, ‖f.U x‖ ≤ B
  slow : ∀ x, ‖f.W x‖ ≤ B
  peak : ∃ x, B ≤ ‖f.U x‖ ∨ B ≤ ‖f.W x‖
  first : ∀ x, ‖f.dU x‖ ≤ K * Λ * (‖f.U x‖ + ε * B)
  second : ∀ x, ‖f.dW x‖ ≤ K * (‖f.W x‖ + (‖f.U x‖ + ε * B))
  firstX : ∀ x, ‖f.W x • f.dV x - f.R x • f.dU x‖ ≤ K * Λ * (‖f.wedge x‖ + B^2)
  secondX : ∀ x, ‖f.W x * f.dR x - f.R x * f.dW x‖ ≤ K * (‖f.wedge x‖ + B^2)
  observe : ∀ x, ∃ t ≤ x, Λ * (x-t) ≤ K ∧ ‖f.U t‖ ≤ ε * B ∧
    ‖f.wedge t‖ ≤ K * Λ * B ^ 2

end QS.FrontierOrbit
