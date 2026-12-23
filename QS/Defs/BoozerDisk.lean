module

public import QS.Defs.Frenet
public import QS.Defs.Equilibrium

/-! The normalized Cartesian flux disk of `statements/DefiniteBoozerDisk.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


/-- A candidate coordinate map and its scalar data. The first coordinate is
arclength l. The second is the Cartesian pair (u,v). J stands for I/q. -/
structure BoozerDisk where
  δ : ℝ
  g : ℝ
  X : ℝ × ℝ × ℝ → E3
  b : ℝ × ℝ → ℝ
  β : ℝ × ℝ × ℝ → ℝ
  G : ℝ → ℝ
  I : ℝ → ℝ
  J : ℝ → ℝ
  omega : ℝ → ℝ
  pPhys : ℝ → ℝ

namespace BoozerDisk

/-- Squared Cartesian radius. -/
def q (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- Toroidal flux divided by 2π. -/
def ψ (z : ℝ × ℝ) : ℝ := q z / 2

def disk (d : BoozerDisk) : Set (ℝ × ℝ) := {z | ψ z < d.δ}

def domain (d : BoozerDisk) : Set (ℝ × ℝ × ℝ) := Set.univ ×ˢ d.disk

def fluxes (d : BoozerDisk) : Set ℝ := Set.Ico 0 d.δ

def period (d : BoozerDisk) : ℝ := 2 * Real.pi * d.g

def axis (d : BoozerDisk) (l : ℝ) : E3 := d.X (l, 0)

def w (d : BoozerDisk) (h : ℝ) : ℝ := d.g * d.omega h

def n (d : BoozerDisk) : ℝ := d.omega 0

def Xu (d : BoozerDisk) (y : ℝ × ℝ × ℝ) : E3 := fderiv ℝ d.X y (0, 1, 0)

def Xv (d : BoozerDisk) (y : ℝ × ℝ × ℝ) : E3 := fderiv ℝ d.X y (0, 0, 1)

def Xl (d : BoozerDisk) (y : ℝ × ℝ × ℝ) : E3 := fderiv ℝ d.X y (1, 0, 0)

/-- Signed Jacobian in u,v,l order. -/
def S (d : BoozerDisk) (y : ℝ × ℝ × ℝ) : ℝ :=
  inner ℝ (d.Xu y) (cross (d.Xv y) (d.Xl y))

/-- The straight direction d/dl + ω R applied to position. -/
def W (d : BoozerDisk) (y : ℝ × ℝ × ℝ) : E3 :=
  d.Xl y + d.omega (ψ y.2) • (y.2.1 • d.Xv y - y.2.2 • d.Xu y)

end BoozerDisk

open BoozerDisk

/-- Both Boozer rows on the actual equilibrium, including the Cartesian
coefficients at the center. No gauge on the smooth radial term yet. -/
structure IsBoozerDisk (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : BoozerDisk) : Prop where
  equilibrium : IsEquilibrium U B p
  flux_pos : 0 < d.δ
  g_pos : 0 < d.g
  smooth : ContDiffOn ℝ ∞ d.X d.domain
  image : d.X '' d.domain ⊆ U
  fibers : ∀ y ∈ d.domain, ∀ y' ∈ d.domain,
    d.X y = d.X y' ↔ y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period
  positive : ∀ y ∈ d.domain, 0 < d.S y
  closed_axis : IsClosedCurve d.axis d.period
  smooth_axis : ContDiff ℝ ∞ d.axis
  unit_speed : ∀ l : ℝ, ‖deriv d.axis l‖ = 1
  curvature_pos : ∀ l : ℝ, 0 < Frenet.curvature d.axis l
  smooth_strength : ContDiffOn ℝ ∞ d.b d.disk
  strength_pos : ∀ z ∈ d.disk, 0 < d.b z
  axial_strength : d.b 0 = 1
  linear_strength : ∀ z : ℝ × ℝ, fderiv ℝ d.b 0 z = z.1
  smooth_radial : ContDiffOn ℝ ∞ d.β d.domain
  periodic : ∀ z ∈ d.disk, Function.Periodic (fun l => d.β (l, z)) d.period
  smooth_G : ContDiffOn ℝ ∞ d.G d.fluxes
  smooth_I : ContDiffOn ℝ ∞ d.I d.fluxes
  smooth_J : ContDiffOn ℝ ∞ d.J d.fluxes
  smooth_speed : ContDiffOn ℝ ∞ d.omega d.fluxes
  smooth_pressure : ContDiffOn ℝ ∞ d.pPhys d.fluxes
  longitudinal_unit : d.G 0 = 1
  angular_zero : d.I 0 = 0
  angular_factor : ∀ h ∈ d.fluxes, d.I h = 2 * h * d.J h
  transverse : ∀ h ∈ d.fluxes, d.w h ≠ 0
  n_ne_zero : d.n ≠ 0
  strength : ∀ y ∈ d.domain, ‖B (d.X y)‖ = d.b y.2
  pressure : ∀ y ∈ d.domain, p (d.X y) = d.pPhys (ψ y.2)
  contravariant : ∀ y ∈ d.domain, B (d.X y) = (d.S y)⁻¹ • d.W y
  jacobian : ∀ y ∈ d.domain,
    let h := ψ y.2
    d.S y = (d.G h + d.omega h * d.I h) / d.b y.2 ^ 2
  longitudinal : ∀ y ∈ d.domain, inner ℝ (B (d.X y)) (d.Xl y) = d.G (ψ y.2)
  covariant_u : ∀ y ∈ d.domain,
    inner ℝ (B (d.X y)) (d.Xu y) = y.2.1 * d.β y - y.2.2 * d.J (ψ y.2)
  covariant_v : ∀ y ∈ d.domain,
    inner ℝ (B (d.X y)) (d.Xv y) = y.2.2 * d.β y + y.2.1 * d.J (ψ y.2)

end

end QS
