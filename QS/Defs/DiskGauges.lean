module

public import QS.Defs.BoozerDisk
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Force balance, angular means and flux translations. See `statements/RadialTransport.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


namespace BoozerDisk

def turn (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t * z.1 - Real.sin t * z.2, Real.sin t * z.1 + Real.cos t * z.2)

/-- Average over the disk angle, keeping l fixed. -/
def mean (f : ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * Real.pi, f (y.1, turn t y.2)) / (2 * Real.pi)

/-- Angular derivative, including at z = 0. -/
def R (f : ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ f y (0, -y.2.2, y.2.1)

/-- D + ω R. -/
def along (speed : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ f y (1, 0, 0) + speed (ψ y.2) * R f y

/-- One-sided flux derivative at zero. -/
def slope (f : ℝ → ℝ) : ℝ → ℝ := derivWithin f (Set.Ici 0)

/-- The v³ coefficient of strength. -/
def c03 (d : BoozerDisk) : ℝ :=
  iteratedDeriv 3 (fun v : ℝ => d.b (0, v)) 0 / 6

def InGauge (d : BoozerDisk) : Prop :=
  d.c03 = 0 ∧ ∀ y ∈ d.domain, mean d.β y = 0

/-- The three radial equations, including the shear correction in the
derivative of G + ω I, and smoothness of the angular mean as a profile. -/
structure HasRadialForce (d : BoozerDisk) : Prop where
  force : ∀ y ∈ d.domain,
    let h := ψ y.2
    along d.omega d.β y = slope d.G h + d.omega h * slope d.I h + slope d.pPhys h * d.S y
  averaged : ∀ y ∈ d.domain,
    let h := ψ y.2
    slope d.G h + d.omega h * slope d.I h = -slope d.pPhys h * mean d.S y
  combined : ∀ y ∈ d.domain,
    let h := ψ y.2
    slope (d.G + d.omega * d.I) h =
      -slope d.pPhys h * mean d.S y + slope d.omega h * d.I h
  mean_profile : ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f d.fluxes ∧
    ∀ y ∈ d.domain, mean d.β y = f (ψ y.2)

/-- Change of angles θ' = θ + c q and l' = l + V(ψ). Compare the data
at corresponding points of the original disk and the possibly smaller disk. -/
structure IsGaugeChange (d e : BoozerDisk) (V : ℝ → ℝ) : Prop where
  smaller : e.δ ≤ d.δ
  same_scale : e.g = d.g
  same_profiles : ∀ h ∈ e.fluxes, e.G h = d.G h ∧ e.I h = d.I h ∧ e.J h = d.J h ∧
    e.omega h = d.omega h ∧ e.pPhys h = d.pPhys h
  smooth : ContDiffOn ℝ ∞ V e.fluxes
  origin : V 0 = 0
  change : ∀ y ∈ e.domain,
    let h := ψ y.2
    let c := -d.c03
    let z' := turn (c * q y.2) y.2
    let y' := (y.1 + V h, z')
    e.X y' = d.X y ∧ e.b z' = d.b y.2 ∧
    e.β y' = d.β y - 2 * c * d.I h - d.G h * slope V h

end BoozerDisk

end

end QS
