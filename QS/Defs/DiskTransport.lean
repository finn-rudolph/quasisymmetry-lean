module

public import QS.Defs.DiskGauges
public import QS.Defs.TransportPairs

/-! The centered remainder and transport on the initial interval.
See `statements/RadialTransport.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


namespace BoozerDisk

/-- Apply the centered angular inverse by rotation integration. -/
def particular (d : BoozerDisk) (y : ℝ × ℝ × ℝ) : ℝ :=
  let h := ψ y.2
  slope d.pPhys h / d.omega h *
    ((∫ t in (0 : ℝ)..2 * Real.pi, t * (d.S - mean d.S) (y.1, turn t y.2)) / (2 * Real.pi))

def H (d : BoozerDisk) : ℝ × ℝ × ℝ → ℝ := d.β - d.particular

/-- Ordinary radial coefficient at fixed angle. -/
def radialJet (f : ℝ × ℝ × ℝ → ℝ) (j : ℕ) (l θ : ℝ) : ℝ :=
  iteratedDeriv j (fun r : ℝ => f (l, r * Real.cos θ, r * Real.sin θ)) 0 / (j.factorial : ℝ)

def Flat (f : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ (j : ℕ) (l θ : ℝ), radialJet f j l θ = 0

/-- The homogeneous equation with both means on the tube ψ < δ. -/
structure IsTransported (δ g : ℝ) (speed : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f {y | ψ y.2 < δ}
  periodic : ∀ z : ℝ × ℝ, ψ z < δ → Function.Periodic (fun l => f (l, z)) (2 * Real.pi * g)
  transport : ∀ y : ℝ × ℝ × ℝ, ψ y.2 < δ → along speed f y = 0
  centered : ∀ y : ℝ × ℝ × ℝ, ψ y.2 < δ → mean f y = 0
  longitudinal : ∀ z : ℝ × ℝ, ψ z < δ → (∫ l in (0 : ℝ)..2 * Real.pi * g, f (l, z)) = 0

/-- A single denominator for the whole family and a genuine initial interval. -/
def HasPlateau (d : BoozerDisk) (c : TransportPairs) : Prop :=
  ∃ (p : ℤ) (h : ℕ) (δ₀ : ℝ), IsReducedSpeed (d.w 0) p h ∧ 0 < δ₀ ∧ δ₀ ≤ d.δ ∧
    (∀ t ∈ Set.Ico 0 δ₀, d.w t = d.w 0) ∧
    ∀ j m : ℕ, ¬h ∣ m → c.AbsentOn Set.univ j m

/-- The actual particular and homogeneous terms in the centered gauge.
The flat case does not require the homogeneous term to vanish off the core. -/
structure HasRadialSplit (d : BoozerDisk) (c : TransportPairs) : Prop where
  smooth : ContDiffOn ℝ ∞ d.particular d.domain
  independent : ∀ z ∈ d.disk, ∀ l : ℝ, d.particular (l, z) = d.particular (0, z)
  centered : ∀ y ∈ d.domain, mean d.particular y = 0
  angular : ∀ y ∈ d.domain,
    let h := ψ y.2
    d.omega h * R d.particular y = slope d.pPhys h * (d.S y - mean d.S y)
  zero_slope : ∀ y ∈ d.domain, slope d.pPhys (ψ y.2) = 0 → d.H y = d.β y
  homogeneous : IsTransported d.δ d.g d.omega d.H
  family : c.IsPeriodicFamily d.n d.period
  expansion : ∀ (j : ℕ) (l θ : ℝ), radialJet d.H j l θ =
    ∑ m ∈ Finset.Icc 1 j, (c.a j m l * Real.cos (m * θ) + c.b j m l * Real.sin (m * θ))
  alternative :
    (Flat d.H ∧ ∀ j m : ℕ, c.AbsentOn Set.univ j m) ∨
    (¬Flat d.H ∧ d.HasPlateau c)

end BoozerDisk

end

end QS
