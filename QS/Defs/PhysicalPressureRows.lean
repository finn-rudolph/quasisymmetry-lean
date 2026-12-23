module

public import QS.Defs.DiskTransport
public import QS.Defs.PressureRows

/-! Physical Taylor coefficients for the finite equations in `statements/PressureRows.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


namespace BoozerDisk

/-- Ordinary coefficient of u^i v^j at the center. -/
def jet (f : ℝ × ℝ → ℝ) (i j : ℕ) : ℝ :=
  iteratedDeriv i (fun u : ℝ => iteratedDeriv j (fun v : ℝ => f (u, v)) 0) 0 /
    ((i.factorial : ℝ) * (j.factorial : ℝ))

/-- Coefficient of q^a in f(ψ) for q = 2ψ, using the right jet. -/
def fluxCoeff (f : ℝ → ℝ) (a : ℕ) : ℝ :=
  iteratedDerivWithin a f (Set.Ici 0) 0 / (2 ^ a * (a.factorial : ℝ))

/-- All constants come from the same normalized flux disk. -/
def profiles (d : BoozerDisk) : PressureProfiles where
  b := jet d.b
  g := d.g
  n := d.n
  I₂ := fluxCoeff d.I 1
  I₄ := fluxCoeff d.I 2
  I₆ := fluxCoeff d.I 3
  j₂ := fluxCoeff d.omega 1
  j₄ := fluxCoeff d.omega 2
  pp := fluxCoeff (slope d.pPhys) 0
  pp2 := fluxCoeff (slope d.pPhys) 1
  pp4 := fluxCoeff (slope d.pPhys) 2

def tilt (d : BoozerDisk) (l : ℝ) : ℝ :=
  inner ℝ (d.Xu (l, 0)) (Frenet.binormal d.axis l) / Frenet.curvature d.axis l

def rowData (d : BoozerDisk) (c : TransportPairs) : PressureData where
  profiles := d.profiles
  k := Frenet.curvature d.axis
  τ := Frenet.torsion d.axis
  σ := d.tilt
  modes := c

/-- A binary polynomial agrees with the physical Taylor expansion
through the indicated degree at every arclength. -/
def Matches (a : Pressure.Poly) (f : ℝ × ℝ × ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ i j : ℕ, i + j ≤ m → ∀ l : ℝ,
    Pressure.coeff a i j l = jet (fun z => f (l, z)) i j

def component (d : BoozerDisk) (e : ℝ → E3) (y : ℝ × ℝ × ℝ) : ℝ :=
  inner ℝ (d.X y - d.axis y.1) (e y.1)

/-- Identification of the source polynomials and cumulative shape
with the actual disk, including both radial phases and the degree-five solve. -/
structure HasReconstruction (d : BoozerDisk) (c : TransportPairs) : Prop where
  density : Matches (Pressure.density d.profiles) d.S 5
  longitudinal : Matches (Pressure.longitudinal d.profiles) (fun y => d.G (ψ y.2)) 6
  radial : Matches (Pressure.radial (d.rowData c)) d.β 4
  normal : Matches (Pressure.shape (d.rowData c) 5).N (d.component (Frenet.normal d.axis)) 5
  binormal : Matches (Pressure.shape (d.rowData c) 5).L (d.component (Frenet.binormal d.axis)) 5
  tangent : Matches (Pressure.shape (d.rowData c) 5).T (d.component (deriv d.axis)) 5

/-- The finite system for the actual geometry and the actual pairs. -/
def HasPressureRows (d : BoozerDisk) (c : TransportPairs) : Prop :=
  let s := d.rowData c
  s.RegularOn Set.univ ∧ s.CompatibleOn Set.univ ∧
  Function.Periodic s.k d.period ∧ Function.Periodic s.τ d.period ∧
  Function.Periodic s.σ d.period ∧ s.RatesOn Set.univ ∧
  d.HasReconstruction c ∧ Pressure.P6 s Set.univ

end BoozerDisk

end

end QS
