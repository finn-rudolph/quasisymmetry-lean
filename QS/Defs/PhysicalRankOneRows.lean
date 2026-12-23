module

public import QS.Defs.RankOneDisk
public import QS.Defs.RankOneRows
public import QS.Defs.PhysicalPressureRows

/-! Comparing the rank-one expansion with the physical strength and area disk.
The Cartesian jet and coefficient comparison are shared with `PressureRows`.
See `statements/RankOneDisk.md`. -/

@[expose] public section

namespace QS.RankOne.Disk

open scoped ContDiff

noncomputable section

/-- Extract the unsheared disk jets before substituting y = z − s x. -/
def profile (d : Disk) : Profile where
  h := 2 * BoozerDisk.jet d.H 2 0
  b := 2 * BoozerDisk.jet d.H 0 2
  a₃ := 6 * BoozerDisk.jet d.H 3 0
  d₃ := 2 * BoozerDisk.jet d.H 2 1
  e := 2 * BoozerDisk.jet d.H 1 2
  j := 6 * BoozerDisk.jet d.H 0 3
  higher := BoozerDisk.jet d.H
  I := d.Λ 0
  P := BoozerDisk.slope d.p 0
  P₁ := iteratedDerivWithin 2 d.p (Set.Ici 0) 0
  A₁ := iteratedDerivWithin 2 d.a (Set.Ici 0) 0

def tilt (d : Disk) (l : ℝ) : ℝ :=
  inner ℝ (d.Xx (l, 0)) (Frenet.binormal d.axis l) / Frenet.curvature d.axis l

/-- Map from the moving x,z pair to the physical chart's x,y pair. -/
def unshear (d : Disk) (u : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (u.2.1, u.2.2 - d.tilt u.1 * u.2.1)

def displacement (d : Disk) (u : ℝ × ℝ × ℝ) : E3 :=
  d.X (u.1, d.unshear u) - d.axis u.1

def normal (d : Disk) (u : ℝ × ℝ × ℝ) : ℝ :=
  Frenet.curvature d.axis u.1 * inner ℝ (d.displacement u) (Frenet.normal d.axis u.1)

def binormal (d : Disk) (u : ℝ × ℝ × ℝ) : ℝ :=
  inner ℝ (d.displacement u) (Frenet.binormal d.axis u.1) / Frenet.curvature d.axis u.1

def tangent (d : Disk) (u : ℝ × ℝ × ℝ) : ℝ :=
  inner ℝ (d.displacement u) (deriv d.axis u.1)

/-- In both orientations the physical coefficient is measured at z = 0. -/
def data (d : Disk) : Data where
  c := d.profile
  k := Frenet.curvature d.axis
  τ := Frenet.torsion d.axis
  s := d.tilt
  f := fun m l => BoozerDisk.jet (fun z => d.binormal (l, z)) m 0

/-- The two source expansions and all three components in (N/k,kL,T). -/
structure Reconstructed (d : Disk) : Prop where
  longitudinal : BoozerDisk.Matches d.data.longitudinal (d.q ∘ d.unshear) 4
  lambda : BoozerDisk.Matches d.data.lambda (d.Λ ∘ d.unshear) 3
  normal : BoozerDisk.Matches (d.data.shape 4).N d.normal 4
  binormal : BoozerDisk.Matches (d.data.shape 4).L d.binormal 4
  tangent : BoozerDisk.Matches (d.data.shape 4).T d.tangent 4

/-- Physical reconstruction and all necessary rows for the rank-one disk.
The time derivative in gauge L constrains the actual periodic function. -/
structure HasRows (d : Disk) : Prop where
  diagonal : BoozerDisk.jet d.H 1 1 = 0
  branch : d.data.c.InV ∨ d.data.c.InL
  central : BoozerDisk.slope d.a 0 = -2 * d.data.c.I - d.data.c.P
  regular : d.data.RegularOn Set.univ
  periodic : d.data.HasPeriod d.period
  free : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ContDiff ℝ ∞ (d.data.f m) ∧
    Function.Periodic (d.data.f m) d.period
  riccati : d.data.RiccatiOn Set.univ
  reconstructed : d.Reconstructed
  transverse : d.data.c.InV → ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
    d.data.f m = d.data.selectFree m (d.data.before m)
  binormal : d.data.c.InL → ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ l : ℝ,
    deriv (d.data.f m) l = -d.data.initial m 0 l / ((m : ℝ) * d.data.K l)
  rows : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ i : ℕ, i < m → ∀ l : ℝ, d.data.row m i l = 0

end

end QS.RankOne.Disk
