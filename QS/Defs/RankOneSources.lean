module

public import QS.Defs.DiskPolynomial
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! The rank-one data and the two source equations of `statements/RankOneDisk.md`.
The polynomial variables u,v here mean x,z. -/

@[expose] public section

namespace QS.RankOne

open scoped ContDiff

noncomputable section

/-- The cubic uses derivatives. Higher entries are ordinary coefficients
of x^i y^j for i+j = 4,5. P₁ and A₁ are second profile derivatives. -/
structure Profile where
  h : ℝ
  b : ℝ
  a₃ : ℝ
  d₃ : ℝ
  e : ℝ
  j : ℝ
  higher : ℕ → ℕ → ℝ
  I : ℝ
  P : ℝ
  P₁ : ℝ
  A₁ : ℝ

/-- V after centering on the minimizing graph, including the flat alternative. -/
def Profile.InV (c : Profile) : Prop :=
  c.h = 0 ∧ c.b = 1 ∧ c.a₃ = 0 ∧ c.d₃ = 0 ∧ c.higher 3 1 = 0 ∧
  0 ≤ c.higher 4 0 ∧ (c.higher 4 0 = 0 → c.higher 5 0 = 0)

/-- L with the extra constant shear only when e is nonzero. -/
def Profile.InL (c : Profile) : Prop :=
  c.h = 1 ∧ c.b = 0 ∧ c.j = 0 ∧ c.e ^ 2 / 8 ≤ c.higher 0 4 ∧
  (c.e ≠ 0 → c.d₃ = 0)

/-- Real data in axial arclength l. In V the recurrence solves for the
binormal coefficients without using the supplied f. -/
structure Data where
  c : Profile
  k : ℝ → ℝ
  τ : ℝ → ℝ
  s : ℝ → ℝ
  f : ℕ → ℝ → ℝ

namespace Data

def K (d : Data) (l : ℝ) : ℝ := d.k l ^ 2

def L₀ (d : Data) (l : ℝ) : ℝ := deriv d.k l / d.k l

def X (d : Data) (l : ℝ) : ℝ := -d.c.b * d.s l

def pD (d : Data) (l : ℝ) : ℝ := d.L₀ l + d.X l

def T (d : Data) (l : ℝ) : ℝ := d.τ l - d.c.I + d.c.b / d.K l

def G (d : Data) (l : ℝ) : ℝ := d.pD l ^ 2 + d.T l ^ 2

def energy (d : Data) (l : ℝ) : ℝ :=
  d.L₀ l ^ 2 + (d.τ l - d.c.I) ^ 2 + d.K l / 4

structure RegularOn (d : Data) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  positive : ∀ l ∈ J, 0 < d.k l
  curvature : ContDiffOn ℝ ∞ d.k J
  torsion : ContDiffOn ℝ ∞ d.τ J
  tilt : ContDiffOn ℝ ∞ d.s J
  free : d.c.b = 0 → ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ContDiffOn ℝ ∞ (d.f m) J

structure HasPeriod (d : Data) (L : ℝ) : Prop where
  positive : 0 < L
  curvature : Function.Periodic d.k L
  torsion : Function.Periodic d.τ L
  tilt : Function.Periodic d.s L
  free : d.c.b = 0 → ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Function.Periodic (d.f m) L

def RiccatiOn (d : Data) (J : Set ℝ) : Prop :=
  ∀ l ∈ J, deriv d.s l =
    -d.c.h - d.c.b * (d.s l ^ 2 + (d.K l)⁻¹ ^ 2) - 2 * (d.τ l - d.c.I) / d.K l

def ConstantOn (d : Data) (J : Set ℝ) : Prop :=
  ∃ κ τ : ℝ, 0 < κ ∧ ∀ l ∈ J, d.k l = κ ∧ d.τ l = τ

open Pressure

/-- H through degree five in the moving variables x,z. -/
def potential (d : Data) : Poly :=
  let c := d.c
  let y := v - axial d.s * u
  scalar (c.h / 2) * u ^ 2 + scalar (c.b / 2) * y ^ 2 +
    scalar (c.a₃ / 6) * u ^ 3 + scalar (c.d₃ / 2) * u ^ 2 * y +
    scalar (c.e / 2) * u * y ^ 2 + scalar (c.j / 6) * y ^ 3 +
    ∑ m ∈ Finset.Icc 4 5, ∑ i ∈ Finset.range (m + 1),
      scalar (c.higher (m - i) i) * u ^ (m - i) * y ^ i

/-- Reciprocal squared strength through degree four. -/
def invF : Poly := ∑ i ∈ Finset.range 5, scalar ((-1 : ℝ) ^ i * ((i : ℝ) + 1)) * u ^ i

def nextQ (d : Data) (q Λ : Poly) (m : ℕ) : Poly :=
  let H := d.potential
  let aTail := scalar (-2 * d.c.I - d.c.P) * H + scalar (d.c.A₁ / 2) * H ^ 2
  q + degreePart (-aTail * q - Λ * (u * du H + v * dv H)) m

/-- Cumulative (q,Λ) through degree m, used up to m = 3. First compute q
at the new degree, then invert 2 + the Euler field on that degree. -/
def sources (d : Data) : ℕ → Poly × Poly
  | 0 => (1, scalar d.c.I)
  | i + 1 =>
    let old := d.sources i
    let q := d.nextQ old.1 old.2 (i + 1)
    let pH := scalar d.c.P + scalar d.c.P₁ * d.potential
    let aH := scalar (-2 * d.c.I - d.c.P) + scalar d.c.A₁ * d.potential
    (q, old.2 + scalar (1 / ((i : ℝ) + 3)) * degreePart (-invF * pH - q * aH) (i + 1))

def longitudinal (d : Data) : Poly :=
  let pair := d.sources 3
  d.nextQ pair.1 pair.2 4

def lambda (d : Data) : Poly := (d.sources 3).2

end Data

end

end QS.RankOne
