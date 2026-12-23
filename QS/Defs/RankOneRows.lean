module

public import QS.Defs.RankOneSources
public import QS.Defs.PressureShape

/-! The moving area basis of the rank-one strength disk. The triple, its component
derivatives and its determinant come from `PressureShape`. The metric and geometric
equations are those of the rank-one disk. See `statements/RankOneDisk.md`. -/

@[expose] public section

namespace QS.RankOne.Data

open Pressure
open scoped ContDiff

noncomputable section

/-- Metric of (N/k, kL, T). This basis has determinant one. -/
def metric (d : Data) (a b : Triple) : Poly :=
  axial (fun l => (d.K l)⁻¹) * a.N * b.N + axial d.K * a.L * b.L + a.T * b.T

/-- Action of B/F at fixed moving coordinates x,z in the axial derivative. -/
def advect (d : Data) (a : Poly) : Poly :=
  d.longitudinal * D a - dv d.potential * du a +
    (du d.potential + d.longitudinal * axial (deriv d.s) * u) * dv a

/-- Components of the physical velocity B/F, including the derivative
of the basis and the unit tangent from the base position. -/
def velocity (d : Data) (U : Triple) : Triple :=
  let K := axial d.K
  let q := d.longitudinal
  let L := axial d.L₀
  let τ := axial d.τ
  ⟨d.advect U.N + q * (-L * U.N - K * τ * U.L + K * U.T),
   d.advect U.L + q * (L * U.L + axial (fun l => d.τ l / d.K l) * U.N),
   d.advect U.T + q * (1 - U.N)⟩

def E₁ (d : Data) (U : Triple) : Poly :=
  d.metric (d.velocity U) (Xu U) + d.lambda * invF * v

def E₂ (d : Data) (U : Triple) : Poly :=
  d.metric (d.velocity U) (Xv U) - d.lambda * invF * u

def normResidual (d : Data) (U : Triple) : Poly :=
  d.metric (d.velocity U) (d.velocity U) - invF

def areaResidual (d : Data) (U : Triple) : Poly :=
  det (Xu U) (Xv U) (d.velocity U) - d.longitudinal * invF

/-- Raw curl R_m. Differentiate before taking degree m−1. -/
def residual (d : Data) (U : Triple) (m : ℕ) : Poly :=
  degreePart (du (d.E₂ U) - dv (d.E₁ U)) (m - 1)

/-- Tangent, normal and binormal solves at one degree, with zero
integration constant at z=0. -/
def triangular (d : Data) (m : ℕ) (U : Triple) : Triple :=
  let w := scalar (1 / (m : ℝ)) * degreePart (u * d.E₁ U + v * d.E₂ U) m
  let V := { U with T := U.T - w }
  let n := scalar (1 / 2) * degreePart (d.normResidual V) m
  let Z := { V with N := V.N + n }
  { Z with L := Z.L - integralV (degreePart (d.areaResidual Z) (m - 1)) }

def addFree (m : ℕ) (U : Triple) (f : ℝ → ℝ) : Triple :=
  { U with L := U.L + axial f * u ^ m }

/-- In V solve the z column. In L the input function must be retained. -/
def selectFree (d : Data) (m : ℕ) (U : Triple) (l : ℝ) : ℝ :=
  if d.c.b = 0 then d.f m l
  else coeff (d.residual U m) (m - 2) 1 l /
    ((m : ℝ) * ((m : ℝ) - 1) * d.c.b * d.K l)

/-- Cumulative displacement in (N/k,kL,T) through degree m, used for m ≤ 4. -/
def shape (d : Data) : ℕ → Triple
  | 0 => ⟨0, 0, 0⟩
  | 1 => ⟨u, v, 0⟩
  | i + 2 =>
    let U := d.triangular (i + 2) (d.shape (i + 1))
    addFree (i + 2) U (d.selectFree (i + 2) U)

def before (d : Data) (m : ℕ) : Triple := d.triangular m (d.shape (m - 1))

/-- R⁰_mi before the free addition, for 0 ≤ i < m. -/
def initial (d : Data) (m i : ℕ) : ℝ → ℝ :=
  coeff (d.residual (d.before m) m) (m - 1 - i) i

/-- R_mi after the addition, for 0 ≤ i < m. -/
def row (d : Data) (m i : ℕ) : ℝ → ℝ :=
  coeff (d.residual (d.shape m) m) (m - 1 - i) i

/-- The two changes of column for a trial f, retaining the whole earlier shape. -/
def increment (d : Data) (m : ℕ) (f : ℝ → ℝ) : Poly :=
  let M : ℝ := m
  axial (fun l => M * d.K l * (deriv f l - (M + 1) * d.X l * f l)) * u ^ (m - 1) -
    axial (fun l => M * (M - 1) * d.c.b * d.K l * f l) * u ^ (m - 2) * v

/-- Free identities, including the full binormal cubic for a recentered strength slice. -/
structure FreeIdentitiesOn (d : Data) (J : Set ℝ) : Prop where
  change : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f J →
    ∀ i : ℕ, i < m → ∀ l ∈ J,
      coeff (d.residual (addFree m (d.before m) f) m) (m - 1 - i) i l =
        d.initial m i l + coeff (d.increment m f) (m - 1 - i) i l
  recentered : d.c.b = 0 → ∀ l ∈ J,
    d.row 2 1 l = 4 * deriv d.energy l +
      d.K l * (d.c.d₃ - 2 * d.s l * d.c.e + d.s l ^ 2 * d.c.j) + d.c.j / d.K l

/-- The six rows in gauge V, with all three algebraic solves built into the shape.
The first four yield the reduced system in `statements/TransverseKernelRigidity.md`. -/
def TransverseRowsOn (d : Data) (J : Set ℝ) : Prop :=
  ∀ l ∈ J, d.row 2 0 l = 0 ∧ d.row 3 2 l = 0 ∧ d.row 3 0 l = 0 ∧
    d.row 4 3 l = 0 ∧ d.row 4 2 l = 0 ∧ d.row 4 0 l = 0

/-- The lower L rows, including the equations prescribing Df₂,Df₃. -/
def LowerRowsOn (d : Data) (J : Set ℝ) : Prop :=
  ∀ l ∈ J, d.row 2 0 l = 0 ∧ d.row 2 1 l = 0 ∧
    d.row 3 0 l = 0 ∧ d.row 3 1 l = 0 ∧ d.row 3 2 l = 0

/-- The rows in gauge L for the mixed cubic case, before division by G or e. -/
def MixedRowsOn (d : Data) (J : Set ℝ) : Prop :=
  d.LowerRowsOn J ∧ ∀ l ∈ J, d.row 4 2 l = 0 ∧ d.row 4 3 l = 0

end

end QS.RankOne.Data
