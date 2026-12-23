module

public import QS.Defs.PressureSources

/-! Frenet displacement and Cartesian pivots for the recurrence in `statements/PressureRows.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


namespace Pressure

/-- Polynomial components in the ordered orthonormal frame (N_f,L_f,T_f). -/
structure Triple where
  N : Poly
  L : Poly
  T : Poly

def dot (a b : Triple) : Poly := a.N * b.N + a.L * b.L + a.T * b.T

def det (a b c : Triple) : Poly :=
  (a.L * b.T - a.T * b.L) * c.N + (a.T * b.N - a.N * b.T) * c.L +
    (a.N * b.L - a.L * b.N) * c.T

def Xu (X : Triple) : Triple := ⟨du X.N, du X.L, du X.T⟩

def Xv (X : Triple) : Triple := ⟨dv X.N, dv X.L, dv X.T⟩

/-- X here represents displacement. The 1 in the tangent slot is Dγ. -/
def Xl (d : PressureData) (X : Triple) : Triple :=
  let k := axial d.k
  let τ := axial d.τ
  ⟨D X.N + k * X.T - τ * X.L, D X.L + τ * X.N, 1 + D X.T - k * X.N⟩

def W (d : PressureData) (X : Triple) : Triple :=
  let F := Xl d X
  let s := speed d.profiles
  ⟨F.N + s * R X.N, F.L + s * R X.L, F.T + s * R X.T⟩

def Pu (d : PressureData) (X : Triple) : Poly :=
  dot (W d X) (Xu X) - density d.profiles * (u * radial d - v * angular d.profiles)

def Pv (d : PressureData) (X : Triple) : Poly :=
  dot (W d X) (Xv X) - density d.profiles * (v * radial d + u * angular d.profiles)

def euler (d : PressureData) (X : Triple) : Poly :=
  u * Pu d X + v * Pv d X

def longResidual (d : PressureData) (X : Triple) : Poly :=
  dot (W d X) (Xl d X) - density d.profiles * longitudinal d.profiles

def jacResidual (d : PressureData) (X : Triple) : Poly :=
  det (Xu X) (Xv X) (Xl d X) - density d.profiles

/-- Degree m−1 of the curl divided by m+1. Take both disk derivatives
before extracting the homogeneous part. The next gradient cancels. -/
def terminal (d : PressureData) (X : Triple) (m : ℕ) : Poly :=
  scalar (1 / ((m : ℝ) + 1)) * degreePart (du (Pv d X) - dv (Pu d X)) (m - 1)

/-- Coefficient with v exponent i at the terminal degree, for i < m. -/
def column (d : PressureData) (X : Triple) (m i : ℕ) : ℝ → ℝ :=
  coeff (terminal d X m) (m - 1 - i) i

def leading (d : PressureData) : Triple :=
  ⟨axial (fun l => (d.k l)⁻¹) * u, axial d.k * (axial d.σ * u + v), 0⟩

/-- The first three pivots m, −2k and 1/k. The binormal integral
leaves the coefficient of u^m open. Used for m = 2,…,5. -/
def beforeFree (d : PressureData) (m : ℕ) (X : Triple) : Triple :=
  let t := scalar (1 / (m : ℝ)) * degreePart (euler d X) m
  let Y := { X with T := X.T - t }
  let a := axial (fun l => 1 / (2 * d.k l)) * degreePart (longResidual d Y) m
  let Z := { Y with N := Y.N + a }
  let b := axial d.k * integralV (degreePart (jacResidual d Z) (m - 1))
  { Z with L := Z.L - b }

/-- Solve column 1 after the first three pivots. -/
def free (d : PressureData) (m : ℕ) (X : Triple) (l : ℝ) : ℝ :=
  ((m : ℝ) + 1) * column d X m 1 l /
    ((m : ℝ) * ((m : ℝ) - 1) * d.profiles.n * d.k l)

/-- Add the whole solved displacement of degree m. -/
def advance (d : PressureData) (m : ℕ) (X : Triple) : Triple :=
  let Y := beforeFree d m X
  { Y with L := Y.L + axial (free d m Y) * u ^ m }

/-- Cumulative displacement through shape degree m, used only up to 5. -/
def shape (d : PressureData) : ℕ → Triple
  | 0 => ⟨0, 0, 0⟩
  | 1 => leading d
  | m + 2 => advance d (m + 2) (shape d (m + 1))

end Pressure

end

end QS
