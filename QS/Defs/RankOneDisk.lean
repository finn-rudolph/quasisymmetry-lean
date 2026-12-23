module

public import QS.Defs.ActionAverage
public import QS.Defs.DiskScaling
public import QS.Defs.DiskGauges

/-! The actual strength and area chart in statements/RankOneDisk.md.
The longitude l is arclength on the axis, the disk coordinates are x,y.
The sign acts on space by the identity or by central inversion. -/

@[expose] public section

namespace QS.RankOne

open scoped ContDiff

noncomputable section

def spatial (c : DiskScale) (ε : ℝ) (u : E3) : E3 := ε • c.dilate u

def original (c : DiskScale) (ε : ℝ) (u : E3) : E3 := c.original (ε • u)

def field (c : DiskScale) (ε : ℝ) (B : E3 → E3) (u : E3) : E3 := ε • c.field B (ε • u)

def pressure (c : DiskScale) (ε : ℝ) (p : E3 → ℝ) (u : E3) : ℝ := c.pressure p (ε • u)

/-- radius and δ bound the area coordinates and the primitive profile domain
respectively. The true fluctuation has scalar coefficient ρ relative to dH. -/
structure Disk where
  radius : ℝ
  δ : ℝ
  g : ℝ
  X : ℝ × ℝ × ℝ → E3
  H : ℝ × ℝ → ℝ
  q : ℝ × ℝ → ℝ
  Λ : ℝ × ℝ → ℝ
  a : ℝ → ℝ
  p : ℝ → ℝ
  ρ : ℝ × ℝ × ℝ → ℝ

namespace Disk

def base (d : Disk) : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 < d.radius ^ 2}

def domain (d : Disk) : Set (ℝ × ℝ × ℝ) := Set.univ ×ˢ d.base

def period (d : Disk) : ℝ := 2 * Real.pi * d.g

def axis (d : Disk) (l : ℝ) : E3 := d.X (l, 0)

def Xl (d : Disk) (u : ℝ × ℝ × ℝ) : E3 := fderiv ℝ d.X u (1, 0, 0)

def Xx (d : Disk) (u : ℝ × ℝ × ℝ) : E3 := fderiv ℝ d.X u (0, 1, 0)

def Xy (d : Disk) (u : ℝ × ℝ × ℝ) : E3 := fderiv ℝ d.X u (0, 0, 1)

def Hx (d : Disk) (z : ℝ × ℝ) : ℝ := fderiv ℝ d.H z (1, 0)

def Hy (d : Disk) (z : ℝ × ℝ) : ℝ := fderiv ℝ d.H z (0, 1)

/-- Coordinate components of B/F in order l,x,y. -/
def Y (d : Disk) (z : ℝ × ℝ) : ℝ × ℝ × ℝ := (d.q z, -d.Hy z, d.Hx z)

/-- Relative estimates for ρ on a possibly smaller disk for each pair of orders. -/
def RelativeBounds (d : Disk) : Prop :=
  ∀ i n : ℕ, ∃ r C : ℝ, 0 < r ∧ r ≤ d.radius ∧ 0 < C ∧
    ∀ (l : ℝ) (z : ℝ × ℝ), z.1 ^ 2 + z.2 ^ 2 < r ^ 2 →
      ‖iteratedFDeriv ℝ i d.ρ (l, z)‖ ≤ C * (|d.Hx z| + |d.Hy z|) ^ n

end Disk

/-- The physical equations in normalized coordinates. Pressure and pairing
are smooth from the right in H. The two disk pairings include the actual
transported term even though it has zero jets at the center. -/
structure IsStrengthDisk (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) (d : Disk) : Prop where
  equilibrium : IsEquilibrium U B p
  radius_pos : 0 < d.radius
  endpoint_pos : 0 < d.δ
  g_pos : 0 < d.g
  smooth : ContDiffOn ℝ ∞ d.X d.domain
  image : d.X '' d.domain ⊆ U
  fibers : ∀ u ∈ d.domain, ∀ v ∈ d.domain,
    d.X u = d.X v ↔ u.2 = v.2 ∧ ∃ a : ℤ, u.1 - v.1 = (a : ℝ) * d.period
  closed_axis : IsClosedCurve d.axis d.period
  smooth_axis : ContDiff ℝ ∞ d.axis
  unit_speed : ∀ l, ‖deriv d.axis l‖ = 1
  curvature_pos : ∀ l, 0 < Frenet.curvature d.axis l
  strength_pos : ∀ z ∈ d.base, 0 < 1 + z.1
  strength : ∀ u ∈ d.domain, ‖B (d.X u)‖ = 1 + u.2.1
  area : ∀ u ∈ d.domain, (1 + u.2.1) ^ 2 * inner ℝ (d.Xx u) (cross (d.Xy u) (d.Xl u)) = 1
  H_smooth : ContDiffOn ℝ ∞ d.H d.base
  H_zero : d.H 0 = 0
  critical : fderiv ℝ d.H 0 = 0
  strict : ∀ z ∈ d.base, z ≠ 0 → 0 < d.H z ∧ fderiv ℝ d.H z ≠ 0
  H_range : ∀ z ∈ d.base, d.H z ∈ Set.Ico 0 d.δ
  pairing_smooth : ContDiffOn ℝ ∞ d.a (Set.Ico 0 d.δ)
  pressure_smooth : ContDiffOn ℝ ∞ d.p (Set.Ico 0 d.δ)
  pairing_pos : ∀ z ∈ d.base, 0 < d.a (d.H z)
  pairing_unit : d.a 0 = 1
  pressure_eq : ∀ u ∈ d.domain, p (d.X u) = d.p (d.H u.2)
  speed_smooth : ContDiffOn ℝ ∞ d.q d.base
  speed_pos : ∀ z ∈ d.base, 0 < d.q z
  velocity : ∀ u ∈ d.domain, B (d.X u) = (1 + u.2.1) ^ 2 • fderiv ℝ d.X u (d.Y u.2)
  lambda_smooth : ContDiffOn ℝ ∞ d.Λ d.base
  normalized : ∀ z ∈ d.base, d.a (d.H z) * d.q z = 1 - d.Λ z * fderiv ℝ d.H z z
  force : ∀ z ∈ d.base,
    2 * d.Λ z + fderiv ℝ d.Λ z z =
      -BoozerDisk.slope d.p (d.H z) / (1 + z.1) ^ 2 - d.q z * BoozerDisk.slope d.a (d.H z)
  covariant_l : ∀ u ∈ d.domain, inner ℝ (B (d.X u)) (d.Xl u) = d.a (d.H u.2)
  covariant_x : ∀ u ∈ d.domain,
    inner ℝ (B (d.X u)) (d.Xx u) = -u.2.2 * d.Λ u.2 + d.ρ u * d.Hx u.2
  covariant_y : ∀ u ∈ d.domain,
    inner ℝ (B (d.X u)) (d.Xy u) = u.2.1 * d.Λ u.2 + d.ρ u * d.Hy u.2
  multiplier_smooth : ContDiffOn ℝ ∞ d.ρ d.domain
  multiplier_periodic : ∀ z ∈ d.base, Function.Periodic (fun l => d.ρ (l, z)) d.period
  multiplier_mean : ∀ z ∈ d.base, (∫ l in (0 : ℝ)..d.period, d.ρ (l, z)) = 0
  transported : ∀ u ∈ d.domain, fderiv ℝ d.ρ u (d.Y u.2) = 0
  bounds : d.RelativeBounds

/-- Identify the same core and angular action after the change of units.
The scalar multiplying dH is computed from the original angular potential. -/
structure Covers (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (Φ : ℝ → E3 → E3)
    (K : E3 → E3) (Ψ : E3 → ℝ) (F₀ A₀ Ψ₀ ε : ℝ) (c : DiskScale) (d : Disk) : Prop where
  strength_pos : 0 < c.b₀
  length_pos : 0 < c.d
  strength : c.b₀ ^ 2 = F₀
  speed : d.g = c.d * A₀ / c.b₀
  disk : IsStrengthDisk (spatial c ε '' U) (field c ε B) (pressure c ε p) d
  core : Set.range d.axis = spatial c ε '' Γ
  action : ∀ z ∈ d.base, ∀ l v : ℝ,
    d.X (l + d.g * v, z) = spatial c ε (Φ v (original c ε (d.X (l, z))))
  generator : ∀ u ∈ d.domain, d.g • d.Xl u = spatial c ε (K (original c ε (d.X u)))
  primitive : ∀ u ∈ d.domain,
    d.g * d.H u.2 = ε * c.d ^ 2 * (Ψ (original c ε (d.X u)) - Ψ₀) / c.b₀
  multiplier : ∀ u ∈ d.domain,
    d.ρ u = ε * A₀ / c.b₀ * defectPotential B Φ (original c ε (d.X u))

end

end QS.RankOne
