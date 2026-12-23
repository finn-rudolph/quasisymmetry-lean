module

public import QS.Defs.CoreAction

/-! Quotient by a free action in a smooth product through a critical orbit.
See `statements/PrimitiveRanks.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- Y = B/F on the nonvanishing region of B. -/
noncomputable def boozerField (B : E3 → E3) (x : E3) : E3 :=
  (strengthSq B x)⁻¹ • B x

/-- Restriction of the action primitive to the section at longitude zero. -/
def diskPrimitive (X : ℝ × ℝ × ℝ → E3) (Ψ : E3 → ℝ) (z : ℝ × ℝ) : ℝ :=
  Ψ (X (0, z))

/-- Signed density of the contraction of F times volume with K,
evaluated on the ordered pair of disk coordinate vectors. -/
noncomputable def quotientDensity (B K : E3 → E3) (X : ℝ × ℝ × ℝ → E3)
    (u : ℝ × ℝ × ℝ) : ℝ :=
  strengthSq B (X u) * inner ℝ (K (X u))
    (cross (fderiv ℝ X u (0, 1, 0)) (fderiv ℝ X u (0, 0, 1)))

/-- In the orbit product X, Y has longitudinal speed q and disk velocity Z.
With signed area density j the convention is ι_Z ω = −dΨ. -/
structure HasHamiltonianProjection (B K : E3 → E3) (Ψ : E3 → ℝ) (X : ℝ × ℝ × ℝ → E3)
    (q j : ℝ × ℝ → ℝ) (Z : ℝ × ℝ → ℝ × ℝ) : Prop where
  speed_smooth : ContDiffOn ℝ ∞ q orbitDisk
  density_smooth : ContDiffOn ℝ ∞ j orbitDisk
  projected_smooth : ContDiffOn ℝ ∞ Z orbitDisk
  center : Z (0, 0) = 0
  nonzero : ∀ z ∈ orbitDisk, j z ≠ 0
  field : ∀ z ∈ orbitDisk, ∀ v : ℝ,
    boozerField B (X (v, z)) = fderiv ℝ X (v, z) (q z, Z z)
  primitive : ∀ z ∈ orbitDisk, ∀ v : ℝ, Ψ (X (v, z)) = diskPrimitive X Ψ z
  density : ∀ z ∈ orbitDisk, ∀ v : ℝ, j z = quotientDensity B K X (v, z)
  hamiltonian : ∀ z ∈ orbitDisk, ∀ w : ℝ × ℝ,
    j z * ((Z z).1 * w.2 - (Z z).2 * w.1) = -(fderiv ℝ (diskPrimitive X Ψ) z w)

end QS
