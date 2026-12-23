module

public import QS.Defs.AxialData

/-! The oriented extension, product section and normalization at the core.
See `statements/CoreActionExtension.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- The open transverse disk of the solid cover. -/
def orbitDisk : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < 1}

/-- Product of a whole action orbit with a transverse disk through x.
The section is z ↦ X(0,z) and the longitude is action time. -/
structure IsOrbitProduct (U : Set E3) (Φ : ℝ → E3 → E3) (x : E3)
    (X : ℝ × ℝ × ℝ → E3) : Prop where
  smooth : ContDiffOn ℝ ∞ X solidCover
  isOpen : IsOpen (X '' solidCover)
  subset : X '' solidCover ⊆ U
  base : X (0, 0, 0) = x
  bijective_deriv : ∀ u ∈ solidCover, Function.Bijective (fderiv ℝ X u)
  fibers : ∀ u ∈ solidCover, ∀ w ∈ solidCover, X u = X w ↔ u.2 = w.2 ∧ SameAngle u.1 w.1
  equivariant : ∀ z ∈ orbitDisk, ∀ v t : ℝ, X (v + t, z) = Φ t (X (v, z))

/-- The extended action in the orientation of B on the core, with the
spatial conservation laws on all of U. The profiles A and a live on I. -/
structure HasCoreData (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ)
    (F₀ A₀ Ψ₀ : ℝ) : Prop where
  extended : IsExtendedAngularAction U Γ B s I Φ K Ψ A a
  strength_invariant : ∀ x ∈ U, ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x
  field_invariant : ∀ x ∈ U, ∀ v : ℝ, fderiv ℝ (Φ v) x (B x) = B (Φ v x)
  volume_invariant : ∀ x ∈ U, ∀ v : ℝ, LinearMap.det (fderiv ℝ (Φ v) x).toLinearMap = 1
  commute : ∀ x ∈ U, VectorField.lieBracket ℝ K B x = 0
  solenoidal : ∀ x ∈ U, divergence K x = 0
  axial : HasAxialStrength Γ B p F₀
  curvature_pos : ∀ x ∈ Γ, 0 < ‖fieldCurvature B x‖
  orbit : ∀ x ∈ Γ, Set.range (fun v => Φ v x) = Γ
  pairing_pos : 0 < A₀
  pairing : ∀ x ∈ Γ, angularPairing B K x = A₀
  generator : ∀ x ∈ Γ, K x = (A₀ / F₀) • B x
  value : ∀ x ∈ Γ, Ψ x = Ψ₀
  critical : ∀ x ∈ Γ, fderiv ℝ Ψ x = 0

/-- Near the axis, smooth ρ with dΨ = A dρ and one turn of K/A in time 2πA.
Positivity and the time assertions concern the whole product neighborhood. -/
def HasCoreProducts (U Γ : Set E3) (B : E3 → E3) (Φ : ℝ → E3 → E3)
    (K : E3 → E3) (Ψ : E3 → ℝ) : Prop :=
  ∀ x ∈ Γ, ∃ (X : ℝ × ℝ × ℝ → E3) (ρ : E3 → ℝ),
    IsOrbitProduct U Φ x X ∧
    let W := X '' solidCover
    let A := angularPairing B K
    let V := fun y => (A y)⁻¹ • K y
    Γ ⊆ W ∧ (∀ y ∈ W, 0 < A y) ∧
    ContDiffOn ℝ ∞ ρ W ∧ (∀ y ∈ Γ, ρ y = 0 ∧ fderiv ℝ ρ y = 0) ∧
    (∀ y ∈ W, fderiv ℝ Ψ y = A y • fderiv ℝ ρ y) ∧
    ContDiffOn ℝ ∞ V W ∧
    ∀ y ∈ W,
      let γ := fun t : ℝ => Φ (t / A y) y
      (∀ t : ℝ, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t) ∧
      γ (2 * Real.pi * A y) = y ∧
      ∀ t : ℝ, 0 < t → γ t = y → 2 * Real.pi * A y ≤ t

end QS
