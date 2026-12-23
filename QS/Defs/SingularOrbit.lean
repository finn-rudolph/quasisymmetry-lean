module

public import QS.Defs.ActionAverage
public import QS.Defs.OrbitDisk

/-! Local estimates near a singular critical orbit. See `statements/SingularDefectBounds.md`. -/

@[expose] public section

namespace QS

/-- The disk velocity divided by the longitudinal speed q has square-zero
linearization at the center. The product is chosen with q nowhere zero. -/
def HasNilpotentProjection (U : Set E3) (B : E3 → E3) (Φ : ℝ → E3 → E3)
    (K : E3 → E3) (Ψ : E3 → ℝ) (x : E3) : Prop :=
  ∃ (X : ℝ × ℝ × ℝ → E3) (q j : ℝ × ℝ → ℝ) (Z : ℝ × ℝ → ℝ × ℝ),
    IsOrbitProduct U Φ x X ∧ HasHamiltonianProjection B K Ψ X q j Z ∧
    (∀ z ∈ orbitDisk, q z ≠ 0) ∧
    let D := fderiv ℝ (fun z => (q z)⁻¹ • Z z) (0, 0)
    ∀ v : ℝ × ℝ, D (D v) = 0

/-- Full spatial derivatives on a neighborhood of the whole orbit.
Both the constant and the neighborhood may depend on the two orders. -/
def HasRelativeDefectBounds (U : Set E3) (B : E3 → E3) (Φ : ℝ → E3 → E3)
    (Ψ : E3 → ℝ) (x : E3) : Prop :=
  ∀ m n : ℕ, ∃ W : Set E3, IsOpen W ∧ Set.range (fun v => Φ v x) ⊆ W ∧ W ⊆ U ∧
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W,
      ‖iteratedFDeriv ℝ m (currentDefect B Φ) y‖ +
        ‖iteratedFDeriv ℝ m (defectPotential B Φ) y‖ ≤ C * ‖fderiv ℝ Ψ y‖ ^ n

end QS
