module

public import QS.Defs.NormalJets
public import QS.Defs.SingularOrbit

@[expose] public section

namespace QS

/-- Near any critical orbit of rank at most one, including regular zero-speed
orbits, all derivatives of h and r_h are bounded by every power of |dΨ|.
See `statements/SingularDefectBounds.md`. -/
def SingularDefectBounds : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsExtendedAngularAction U Γ B s I Φ K Ψ A a →
          (∀ x ∈ U \ Γ, a (s x) = 0 → fderiv ℝ Ψ x = 0 ∧ primitiveRank Ψ x ≤ 1) ∧
          ∀ x ∈ U, fderiv ℝ Ψ x = 0 → primitiveRank Ψ x ≤ 1 →
            HasRelativeDefectBounds U B Φ Ψ x ∧ HasNilpotentProjection U B Φ K Ψ x

end QS
