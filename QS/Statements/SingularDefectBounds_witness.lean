module

public import QS.Defs.RankExamples

@[expose] public section

namespace QS

open FillingExample

/-- The resonant and radial examples give critical orbits both on regular
tori and on a rank-one axis.
See `statements/SingularDefectBounds.md`. -/
def SingularDefectBounds_witness : Prop :=
  ∀ p₀ : ℝ,
    IsAngularFilling U Γ resonant (fun _ => p₀) s I ∧
    IsExtendedAngularAction U Γ resonant s I
      (rotatePoint 0 north) (cross north) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
    (∀ x ∈ U, fderiv ℝ (fun _ : E3 => (0 : ℝ)) x = 0 ∧
      primitiveHessian (fun _ => 0) x = 0 ∧ primitiveRank (fun _ => 0) x = 0) ∧
    HasRankOneFilling radialPrimitive id p₀

end QS
