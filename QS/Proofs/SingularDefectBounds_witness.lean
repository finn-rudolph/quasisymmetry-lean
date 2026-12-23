module

public import QS.Statements.SingularDefectBounds_witness
import QS.Proofs.FillingExampleFillings
import QS.Proofs.RotationExampleFillings
import QS.Proofs.CoreExampleRanks
import QS.Proofs.CoreExampleControlsGeo

/-! The witnesses of `SingularDefectBounds`: the flat resonant primitive from
`QS.Proofs.CoreExampleRanks`, the radial rank-one example from
`QS.Proofs.CoreExampleControlsGeo`. -/

open QS.FillingExample QS.RotationExample QS.CoreExample in
public theorem QS.SingularDefectBounds_witness.proof : QS.SingularDefectBounds_witness := fun p₀ =>
  ⟨isAngularFilling_resonant p₀, extended_resonant,
    fun x _ => ⟨fderiv_const_apply 0, primitiveHessian_zero x, primitiveRank_zero x⟩,
    hasRankOneFilling_radial p₀⟩
