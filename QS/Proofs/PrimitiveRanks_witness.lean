module

public import QS.Statements.PrimitiveRanks_witness
import QS.Proofs.FillingExampleFillings
import QS.Proofs.RotationExampleCore
import QS.Proofs.CoreExampleRanks
import QS.Proofs.CoreExampleControlsGeo

/-! The witnesses of `PrimitiveRanks`: ranks zero and two from `QS.Proofs.CoreExampleRanks`, the two
rank-one controls from `QS.Proofs.CoreExampleControlsGeo`. -/

open QS.FillingExample QS.RotationExample QS.CoreExample in
public theorem QS.PrimitiveRanks_witness.proof : QS.PrimitiveRanks_witness := fun p₀ =>
  ⟨isAngularFilling_resonant p₀, hasCoreData_resonant p₀, fun x _ => primitiveRank_zero x,
    isAngularFilling_varying p₀, hasCoreData_varying p₀, fun _ hx => primitiveRank_neg_s hx,
    hasRankOneFilling_vertical p₀, hasRankOneFilling_radial p₀⟩
