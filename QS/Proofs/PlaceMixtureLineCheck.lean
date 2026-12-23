module

public import QS.Proofs.PlaceMixtureLineLower
public import QS.Data.PlaceMixtureLinearLeft
public import QS.Data.PlaceMixtureLinearRight

/-! Initial polynomials of the two K eliminations, from the linear
Taylor equations. The Bézout certificates are in `QS.Data.PlaceMixtureLinearLeft` and
`QS.Data.PlaceMixtureLinearRight`. -/

public section

namespace QS.PressurePlace.LiftJet.Line.Mix.Slope

open HalfUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000 -- Check all Taylor slots and pivots through order eight.

theorem left_ok : left.test [LinearLeft.p0,LinearLeft.p1,LinearLeft.p2,LinearLeft.p3] = true :=
  by decide +kernel

theorem right_ok : right.test
    [guarded LinearRight.p0,guarded LinearRight.p1,guarded LinearRight.p2] = true :=
  by decide +kernel

end QS.PressurePlace.LiftJet.Line.Mix.Slope
