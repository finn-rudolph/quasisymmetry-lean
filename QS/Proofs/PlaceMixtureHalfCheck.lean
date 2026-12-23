module

public import QS.Proofs.PlaceMixtureHalfSchedule
public import QS.Data.PlaceMixtureHalfFast
public import QS.Data.PlaceMixtureHalfLeft
public import QS.Data.PlaceMixtureHalfRight

/-! Direct checks of the initial half-speed equations. The inputs
come from Bounded.formal on the original rows. The target equations
are precisely those in the three half-speed Bézout certificates in
`QS.Data.PlaceMixtureHalfFast`, `QS.Data.PlaceMixtureHalfLeft` and
`QS.Data.PlaceMixtureHalfRight`. -/

public section

namespace QS.PressurePlace.Pole.HalfSeries.Partner

open HalfUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000 -- Check all Taylor slots and pivots through order ten.

theorem fast_ok : fast.test [Fast.p0,Fast.p1,Fast.p2] = true := by decide +kernel

theorem left_ok : left.test [Left.p0,Left.p1,Left.p2,Left.p3] = true := by decide +kernel

theorem right_ok : right.test [Right.p0,Right.p1,Right.p2,Right.p3] = true := by decide +kernel

end QS.PressurePlace.Pole.HalfSeries.Partner
