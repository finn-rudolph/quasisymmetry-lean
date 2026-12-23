module

public import QS.Lib.ClockZeroPlaceSmallCode

public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Small

-- Direct substitutions in the full signed N row and the determinant.
set_option maxHeartbeats 8000000 in
theorem verified : Checks := by
  constructor <;> decide +kernel

set_option maxRecDepth 1000000 in
-- All 7811 terms of 120 C₄₂ with the first oscillator retained.
set_option maxHeartbeats 8000000 in
theorem quartic : Disk.check = true := by decide +kernel

end QS.ClockCurve.Curve.ZeroPlace.Code.Small
