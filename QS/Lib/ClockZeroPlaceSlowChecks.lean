module

public import QS.Lib.ClockZeroPlaceSlowCode

public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Slow

set_option maxRecDepth 1000000 in
-- Substitute the full differential rows before selecting their slow faces.
set_option maxHeartbeats 16000000 in
theorem verified : Checks := by
  constructor <;> decide +kernel

end QS.ClockCurve.Curve.ZeroPlace.Code.Slow
