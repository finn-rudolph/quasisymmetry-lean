module

public import QS.Lib.ClockZeroPlaceLoss

public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code

-- Compare the full raw Q,C,M rows with their indicial parts.
set_option maxHeartbeats 4000000 in
theorem initial : Initial := by
  constructor <;> decide +kernel

-- Compare both signed equations with the particular faces through loss four.
set_option maxHeartbeats 4000000 in
theorem losses : Loss := by
  constructor <;> decide +kernel

end QS.ClockCurve.Curve.ZeroPlace.Code
