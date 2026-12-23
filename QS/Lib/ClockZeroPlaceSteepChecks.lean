module

public import QS.Lib.ClockZeroPlaceCombination

public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Fast

-- Direct substitutions in the full signed M and N rows.
set_option maxHeartbeats 8000000 in
theorem checks : Checks := by
  constructor <;> decide +kernel

-- Elimination of the spin and profiles from all four signed rows.
set_option maxHeartbeats 8000000 in
theorem second : Second.verified = true := by decide +kernel

end QS.ClockCurve.Curve.ZeroPlace.Code.Fast
