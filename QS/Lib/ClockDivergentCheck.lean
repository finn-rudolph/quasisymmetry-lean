module

public import QS.Lib.ClockDivergentCode

/-! One direct comparison on the original raw disk tables for the three
specializations of the same projected equation. No solved jets are stored. -/

public section

namespace QS.ClockCurve.Curve.Divergent

-- Project the two raw quartic rows through order three and check the whole
-- triangular reduction, including all polynomial multiplication guards.
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 1000000 in
theorem tests : third.test = true ∧ second.test = true ∧ seven.test = true := by
  decide +kernel

end QS.ClockCurve.Curve.Divergent
