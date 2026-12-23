module

public import QS.Lib.ClockLeadingMatchComparison

/-! The direct check of both comparisons on the same unrestricted input. -/

public section

namespace QS.ClockCurve.Curve.LeadingMatch

-- Form the differential combination on all 7811 terms and check both sets of weights.
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 1000000 in
theorem verified : test false = true ∧ test true = true := by decide +kernel

end QS.ClockCurve.Curve.LeadingMatch
