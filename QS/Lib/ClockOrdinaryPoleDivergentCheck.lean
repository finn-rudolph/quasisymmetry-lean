module

public import QS.Lib.ClockOrdinaryPoleDivergentPlan

namespace QS.ClockCurve.Curve.OrdinaryPole.Series.Divergent

/-- Fractional coefficient test in the two indicial equations. -/
public theorem frac_verified : fracTests = true := by decide +kernel

-- Raise the heartbeat limit for computing the four rows through M₆ and N₃
-- and eliminating the degree-eight and degree-eleven polynomials in one
-- reduction.
set_option maxHeartbeats 1000000000 in
/-- Direct kernel computation from the existing four rows. -/
public theorem verified : checkAll = true := by decide +kernel

end QS.ClockCurve.Curve.OrdinaryPole.Series.Divergent
