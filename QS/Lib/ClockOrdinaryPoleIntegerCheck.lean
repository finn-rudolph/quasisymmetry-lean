module

public import QS.Lib.ClockOrdinaryPoleIntegerCode

namespace QS.ClockCurve.Curve.OrdinaryPole.Series.Integral

/-- Direct Q, N, M coefficient comparisons using the packed inputs. -/
public theorem fast_verified : fastTests = true := by decide +kernel

/-- Q₁ and the oscillator-free M, N comparison. -/
public theorem linear_verified : linearTests = true := by decide +kernel

end QS.ClockCurve.Curve.OrdinaryPole.Series.Integral
