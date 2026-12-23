module

public import QS.Lib.ClockOrdinaryPoleIndicial

namespace QS.ClockCurve.Curve.OrdinaryPole.Series.Indicial

/-- Use the packed equations at a putative fractional exponent. -/
public theorem fast_verified : tests false = true := by decide +kernel

public theorem linear_verified : tests true = true := by decide +kernel

end QS.ClockCurve.Curve.OrdinaryPole.Series.Indicial
