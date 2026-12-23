module

public import QS.Lib.ClockOrdinaryPoleLinearCode

/-! Directly check the two linear tilt tests from the packed M,N rows, including the cancellation of
a(0). -/

namespace QS.ClockCurve.Curve.OrdinaryPole.Linear

public theorem verified : checks = true := by decide +kernel

end QS.ClockCurve.Curve.OrdinaryPole.Linear
