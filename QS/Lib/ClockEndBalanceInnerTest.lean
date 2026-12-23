module

public import QS.Lib.ClockEndBalanceInnerCode

public section

namespace QS.ClockCurve.Curve.Rates.Band

theorem good : (List.range 39).all (fun i => (tag i).body.ok) = true := by decide +kernel
theorem leadingQ : testQ = true := by decide +kernel
theorem leadingM : testM = true := by decide +kernel

end QS.ClockCurve.Curve.Rates.Band
