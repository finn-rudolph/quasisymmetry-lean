module

public import QS.Lib.ClockEndBalanceStationaryCode

/-! Large C₄₃ checks, separate from the smaller leading identities. -/

public section

namespace QS.ClockCurve.Curve.Rates.Stationary

open Envelope

theorem third_growth : stable 23 Level.d tailD = true := by decide +kernel
theorem third_leading : testN = true := by decide +kernel

end QS.ClockCurve.Curve.Rates.Stationary
