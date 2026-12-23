module

public import QS.Lib.ClockEndBalanceReverseCode

/-! Kernel check of the negative-orientation M,N combination.
The application is Stationary.reverse_eq. -/

public section

namespace QS.ClockCurve.Curve.Rates.Stationary.Reverse

theorem verified : test = true := by decide +kernel

end QS.ClockCurve.Curve.Rates.Stationary.Reverse
