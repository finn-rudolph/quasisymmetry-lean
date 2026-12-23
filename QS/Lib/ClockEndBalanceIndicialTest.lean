module

public import QS.Lib.ClockEndBalanceIndicialCode

public section

namespace QS.ClockCurve.Curve.Rates.Indicial

theorem checkedSlots : (List.range 39).all (fun i => (pair i).ok) = true := by decide +kernel
theorem checkedQ : testQ = true := by decide +kernel
theorem checkedC : testC = true := by decide +kernel
theorem checkedM : testM = true := by decide +kernel

end QS.ClockCurve.Curve.Rates.Indicial
