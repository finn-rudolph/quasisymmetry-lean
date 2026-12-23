module

public import QS.Lib.ClockOrdinaryPoleComboCode

namespace QS.ClockCurve.Curve.OrdinaryPole.Signed.Combo

/-- Verify N − 4(b−2)M on the signed leading terms. -/
public theorem verified : checks = true := by decide +kernel

end QS.ClockCurve.Curve.OrdinaryPole.Signed.Combo
