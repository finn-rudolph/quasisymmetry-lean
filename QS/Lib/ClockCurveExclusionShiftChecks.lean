module
public import QS.Lib.ClockCurveExclusionShiftPack

public section

namespace QS.ClockCurve.Tilt

open ActiveClock Packed

theorem newQ_ok : test 2 (newQ.rewriteAll rules) = true := by decide +kernel

theorem newR_ok : test 0 (newR.rewriteAll rules) = true := by decide +kernel

end QS.ClockCurve.Tilt
