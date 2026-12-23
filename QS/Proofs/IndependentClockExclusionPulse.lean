module

public import QS.Lib.IndependentClockExclusionPulse

/-! The single fifth-order check on the original four jets. -/

public section

namespace QS.ClockExclusion.Series.Pulse

theorem verified : onlyScalars (normal residual) = true := by decide +kernel

end QS.ClockExclusion.Series.Pulse
