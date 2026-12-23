module

public import QS.Lib.IndependentClockExclusionSymbolRow
public import QS.Lib.ParticularAlgFastTop

/-! Verify the top Q,C expressions used by the particular-field
proof on the present, unreduced rows. The change to C is below this
weight. The pure projection removes only slots 19 to 24. -/

public section

namespace QS.ClockExclusion.Parameter

open Cert Edge PressurePlace.Face RowLift ParticularAlg

theorem radial_ok : Fast.radial.checks (peak 4 (pureRow jet_Q2_0)) = true := by decide +kernel
theorem angular_ok : Fast.angular.checks (peak 5 (pureRow jet_C_0)) = true := by decide +kernel
theorem q_low : good point.w point.w 1 1 (modeRow jet_Q2_0) = true := by decide +kernel
theorem c_low : good point.w point.w 2 2 (modeRow jet_C_0) = true := by decide +kernel

end QS.ClockExclusion.Parameter
