module
public import QS.Lib.ClockCurveExclusionLiftCode

/-! Exact comparisons with the four reduced integer rows.
Use Q before C, C before M,N. No leading mode is divided out. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift

open RowLift

theorem first : check 2 jet_Q2_0 profile qGoal = true := by decide +kernel

theorem second : check 3 jet_C_0 (ra :: profile) cGoal = true := by decide +kernel

theorem third : check 2 jet_M_0 (rs :: ra :: profile) mGoal = true := by decide +kernel

theorem fourth : check 4 jet_N_0 (rs :: ra :: profile) nGoal = true := by decide +kernel

end QS.ClockCurve.Curve.Slice.Lift
