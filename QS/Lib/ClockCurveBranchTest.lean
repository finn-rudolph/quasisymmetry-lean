module

public import QS.Lib.ClockCurveBranchChecks

public section
namespace QS.ClockCurve.Curve.Branch.Check
open ActiveClock RowLift
theorem vq : verified data 2 jet_Q2_0 = true := by decide +kernel
theorem vc : verified data 3 jet_C_0 = true := by decide +kernel
theorem vm : verified data 2 jet_M_0 = true := by decide +kernel
theorem vn : verified data 4 jet_N_0 = true := by decide +kernel
theorem P : eqn at2 resonant combo quadratic = true := by decide +kernel
end QS.ClockCurve.Curve.Branch.Check
