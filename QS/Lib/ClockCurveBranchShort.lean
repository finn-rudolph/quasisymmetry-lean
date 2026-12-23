module

public import QS.Lib.ClockCurveBranchGoals

/-! The two pivot comparisons, intermediate indicial factors and
order-5/2 equations before solving for U,V. -/

public section
namespace QS.ClockCurve.Curve.Branch.Check
theorem rQ : eqn at2 deg3 (mul 9 q) rq = true := by decide +kernel
theorem rC : eqn at2 deg3 cRow rc = true := by decide +kernel
theorem midQ : eqn middle frac (mul 4 q) mq = true := by decide +kernel
theorem midC : eqn middle frac (mul 16 cRow) mc = true := by decide +kernel
theorem halfQ : eqn at5 frac (mul 8 q) hq = true := by decide +kernel
theorem halfC : eqn at5 frac (mul 16 cRow) hc = true := by decide +kernel
end QS.ClockCurve.Curve.Branch.Check
