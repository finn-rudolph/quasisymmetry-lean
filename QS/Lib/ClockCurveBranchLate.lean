module

public import QS.Lib.ClockCurveBranchGoals

/-! M and N after solving Riccati, Q and C. -/

public section
namespace QS.ClockCurve.Curve.Branch.Check
open ActiveClock
theorem halfM : eqn late frac (mul 8 m) (Form.times (.num (-27)) hm) = true := by decide +kernel
theorem halfN : eqn late frac (mul 16 nRow)
    (Form.prod [.num 3,.v 39,hn]) = true := by decide +kernel
end QS.ClockCurve.Curve.Branch.Check
