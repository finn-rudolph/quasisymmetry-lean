module

public import QS.Proofs.PlaceMixtureSum
public import QS.Data.PlaceMixtureEnd0
public import QS.Data.PlaceMixtureEnd1
public import QS.Data.PlaceMixtureEnd2

/-! Direct checks of the initial equations in the three Bézout eliminations, from the actual Q,C,M
rows. Constants here are the contents left after clearing numeric denominators by 3528. -/

public section

namespace QS.PressurePlace.LiftJet.Spin.Pull.Branch

open SpinEnd Face

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000 -- Pull back all three rows and check their leading coefficients.

theorem qSlow : slow.slowCheck rowQ (3528^10) (3*3528^9)
    Case2.p0 Case2.p1 Case2.p2 Case2.p3 = true := by decide +kernel

theorem qMain : main.Qcheck rowQ true (784*3528^5) (392*3528^5)
    Case0.p0 Case0.p1 Case0.p2 = true := by decide +kernel

theorem qExc : exceptional.Qcheck rowQ false (196*3528^5) (196*3528^5)
    Case1.p0 Case1.p1 Case1.p2 = true := by decide +kernel

-- The C and M determinant checks use more than six million heartbeats.
set_option maxHeartbeats 1000000000

theorem detMain : main.detCheck rowC cleanM true (-196608*3528^26) 5 2 Case0.p3 = true := by
  decide +kernel

theorem detExc : exceptional.detCheck rowC cleanM false (-393216*3528^26) 0 0 Case1.p3 = true := by
  decide +kernel

end QS.PressurePlace.LiftJet.Spin.Pull.Branch
