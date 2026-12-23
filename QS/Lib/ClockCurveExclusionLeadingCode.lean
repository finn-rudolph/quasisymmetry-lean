module

public import QS.Lib.ClockCurveExclusionLiftCode

/-! The two leading profiles, read in Q and then M. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift

open ActiveClock Form RowLift

noncomputable section

def init (i : ℕ) : Pair := ⟨packed (parts i).1,Pair.zeroP⟩

def initial (l : Cert.CPoly) (rules : List Packed.Rule) (goal : Form) :=
  verified false init 2 l &&
  Packed.check (side (reduce false init 2 l).hi rules) (side (asPacked goal) [])

def qInit := prod [num 3,sq n,sum [times (num 2) (v 25),prod [num (-2),J,v 26],
  times (num (-2)) (v 27),num (-1),times (num (-6)) g]]

def mInit := prod [num 24,sq n,sum [times (num 6) (v 28),prod [num (-6),J,v 29],
  times (num (-6)) (v 30),num (-1),times (num (-8)) g,times (num (-58)) (sq g)]]

theorem initial_Q : initial jet_Q2_0 [] qInit = true := by decide +kernel
theorem initial_M : initial jet_M_0 [rb,rb] mInit = true := by decide +kernel

end

end QS.ClockCurve.Curve.Slice.Lift
