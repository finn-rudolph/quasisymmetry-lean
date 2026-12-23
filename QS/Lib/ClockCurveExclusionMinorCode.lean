module

public import QS.Lib.ClockCurveExclusionFractionCode

/-! The dependence of the first variation of M on the profile
coefficients factors through the first variation of Q. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift.Frac

open ActiveClock Form RowLift

noncomputable section

def X := sum [
  times (Form.plus (times (num 232) L) (num (-852))) (sq g),
  times (Form.plus (times (num 64) L) (num (-184))) g,num 2]

def Y := times t (sum [
  times (sum [times (num 248) (sq L),times (num (-1280)) L,num 1324]) g,
  times (num (-6)) (sq L),times (num 22) L,num (-44)])

def third := prod [num (-6),n,Form.plus (lin X Y) (prod [num 3,Lift.D,lin U V])]

theorem m : check 2 jet_M_0 third = true := by decide +kernel

end

end QS.ClockCurve.Curve.Slice.Lift.Frac
