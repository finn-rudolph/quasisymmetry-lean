module

public import QS.Lib.ClockSpinCode

/-! Q and C at order two and full speed. The terms independent of
the new coefficients are kept separate for comparison and conjugation. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock RowLift Form

noncomputable section

def H := Form.plus (times (num 2) A) pp

def qConst := sum [prod [num 2,H,g,Form.plus V (num 1)],neg pp,
  prod [num 7,sq g,sq V],prod [num (-14),sq g,V],times (num (-12)) (sq g),
  times g (sq V),prod [num (-4),g,W],times (num (-2)) g,neg (sq W),times (num 2) W]

def qFull := prod [num 2,sum [times (sum [H,times (num (-6)) g,num (-1)]) l,
  prod [num 2,g,M],times (Form.plus (times (num 4) g) (num 1)) T,qConst]]

def cConst := sum [times (num 6) (sq H),prod [num 12,H,W],prod [num 34,H,g,V],
  prod [num (-2),H,g],prod [num 2,H,V],times (num (-12)) A,
  times (num (-16)) G,prod [num 94,sq g,sq V],prod [num (-216),sq g,V],
  times (num (-220)) (sq g),prod [num 12,g,sq V],prod [num 36,g,V,W],
  prod [num (-36),g,V],prod [num (-108),g,W],times (num (-38)) g,
  prod [num 12,V,W],times (num (-2)) V,times (num (-6)) (sq W),times (num (-28)) W]

def cFull := prod [num 6,t,sum [times (sum [times (num 6) H,times (num (-44)) g,num (-8)]) l,
  times (Form.plus (times (num 24) g) (num 2)) M,
  times (Form.plus (times (num 42) g) (num 9)) T,cConst]]

theorem fullQ : test 2 jet_Q2_0 1 fullRules qFull = true := by decide +kernel

theorem fullC : test 3 jet_C_0 1 fullRules cFull = true := by decide +kernel

end

end QS.ClockCurve.Curve.SpinJet
