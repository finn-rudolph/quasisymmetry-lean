module

public import QS.Lib.ClockSpinFullCheck

/-! The slow signature in Q,C,M. Top values use arbitrary signed
speed R. At R = 2/3 and t² = −1 only the first three rows at
order one, and Q,C at order two, are needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock Form RowLift

noncomputable section

def leadRules := rule 1 42 (Form.plus R (num (-1))) :: smallRules

def topQ := sum [prod [num 4,R,sq t],R,neg (sq t),num 1]

def topC := sum [times (num 9) (sq R),prod [num 74,R,sq t],times (num 5) R,
  times (num (-20)) (sq t),num 22]

def topM := sum [prod [num (-3),H,topQ],prod [num 96,sq R,sq (sq t)],
  prod [num 102,sq R,sq t],times (num 6) (sq R),prod [num 804,R,sq (sq t)],
  prod [num 76,R,sq t],R,times (num (-200)) (sq (sq t)),times (num 265) (sq t),num (-21)]

theorem leadQ : testTop 2 jet_Q2_0 1 leadRules
    (prod [num (-6),sq n,topQ]) = true := by decide +kernel

theorem leadC : testTop 3 jet_C_0 1 leadRules
    (prod [num (-6),sq n,t,topC]) = true := by decide +kernel

theorem leadM : testTop 2 jet_M_0 1 leadRules
    (prod [num (-6),sq n,topM]) = true := by decide +kernel

def oneQ := sum [times (num (-28)) U,times (num 126) V,times (num 63) d,num (-459)]

def oneC := sum [times (num (-44)) U,times (num 306) V,times (num 138) d,
  times (num (-12)) W,num (-1041)]

def oneM := sum [times (num 560) A,prod [num (-36),U,d],times (num 2376) U,
  prod [num 162,V,d],times (num (-11916)) V,times (num 81) (sq d),
  times (num (-5921)) d,times (num 336) W,num 39910]

theorem liftQ : testFirst 2 jet_Q2_0 9 slowRules
    (prod [num (-1),t,n,oneQ]) = true := by decide +kernel

theorem liftC : testFirst 3 jet_C_0 1 slowRules
    (times n oneC) = true := by decide +kernel

theorem liftM : testFirst 2 jet_M_0 3 slowRules
    (prod [num (-1),t,n,oneM]) = true := by decide +kernel

def twoQRest := sum [times (num (-432)) A,times (num (-360)) (sq U),prod [num (-1296),U,V],
  prod [num (-432),U,d],times (num 5832) U,times (num (-648)) (sq V),times (num (-648)) V,
  times (num 40) (sq (sq n)),times (num (-459)) d,times (num 360) (sq W),
  times (num (-1296)) W,num 3996]

def twoCRest := sum [times (num (-972)) A,times (num (-1296)) G,times (num 768) (sq U),
  prod [num 11016,U,V],prod [num 2748,U,d],prod [num (-384),U,W],times (num (-33972)) U,
  times (num 1944) (sq V),prod [num 756,V,d],prod [num (-4104),V,W],times (num (-1998)) V,
  times (num (-80)) (sq (sq n)),times (num 540) (sq d),prod [num (-1080),d,W],
  times (num (-6183)) d,times (num (-720)) (sq W),times (num 12960) W,num 9801]

def twoQ := sum [prod [num 216,l,d],times (num (-2520)) l,times (num 720) M,
  times (num 1080) T,twoQRest]

def twoC := sum [prod [num (-648),l,d],times (num 7812) l,times (num (-3120)) M,
  times (num (-4860)) T,twoCRest]

theorem nextQ : test 2 jet_Q2_0 (-108) slowRules twoQ = true := by decide +kernel

theorem nextC : test 3 jet_C_0 18 slowRules (times t twoC) = true := by decide +kernel

end

end QS.ClockCurve.Curve.SpinJet
