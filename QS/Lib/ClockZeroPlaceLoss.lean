module

public import QS.Lib.ClockZeroPlaceCode
public import QS.Lib.ParticularPlaceCut

/-! In both nonzero-speed charts the free oscillators are strictly
below the indicial faces of Q₂ and C₃₂. At loss four they still do
not occur. The exact identities permit use of the particular tests. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code

open PressurePlace PressurePlace.Face ClockPhase RowLift Cert

noncomputable section

def loss (d : ℤ) : List Vec := [(1,0,0),(1,0,d),(0,1,0)]
def interior := weights kt kt (2,0,-1) kt
def atFour := weights kt kt (-2,0,0) kt
def atSix := weights kt kt (-4,0,0) kt

def q := changed jet_Q2_0
def c32 := changed jet_C32_0

structure Loss : Prop where
  q4 : bound interior (loss 4) (8,0,-1) q = true
  c4 : bound interior (loss 4) (10,0,-1) c32 = true
  q6 : bound interior (loss 6) (8,0,-1) (cut q) = true
  c6 : bound interior (loss 6) (10,0,-1) (cut c32) = true
  qe : face interior (8,0,-1) q = top mainW signLoss 8 (-1) (signPoly rowQ)
  ce : face interior (10,0,-1) c32 = top mainW signLoss 10 (-1) (signPoly rowC32)
  qcut : face interior (8,0,-1) (cut q) = face interior (8,0,-1) q
  ccut : face interior (10,0,-1) (cut c32) = face interior (10,0,-1) c32
  qEnd : bound atFour axis (4,0,0) q = true
  cEnd : bound atFour axis (6,0,0) c32 = true
  qLast : face atFour (4,0,0) q = top lossFour flat 4 0 (signPoly rowQ)
  cLast : face atFour (6,0,0) c32 = top lossFour flat 6 0 (signPoly rowC32)

end

end QS.ClockCurve.Curve.ZeroPlace.Code
