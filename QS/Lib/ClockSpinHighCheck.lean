module

public import QS.Lib.ClockSpinHigh

/-! Extract all highest terms, retaining the factors in slots
1 and 12 for direct comparison with the original rows. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Ridge

open ActiveClock Form Slice RowLift

noncomputable section

def check (s : Bool) (d n : ℤ) (p : Cert.CPoly) (f g : Form) :=
  p.all (test d n) &&
    Packed.check (Packed.raw (front s d n 0 p)) (Lift.asPacked f) &&
    Packed.check (Packed.raw (front s d n 1 p)) (Lift.asPacked g)

def y := v 12
def a := v 13
def b := v 14
def h := sq (v 1)
def n := v 2
def x := v 4
def p := v 5

def steep := prod [num (-4),sq y,p,x]

def qForm := sum [prod [num 2,sq y,sq n],steep,
  prod [num (-4),y,x,a],prod [num (-16),y,p,a],
  times (num 8) (sq a),prod [num 8,y,b]]

def qSlope := prod [num (-12),cube y,h,n]

def cForm := sum [prod [num 12,cube y,sq n],prod [num (-60),cube y,sq x],
  prod [num (-48),cube y,p,x],prod [num (-204),sq y,x,a],
  prod [num (-192),sq y,p,a],prod [num 96,y,sq a],prod [num 96,sq y,b]]

def cSlope := prod [num (-264),sq (sq y),h,n]

def mForm := times h (sum [prod [num 348,sq (sq y),sq n],prod [num (-252),sq (sq y),sq x],
  prod [num (-984),sq (sq y),p,x],prod [num 384,sq (sq y),sq p],
  prod [num (-96),sq (sq y),v 6],prod [num (-1056),cube y,x,a],
  prod [num (-3552),cube y,p,a],prod [num 2256,sq y,sq a],prod [num 1488,cube y,b]])

def mSlope := prod [num (-2232),sq (sq y),y,sq h,n]

theorem steepQ : check true 2 2 jet_Q2_0 steep qSlope = true := by decide +kernel
theorem flatQ : check false 2 2 jet_Q2_0 qForm qSlope = true := by decide +kernel
theorem flatC : check false 3 3 jet_C_0 cForm cSlope = true := by decide +kernel
theorem flatM : check false 2 4 jet_M_0 mForm mSlope = true := by decide +kernel

end

end QS.ClockCurve.Curve.Ridge
