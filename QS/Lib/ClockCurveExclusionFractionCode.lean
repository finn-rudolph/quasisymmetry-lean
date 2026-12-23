module

public import QS.Lib.ClockCurveExclusionLiftCode

/-! Q and C at the first fractional index. X 41 holds the positive
index, X 46 and 47 the coefficients of P and Y/k. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift.Frac

open ActiveClock Form RowLift

noncomputable section

def a := v 46
def b := v 47
def delta := prod [num (-1),J,n,L]

def response : ℕ → Form
  | 0 => b
  | j+1 => Form.plus (times (Form.plus speed delta) (response j))
    (times a (times (raised speed j) t))

def changeAt (i : ℕ) : Form :=
  if i < 5 then num 0 else
  if i < 12 then times (raised delta (i-5)) a else
  if i < 19 then response (i-12) else (parts i).2

def source (i : ℕ) : Pair :=
  ⟨packed (parts i).1,packed (changeAt i)⟩

def U := Form.plus (times (num 4) g) (num 1)
def V := times t (Form.plus (times (num 4) L) (num (-6)))
def R := times t (sum [prod [num 16,L,g],times (num 7) L,times (num (-74)) g,num (-23)])
def S := sum [prod [num 16,sq L,g],neg (sq L),prod [num (-98),L,g],L,times (num 108) g]

def lin (x y : Form) := Form.plus (prod [J,a,x]) (prod [n,b,y])

def Q := prod [num (-2),n,Form.plus L (num (-3)),lin U V]
def C := prod [num (-6),n,lin R S]

def check (d : ℤ) (l : Cert.CPoly) (goal : Form) :=
  verified false source d l &&
  Packed.check (side (reduce false source d l).lo [rb]) (side (asPacked goal) [])

theorem q : check 2 jet_Q2_0 Q = true := by decide +kernel

theorem c₃ : check 3 jet_C_0 C = true := by decide +kernel

end

end QS.ClockCurve.Curve.Slice.Lift.Frac
