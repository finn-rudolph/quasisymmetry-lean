module

public import QS.Lib.ClockEndBalanceFullCode

/-! Bounded spin. Put R in slot 43 and the error of p in slot
44. The highest weights are separated from all others by at least
two, so these three expressions are accurate modulo 1/K once the
first oscillator vanishes. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Form RowLift Slice.Lift Envelope

noncomputable section

def R := v 43
def Z := v 44

def profileB := sum [times (num 2) (v 27),times (num 2) R,num (-1)]
def profileC := sum [times (num 6) (v 30),times (num 6) (sq R),times (num (-8)) R,num 3]
def drift := Form.plus Z (times speed (Form.plus R (num (-1))))
def rB : Packed.Rule := ⟨2,[25],asPacked profileB⟩
def rC : Packed.Rule := ⟨6,[28],asPacked profileC⟩
def rP : Packed.Rule := ⟨1,[5],asPacked drift⟩

def rules :=
  List.replicate 8 Full.r0 ++ List.replicate 8 Full.r1 ++
  [Full.r26,Full.r29,rB,rB,rB,rC,rC,Full.ra,Full.ra,Full.rb',Full.rb'] ++
  List.replicate 8 Full.rx ++ List.replicate 6 rP ++ elementary

def cost (i : ℕ) : ℤ := if 40 ≤ i ∧ i < 43 then 2 else 0

def pilot (i : ℕ) : ℤ :=
  if i = 21 then 2 else if (6 ≤ i ∧ i < 12) ∨ i = 44 ∨ i = 19 then 1 else cost i

def last (i : ℕ) : ℤ :=
  if (6 ≤ i ∧ i < 12) ∨ i = 44 ∨ i = 19 then 2 else cost i

def q := sum [prod [num 2,speed,Form.plus R (num (-2)),v 19],prod [num 2,v 19,Z],
  prod [num 6,speed,Z],times (num 2) (v 6)]

def m := times speed (Form.plus
  (times (sum [Full.b,times (num 12) (sq R),times (num (-54)) R,num 66]) (v 19))
  (times (Form.plus (times (num (-2)) Full.b) (num (-12))) Z))

def fixed := times Slice.Lift.n (sum [times (num (-60)) R,times (num (-24)) (v 27),
  prod [num (-12),Slice.Lift.n,v 35,R],times (num (-12)) (v 37),
  prod [num 12,Slice.Lift.n,v 35],prod [num 18,v 37,R],num 24,
  prod [num 36,v 27,R],times (num 36) (sq R)])

def spin := sum [fixed,prod [num 12,Slice.Lift.J,v 21],
  prod [num (-6),sq Slice.Lift.n,v 12,sum [times (num 8) (sq R),times (num (-12)) R,num 4]],
  prod [num 6,speed,v 13,Form.plus (times (num 2) R) (num (-1))],times (num (-6)) (v 14)]

def testQ := Remainder.check low.wt 2 jet_Q2_0 rules q 45 cost
def testM := Remainder.check low.wt 2 jet_M_0 rules m 45 pilot
def testC := Remainder.check low.wt 2 jet_C_0 rules spin 45 last

end

end QS.ClockCurve.Curve.Calm
