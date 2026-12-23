module

public import QS.Lib.ClockEndBalanceRemainder

/-! Explicit linear parts at the full-speed pole with bounded Y.
Indices 40, 41, 42 denote the tilt error and two return waves.
No smallness of spin derivatives or of the second growing wave is
needed for the linear coefficients. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Full

open ActiveClock Form RowLift Slice.Lift Envelope

noncomputable section

def r0 : Packed.Rule := ⟨1,[0],Packed.const 1⟩
def r1 : Packed.Rule := ⟨1,[1],Packed.const 1⟩
def rx : Packed.Rule := ⟨1,[4],asPacked (Form.plus (v 40) (neg speed))⟩
def ra : Packed.Rule := ⟨1,[20],asPacked (Form.plus (v 41) (neg (times Slice.Lift.J (v 19))))⟩
def rb' : Packed.Rule := ⟨1,[22],asPacked (Form.plus (v 42) (neg (times Slice.Lift.J (v 21))))⟩
def r25 : Packed.Rule := ⟨2,[25],asPacked (Form.plus (times (num 2) (v 27)) (num 1))⟩
def r26 : Packed.Rule := ⟨1,[26],Packed.raw []⟩
def r28 : Packed.Rule := ⟨6,[28],asPacked (Form.plus (times (num 6) (v 30)) (num 1))⟩
def r29 : Packed.Rule := ⟨1,[29],Packed.raw []⟩

def rules :=
  List.replicate 8 r0 ++ List.replicate 8 r1 ++
  [r26,r29,r25,r25,r25,r28,r28,ra,ra,rb',rb'] ++ List.replicate 8 rx ++ elementary

def cost (last : Bool) (i : ℕ) : ℤ :=
  if 40 ≤ i ∨ i = 23 then 2 else
  if (5 ≤ i ∧ i < 12) ∨ i = 19 then (if last then 2 else 1) else 0

def q := sum [prod [num (-2),speed,v 19],prod [num 6,speed,v 5],times (num 2) (v 6)]

def b := sum [times (num 18) (v 27),times (num 9) (v 37)]

def m := times speed (Form.plus (times (Form.plus b (num 24)) (v 19))
  (times (Form.plus (times (num (-2)) b) (num (-12))) (v 5)))

def testQ := Remainder.check low.wt 2 jet_Q2_0 rules q 43 (cost false)
def testM := Remainder.check low.wt 2 jet_M_0 rules m 43 (cost false)
def testN := Remainder.check low.wt 4 jet_N_0 rules (times (num 216) (v 24)) 43 (cost true)

end

end QS.ClockCurve.Curve.Full
