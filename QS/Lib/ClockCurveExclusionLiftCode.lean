module

public import QS.Lib.ClockCurveExclusionJetCore
public import QS.Lib.ClockCurveExclusionFourth
public import QS.Lib.ActiveClockFieldForms

/-! The first two terms of the jet, with X 39 = i, X 40 = t and X 41 = L. Slots 19,21,23,24 hold
the leading scaled cosines. Slots 42 through 45 hold their first corrections. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift

open ActiveClock Form RowLift

noncomputable section

def n := v 2
def J := v 39
def t := v 40
def g := sq t
def L := v 41
def speed := times J n
def neg (f : Form) := times (num (-1)) f
def raised (f : Form) : ℕ → Form
  | 0 => num 1
  | j+1 => times f (raised f j)

def asPacked (f : Form) : Packed := ⟨f.code,f.ok⟩

def parts (i : ℕ) : Form × Form :=
  if i ≤ 1 then (num 1,num 0) else
  if i ≤ 3 then (v i,num 0) else
  if i = 4 then (neg speed,prod [num (-2),J,t]) else
  if i < 12 then
    (num 0,prod [raised (neg speed) (i-5),J,t,Form.plus L (num (-2))]) else
  if i = 12 then (t,prod [g,Form.plus (num 2) (neg L),v 3]) else
  if i < 19 then
    (times (raised speed (i-12)) t,prod [raised speed (i-13),J,g,L]) else
  if i = 19 then (v 19,v 42) else
  if i = 20 then (times (neg J) (v 19),times (neg J) (v 42)) else
  if i = 21 then (v 21,v 43) else
  if i = 22 then (times (neg J) (v 21),times (neg J) (v 43)) else
  if i = 23 then (v 23,v 44) else
  if i = 24 then (v 24,v 45) else
  (v i,num 0)

def packed (f : Form) : Packed :=
  match f with
  | .num 0 => Pair.zeroP
  | _ => asPacked f

def data (i : ℕ) : Pair :=
  ⟨packed (parts i).1,packed (parts i).2⟩

def D := sum [times J (v 26),times (num 2) (v 27),v 37]
def A := sum [times (Form.plus (times (num 2) g) (num 1)) L,
  times (num (-2)) D,times (num (-9)) g,num (-1)]
def B := sum [times (Form.plus (num 1) (times (num (-2)) g)) D,
  times (num (-6)) (sq g),times (num 4) g]
def M := sum [
  prod [num 6,Form.plus (times (num 2) g) (num (-1)),Form.plus g (num 1),L],
  times (Form.plus (times (num 45) g) (num 9)) D,
  times (num 106) (sq g), times (num (-34)) g, num 4,
  prod [num (-36),Form.plus g (num 1),n,v 35],times (num 18) (v 37)]

def rj : Packed.Rule := ⟨1,[39,39],Packed.const (-1)⟩
def rn : Packed.Rule := ⟨1,[2,3],Packed.const 1⟩
def rb : Packed.Rule :=
  ⟨2,[25],asPacked (sum [times (num 2) (v 27),num 1,times (num 6) g,
    prod [num 2,J,v 26]])⟩
def rc : Packed.Rule :=
  ⟨6,[28],asPacked (sum [times (num 6) (v 30),prod [num 6,J,v 29],
    times (num 58) (sq g),times (num 8) g,num 1])⟩
def ra : Packed.Rule := ⟨1,[19],asPacked (prod [num 2,J,t,A])⟩
def rs : Packed.Rule := ⟨2,[21],asPacked (times J (times n B))⟩

def qGoal := prod [num (-2),J,n,Form.plus (v 19) (prod [num (-2),J,t,A])]
def cGoal := prod [num 6,J,Form.plus (times (num 2) (v 21)) (neg (prod [J,n,B]))]
def mGoal := prod [num 6,n,t,M]
def nGoal := sum [times (num 216) (v 24),prod [num (-72),J,sq n,t,B],
  prod [num 48,J,sq n,t,M]]

def elementary := [rn,rn,rn,rn,rj,rj,rj,rj,rj,rj,rj,rj]
def profile := [rc,rb,rb,rb]
def side (x : Packed) (rules : List Packed.Rule) : Packed :=
  (Packed.times (Packed.const 24) x).rewriteAll (rules ++ elementary)

def check (d : ℤ) (l : Cert.CPoly) (rules : List Packed.Rule) (goal : Form) : Bool :=
  verified true data d l &&
  Packed.check (side (reduce true data d l).lo rules) (side (asPacked goal) [])

end

end QS.ClockCurve.Curve.Slice.Lift
