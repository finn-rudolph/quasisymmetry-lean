module

public import QS.Lib.IndependentClockExclusionProxy

/-! Integer identities for bounded tilt. The four weights below are (k,p,Y), the rows are the
original 3Q and 24C. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert

noncomputable section

def point : Vertex := ⟨1,1,1⟩
def base : Vertex := ⟨1,0,1⟩
def floor : Vertex := ⟨1,1,0⟩
def steep : Vertex := ⟨0,1,1⟩

def test (v w : Vertex) (l r : ℤ) (A B : Formula) (hot : Bool) (p : CPoly) (f : Formula) :=
  good v.w w.w l r p && check (model A B hot) 44 (top v.w w.w l r p) f

def prod : List Formula → Formula
  | [] => .c 1
  | [a] => a
  | a :: b :: l => mul a (prod (b :: l))

def sum : List Formula → Formula
  | [] => .c 0
  | [a] => a
  | a :: b :: l => add a (sum (b :: l))

def k2 := power (x 0) 2
def p2 := power (x 5) 2
def y2 := power (x 12) 2
def unit : Formula := .c 1
def alpha := x 4
def beta := x 6

def shallowQ := prod [.c 2,alpha,p2,add (mul (.c 4) y2) k2]
def shallowC := prod [.c 6,x 12,p2,
  add (prod [.c 16,alpha,y2]) (mul (add (mul (.c 7) alpha) (.c 9)) k2)]

def fastQ := prod [.c 2,p2,sum [mul (.c 4) y2,mul (.c 4) p2,k2]]
def fastC := prod [.c 96,x 12,p2,sum [y2,p2,k2]]

def steepQ := prod [.c 8,alpha,add (mul (.c 3) alpha) (.c (-2)),p2,add y2 p2]

def middleC :=
  let v := sum [.c 64,prod [.c (-20),beta],prod [.c (-24),power beta 2],
    prod [.c (-4),power beta 3]]
  let z := sum [.c 16,beta,prod [.c (-1),power beta 2]]
  prod [.c 6,p2,x 12,add (mul p2 v) (mul k2 z)]

theorem middle_c : test floor point 4 5 unit beta false jet_C_0 middleC = true := by
  decide +kernel

theorem shallow_q : test base point 2 4 alpha unit false jet_Q2_0 shallowQ = true := by
  decide +kernel

theorem shallow_c : test base point 3 5 alpha unit false jet_C_0 shallowC = true := by
  decide +kernel

theorem fast_q : test point point 4 4 unit unit false jet_Q2_0 fastQ = true := by
  decide +kernel

theorem fast_c : test point point 5 5 unit unit false jet_C_0 fastC = true := by
  decide +kernel

theorem steep_q : test point steep 4 4 alpha alpha false jet_Q2_0 steepQ = true := by
  decide +kernel

end
end QS.ClockExclusion.Edge
