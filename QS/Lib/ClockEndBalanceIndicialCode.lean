module

public import QS.Lib.ClockEndBalanceSlowLinearCode

/-! The first possibly non-integral variation in the exceptional integer cases with zero leading
first harmonic. The four variables A, B, X and V have units `i n`, `t`, `i n` and `i n² t`,
respectively. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock Form Slice.Lift Envelope Cert RowLift

noncomputable section

def T := Cap.Boundary.T
def R := Cap.Boundary.R
def S := Cap.Boundary.S
def L := SlowCase.Linear.L
def A := SlowCase.Linear.A
def B := SlowCase.Linear.B
def X := SlowCase.Linear.U
def V := v 52
def g := sq T

def change (i : ℕ) :=
  if i = 21 then prod [Slice.Lift.J,sq Slice.Lift.n,T,Indicial.V] else
  if i = 22 then prod [sq Slice.Lift.n,T,Indicial.V] else SlowCase.Linear.changeOf i

def pair (i : ℕ) : Slice.Pair := ⟨asPacked (Chart.fast.src i),asPacked (change i)⟩

def laws := [prof u₁,prof u₁] ++ List.replicate 5 SlowCase.da ++
  List.replicate 4 SlowCase.dc ++ standard
def positive := laws ++ [SlowCase.ds]

def check (d : ℤ) (l : CPoly) (rs : List Packed.Rule) (goal : Form) :=
  let r := Layer.reduce pair mid.wt d l
  l.all (Cap.bound mid.wt d) && r.ok &&
    Packed.check ((Packed.times (Packed.const 36) r.lo).rewriteAll rs) (asPacked goal)

def q := sum [
  prod [A,Form.plus L (times (num 3) S),Form.plus (times (num 4) g) (num 1)],
  prod [num 2,g,B,sum [times (num 2) (sq L),prod [num 4,L,R],prod [num 5,L,S],
    prod [num 12,R,S],num (-3)]],
  times (sum [R,neg S,num (-1)]) X]

def col := sum [
  times A (sum [prod [num 16,L,g],times (num 7) L,times (num 18) R,prod [num 74,S,g],
    times (num 5) S]),
  times B (sum [prod [num 16,sq L,g],neg (sq L),prod [num 32,L,R,g],prod [num 66,L,S,g],
    neg (times L S),times (num 9) (sq R),prod [num 150,R,S,g],prod [num (-13),R,S],
    times (num (-42)) g,num 4]),
  times (sum [R,times (num (-4)) S,num (-5)]) X,times (num 2) Indicial.V]

def pivot := sum [
  prod [num 2,Form.plus (times (num 4) g) (num 1),A],
  prod [num 4,g,sum [times (num 2) L,times (num 4) R,num (-1)],B],neg X]

def m := sum [
  prod [num 6,A,sum [prod [num (-232),L,sq g],prod [num (-64),L,g],
    prod [num (-108),R,g],times (num (-852)) (sq g),times (num (-76)) g,num 2]],
  prod [num 12,B,g,sum [prod [num (-124),sq L,g],times (num 3) (sq L),
    prod [num (-232),L,R,g],prod [num 12,L,R],prod [num (-408),L,g],neg L,
    times (num (-54)) (sq R),prod [num (-864),R,g],times (num 134) R,times (num 202) g,num (-58)]],
  prod [num 3,X,sum [prod [num (-16),sq R,g],times (num (-4)) (sq R),
    prod [num (-12),R,g],times (num 18) R,times (num 190) g,num (-22)]],
  prod [num (-96),g,Indicial.V],prod [num (-96),v 43,T,B],
  prod [num 9,Form.plus (times (num 2) (v 27)) (v 37),pivot]]

def goalQ := prod [num (-72),sq Slice.Lift.n,q]
def goalC := prod [num (-216),sq Slice.Lift.n,T,col]
def goalM := prod [num 36,sq Slice.Lift.n,m]

def testQ := check 2 jet_Q2_0 laws goalQ
def testC := check 3 jet_C_0 laws goalC
def testM := check 2 Middle.tail positive goalM

end

end QS.ClockCurve.Curve.Rates.Indicial
