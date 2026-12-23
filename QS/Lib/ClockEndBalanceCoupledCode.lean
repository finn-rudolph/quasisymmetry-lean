module

public import QS.Lib.ClockEndBalanceStationaryCode
public import QS.Lib.ClockEndBalanceMiddleCode

/-! Leading part of N after removal of its three larger coefficients from the lower equations, of the
direct cosines and of the corresponding M row. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Coupled

open ActiveClock Form RowLift Slice.Lift Cap.Boundary Envelope Cert

noncomputable section

def delta := Form.plus (v 20) (neg (prod [v 3,v 4,v 19]))

def rest := sum [prod [num (-48),sq (v 4),v 5,v 12],prod [num 96,v 4,sq (v 5),v 12],
  prod [num (-48),v 4,v 6,v 12],prod [num (-24),sq (v 4),v 13],prod [num 192,sq (v 5),v 13],
  prod [num (-96),v 6,v 13],prod [num (-24),v 4,v 14],prod [num (-192),v 5,v 14],
  times (num 48) (v 15)]

def m₁ := times (num 6) (Form.plus (times (sq (v 2)) (v 12)) Middle.rest)
def n₁ := Form.plus (prod [num (-96),sq (v 2),v 5,v 12]) rest

def singular := times (sq (v 0)) (sum [
  prod [num (-96),sq (v 2),v 5,v 12,v 20],prod [num 96,v 2,v 4,v 5,v 12,v 19],
  times rest delta,
  prod [num 96,sq (v 2),v 21],prod [num 96,v 2,v 4,v 22],
  prod [num 96,Form.plus (times (num (-2)) (sq (v 5))) (v 6),
    Form.plus (v 21) (prod [v 3,v 4,v 22])],
  prod [num (-288),v 2,v 5,v 22],prod [num 288,v 4,v 5,v 21]])

def tail := addP tailD (negP singular.code)
def tailM := Cap.plug Chart.fast.src mid.wt 2 Middle.tail
def tailN := Cap.plug Chart.fast.src mid.wt 4 tail

def matchB : Packed.Rule := ⟨3,[40,43],asPacked (times (num 2) Cap.Boundary.B)⟩

def rules := reduce u₁ ++ [Stationary.positiveA,Stationary.positiveB] ++
  List.replicate 4 Stationary.halfA ++ List.replicate 4 matchB

def drift :=
  let g := sq Cap.Boundary.T
  sum [prod [num 4560,cube R,g],times (num (-192)) (cube R),
    prod [num 672,sq R,Cap.Boundary.S,sq g],prod [num (-9792),sq R,Cap.Boundary.S,g],
    prod [num 480,sq R,Cap.Boundary.S],prod [num (-960),R,sq g],prod [num 6864,R,g],
    times (num (-384)) R,prod [num 288,Cap.Boundary.S,sq g],
    prod [num (-1632),Cap.Boundary.S,g],times (num 96) Cap.Boundary.S,
    prod [num 12,Cap.Boundary.A,g],times (num 36) Cap.Boundary.A,
    prod [num (-160),Cap.Boundary.B,Cap.Boundary.T]]

def combine := Form.plus tailN (prod [num (-12),Slice.Lift.J,Slice.Lift.n,Cap.Boundary.S,tailM])
def goal := prod [num 864,Slice.Lift.J,cube Slice.Lift.n,drift]

def test := absence 23 tail && tail.all (Cap.bound mid.wt 4) &&
  Packed.check ((Packed.times (Packed.const 864) (asPacked combine)).rewriteAll rules)
    (asPacked goal)

theorem M_bound : Middle.tail.all (Cap.bound mid.wt 2) = true := by decide +kernel
theorem M_no : absence 23 Middle.tail = true := by decide +kernel

end

end QS.ClockCurve.Curve.Rates.Coupled
