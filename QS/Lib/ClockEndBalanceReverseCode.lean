module

public import QS.Lib.ClockEndBalanceStationaryCode

/-! Negative tilt with bounded spin. Subtract the cubic-profile
multiple of M from N before using the two matching equations.
This removes the need for Q₄ at both negative matches. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Stationary.Reverse

open ActiveClock Form RowLift Slice.Lift Cap.Boundary Envelope

noncomputable section

def orient : Packed.Rule := ⟨1,[41],Packed.const (-1)⟩
def unitB : Packed.Rule := ⟨1,[40,43],asPacked Cap.Boundary.B⟩
def rules := [prof u₀,prof u₀] ++ List.replicate 10 orient ++
  List.replicate 5 halfA ++ List.replicate 5 unitB ++ elementary

def m := Cap.plug Chart.bounded.src low.wt 2 jet_M_0
def n₃ := Cap.plug Chart.bounded.src low.wt 4 jet_N_0
def combine := Form.plus n₃ (prod [num 12,Slice.Lift.J,Slice.Lift.n,m])

def row := sum [times (num (-192)) (cube R),times (num (-480)) (sq R),
  times (num (-384)) R,num (-96),times (num 444) Cap.Boundary.A,
  times (num (-72)) Rates.U,times (num 216) Rates.V]
def target := prod [num 1152,Slice.Lift.J,cube Slice.Lift.n,row]

def test := Packed.check ((Packed.times (Packed.const 1152) (asPacked combine)).rewriteAll rules)
  (asPacked target)

end

end QS.ClockCurve.Curve.Rates.Stationary.Reverse
