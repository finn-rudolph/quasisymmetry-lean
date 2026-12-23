module

public import QS.Lib.ClockEndBalanceRatesCode
public import QS.Lib.ClockEndBalanceMiddleCode

/-! At speed 2/3 and squared spin residue −1, Q gives Δ=3/2
and B=0. Read the next homogeneous part of M with these values. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.SlowCase

open ActiveClock Form Slice.Lift Cap.Boundary Envelope

noncomputable section

def dr : Packed.Rule := ⟨3,[40],Packed.const 2⟩
def ds : Packed.Rule := ⟨1,[41],Packed.const 1⟩
def dt : Packed.Rule := ⟨1,[44,44],Packed.const (-1)⟩
def da : Packed.Rule := ⟨1,[42],asPacked nilSlot⟩
def db : Packed.Rule := ⟨1,[43],asPacked nilSlot⟩
def dc : Packed.Rule := ⟨1,[26],asPacked nilSlot⟩
def profile := Form.plus (times (num 2) (v 27)) (num (-3))
def dd : Packed.Rule := ⟨2,[25],asPacked profile⟩
def laws := [da,db,dc,dd,dd,dt,dt,dt,ds,ds,ds,ds,ds,ds,ds,ds,dr,dr,dr,dr,dr,dr] ++ elementary
def out := prod [num 2916,sq Slice.Lift.n,sum [times (num 144) (v 28),
  prod [num (-144),Slice.Lift.J,v 29],times (num (-144)) (v 30),num (-504)]]

theorem checked : Cap.check Chart.fast.src mid.wt 2 Middle.tail 2916 laws out = true := by
  decide +kernel

end

end QS.ClockCurve.Curve.Rates.SlowCase
