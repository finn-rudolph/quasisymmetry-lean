module

public import QS.Lib.ClockEndBalanceRatesCode

/-!
# The stationary M and N equations

Use the Q₂ identity for b₂₀. A nonzero first harmonic forces R=1/2.
In these formulas both lower oscillator residues have already been removed on
the negative branch. No third harmonic is assumed absent.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Stationary

open ActiveClock Form Slice.Lift Cap.Boundary RowLift Envelope

noncomputable section

def positiveA : Packed.Rule := ⟨1,[41,42],asPacked Cap.Boundary.A⟩
def positiveB : Packed.Rule := ⟨1,[41,43],asPacked Cap.Boundary.B⟩
def halfA : Packed.Rule := ⟨2,[40,42],asPacked Cap.Boundary.A⟩
def rules := reduce u₀ ++ [positiveA,positiveB,halfA,halfA,halfA,halfA]

def first := sum [prod [num (-48),sq Cap.Boundary.A],times (num (-60)) Cap.Boundary.A,
  times (num (-144)) (sq R),prod [num 192,R,Cap.Boundary.S],num (-72),
  times (num 144) (v 28),times (num (-144)) (v 30),
  prod [num (-144),Slice.Lift.J,Cap.Boundary.S,v 29]]

def second := sum [prod [num (-576),sq Cap.Boundary.A],times (num (-684)) Cap.Boundary.A,
  times (num (-192)) (cube R),prod [num (-1248),sq R,Cap.Boundary.S],times (num 1920) R,
  times (num (-768)) Cap.Boundary.S,prod [num 1728,Cap.Boundary.S,v 28],
  prod [num (-1728),Cap.Boundary.S,v 30],prod [num (-1728),Slice.Lift.J,v 29],
  times (num (-72)) Rates.U,times (num 216) Rates.V]

def testM := Cap.check Chart.bounded.src low.wt 2 jet_M_0 288 rules
  (prod [num 288,sq Slice.Lift.n,first])

def goalN := prod [num 288,Slice.Lift.J,cube Slice.Lift.n,second]

/-- Normalize the target too. Its outside i multiplies the i of
the c₂₁ term, so the relation i² = −1 is needed on both sides. -/
def testN :=
  let p := Cap.plug Chart.bounded.src low.wt 4 jet_N_0
  jet_N_0.all (Cap.bound low.wt 4) &&
    Packed.check ((Packed.times (Packed.const 288) (asPacked p)).rewriteAll rules)
      ((asPacked goalN).rewriteAll rules)

end

end QS.ClockCurve.Curve.Rates.Stationary
