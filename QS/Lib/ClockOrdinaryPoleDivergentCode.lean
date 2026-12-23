module

public import QS.Lib.ClockOrdinaryPoleIntegerCode
public import QS.Lib.ClockOrdinaryPoleIndicial


/-! The divergent fractional test after substituting Riccati in Q and C. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

open Form
open Slice.Lift (asPacked)
open Indicial (R window)

def pp₀ : Packed.Rule := ⟨4,[37],asPacked
  (sum [num (-169),times (num (-16)) (v 25),times (num 8) (v 27)])⟩
def r₂ : Packed.Rule := ⟨57904,[39,39],asPacked (num (-3711))⟩
def u₂ (i : ℕ) : Packed.Rule := ⟨57904,[i,i],asPacked (num 119795)⟩

def U := v 44
def fractional : State :=
  ⟨Indicial.T,window R Indicial.A,window R (times (Form.plus (num 1) Indicial.T) Indicial.A),window U Indicial.Y,fun i => Seq.cn (v i)⟩

def quad := sum [times (num 4948) (sq Indicial.T),times (num 77144) Indicial.T,num (-24740)]
def line := Form.plus (times (num 2474) Indicial.T) (num (-6185))
def fourth := sum [times (num 143254496) (sq (sq Indicial.T)),times (num (-2793462672)) (cube Indicial.T),
  times (num (-21120020768)) (sq Indicial.T),times (num (-26367223344)) Indicial.T,num 21774683392]
def third := sum [times (num 18362028) (cube Indicial.T),times (num (-1397565074)) (sq Indicial.T),
  times (num (-507386475)) Indicial.T,num 11262167540]

def qTarget := prod [num (-3),Form.plus Indicial.T (num 2),
  Form.plus (prod [quad,R,Indicial.A]) (prod [line,U,Indicial.Y])]
def cTarget := times (num 9)
  (Form.plus (prod [fourth,U,R,Indicial.A]) (times third Indicial.Y))

def fracTests :=
  let rules := [pp₀,r₂,r₂,u₂ 44,u₂ 44]
  jet_Q2_0.all (guard 4) && jet_C_0.all (guard 5) &&
    Integral.compare rules (times (num 14476) (row false 4 fractional.slot jet_Q2_0 1)) qTarget &&
    Integral.compare rules (times (num 838218304) (row false 5 fractional.slot jet_C_0 1)) cTarget

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
