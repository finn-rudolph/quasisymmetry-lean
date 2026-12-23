module

public import QS.Lib.ClockEndBalanceParityRow
public import QS.Lib.ClockEndBalanceSlowLinearCode
public import QS.Lib.ClockEndBalanceCoupledCode

/-! First even variation when Y is strictly between 1 and k. A is the variation of P in units of
`i n`, L is the index of the variation, X is the first amplitude and J₂ is the residue of
`(Y/k)²/f.e`. The M test uses Q, and the N test also uses M. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Band

open ActiveClock Form Slice.Lift Cap.Boundary Envelope Cert RowLift
open SlowCase.Linear

noncomputable section

def J₂ := v 51

def oddSlot (i : ℕ) : Bool := decide ((12 ≤ i ∧ i < 19) ∨ i = 21 ∨ i = 22)

def linear (i : ℕ) :=
  if i < 5 then nilSlot else
  if i < 12 then times (raised changeRate (i-5)) ap else
  if i = 19 then times speed SlowCase.Linear.U else
  if i = 20 then times Slice.Lift.n SlowCase.Linear.U else nilSlot

def tag (i : ℕ) : Parity.Tag :=
  ⟨oddSlot i,asPacked (Chart.inner.src i),asPacked (linear i)⟩

def profQ := Form.plus (times (num 4) (v 27)) (num 1)
def setQ : Packed.Rule := ⟨4,[25],asPacked profQ⟩
def indexK : Packed.Rule := ⟨4,[40],Packed.const 3⟩
def indexY : Packed.Rule := ⟨2,[45],Packed.const 1⟩
def indexB : Packed.Rule := ⟨4,[43],Packed.const 1⟩

def basic := [SlowCase.da,SlowCase.da,SlowCase.dc,setQ,setQ,indexB,indexB] ++
  List.replicate 8 SlowCase.ds ++ List.replicate 6 indexK ++ List.replicate 6 indexY ++ elementary

def halfL : Packed.Rule := ⟨2,[49],Packed.const (-1)⟩
def speedM : Packed.Rule :=
  ⟨2,[50],asPacked (Form.plus SlowCase.Linear.U (times (num (-2)) J₂))⟩
def speedN : Packed.Rule := ⟨1,[50],asPacked (neg J₂)⟩
def zeroX : Packed.Rule := ⟨1,[48],asPacked nilSlot⟩
def pivot := basic ++ List.replicate 4 halfL
def afterQ := pivot ++ [speedM]
def afterM := pivot ++ [speedN,zeroX]

def targetQ := sum [prod [num 4,SlowCase.Linear.A,SlowCase.Linear.L],
  times (num 12) SlowCase.Linear.A,times (num 10) J₂,times (num (-5)) SlowCase.Linear.U]

def targetM := Form.plus (times (num 60) J₂) (times (num (-105)) SlowCase.Linear.U)

def check (d : ℤ) (l : CPoly) (rs : List Packed.Rule) (goal : Form) :=
  let r := Parity.reduce tag mid.wt d l
  l.all (Cap.bound mid.wt d) && r.ok &&
    Packed.check ((Packed.times (Packed.const 1048576) r.lo).rewriteAll rs) (asPacked goal)

def q := prod [num (-524288),sq Slice.Lift.n,targetQ]
def m := prod [num 262144,sq Slice.Lift.n,targetM]
def n₃ := prod [num (1048576*78),Slice.Lift.J,cube Slice.Lift.n,J₂]

def testQ := check 2 jet_Q2_0 basic q
def testM := check 2 Middle.tail afterQ m
def testN := check 4 Coupled.tail afterM n₃

end

end QS.ClockCurve.Curve.Rates.Band
