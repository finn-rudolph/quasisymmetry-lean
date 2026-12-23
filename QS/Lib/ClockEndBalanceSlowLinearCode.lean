module

public import QS.Lib.ClockEndBalanceLayer
public import QS.Lib.ClockEndBalanceSlowCode

/-! Variations in the 2/3 case. The logarithmic index of the variation is L. The speed, spin and
first cosine amplitudes use units `i n`, `t` and `i n`, respectively. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.SlowCase.Linear

open ActiveClock Form Slice.Lift Cap.Boundary Envelope Cert RowLift

noncomputable section

def A := v 50
def B := v 51
def U := v 48
def L := v 49
def changeRate := times speed Linear.L
def ap := times speed Linear.A
def by' := times Cap.Boundary.T Linear.B

def response : ℕ → Form
  | 0 => by'
  | j+1 => Form.plus (times (Form.plus freq changeRate) (response j))
    (prod [ap,raised freq j,Cap.Boundary.T])

def changeOf (i : ℕ) :=
  if i < 5 then nilSlot else
  if i < 12 then times (raised changeRate (i-5)) ap else
  if i < 19 then response (i-12) else
  if i = 19 then times speed Linear.U else
  if i = 20 then times Slice.Lift.n Linear.U else nilSlot

def p (i : ℕ) : Slice.Pair := ⟨asPacked (Chart.fast.src i),asPacked (changeOf i)⟩

def rc₀ : Packed.Rule := ⟨2,[28],asPacked (Form.plus (times (num 2) (v 30)) (num 7))⟩
def rc₁ : Packed.Rule := ⟨1,[29],asPacked nilSlot⟩
def specialL : Packed.Rule := ⟨3,[49],Packed.const (-1)⟩
def specialA : Packed.Rule := ⟨66,[50],asPacked (times (num (-5)) Linear.U)⟩
def specialB : Packed.Rule := ⟨22,[51],asPacked (times (num (-3)) Linear.U)⟩

def basic := [rc₀,rc₀,rc₁] ++ laws
def firstRules := basic ++ [specialL,specialL,specialL,specialL,specialA,specialB]

def q := sum [prod [num 9,Linear.A,Linear.L],times (num 27) Linear.A,
  prod [num 12,Linear.B,sq Linear.L],prod [num 46,Linear.B,Linear.L],times (num 30) Linear.B,
  times (num 4) Linear.U]
def col := sum [prod [num 27,Linear.A,Linear.L],times (num 171) Linear.A,
  prod [num 51,Linear.B,sq Linear.L],prod [num 265,Linear.B,Linear.L],times (num 176) Linear.B,
  times (num 25) Linear.U]

def check (d : ℤ) (l : CPoly) (k : ℤ) (rs : List Packed.Rule) (goal : Form) :=
  let r := Layer.reduce p mid.wt d l
  l.all (Cap.bound mid.wt d) && r.ok &&
    Packed.check ((Packed.times (Packed.const k) r.lo).rewriteAll rs) (asPacked goal)

def testQ := check 2 jet_Q2_0 46656 basic (prod [num 31104,sq Slice.Lift.n,q])
def testC := check 3 jet_C_0 46656 basic (prod [num 93312,Cap.Boundary.T,sq Slice.Lift.n,col])
def testM := check 2 Middle.tail (46656*66) firstRules
  (prod [num (46656*66*70),sq Slice.Lift.n,Linear.U])

end

end QS.ClockCurve.Curve.Rates.SlowCase.Linear
