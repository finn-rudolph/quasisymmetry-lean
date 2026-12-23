module

public import QS.Proofs.PlaceMixtureTransfer
public import QS.Proofs.PlaceMixtureCheck
public import QS.Proofs.PlaceSpinLiftSpinIdentity

/-! The projected rows at spin poles at 6/5 (false) and 5/2 (true). Slots 13,14 hold the incoming
fractional variation of V,U. Slots 9,10,11 hold the three unknown projected coefficients. The
order-one coefficients at 3/2 are in the variable 1/k. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Cross

open Formula Cert Face Rows

noncomputable section

def frac (a : ℤ) := sc a (x 17)
def moduli (b : Bool) : ℤ := if b then 4 else 1

def profiles (b : Bool) (i : ℕ) : Formula :=
  if i = 26 then c 0 else
  if i = 27 then add (x 25) (frac (if b then 60 else 600)) else
  if i = 28 then add (x 30) (frac (if b then 105 else 2040)) else
  if i = 31 then x 29 else
  if i = 32 then c 0 else
  if i = 34 then c 0 else
  if i = 37 then add (sc (-2) (x 25)) (frac (if b then 100 else -400)) else x i

def setup (b : Bool) : Spec :=
  if b then ⟨c 1,c 0,frac 360,frac 600,⟨c 0,c 1,c 0,c 0⟩⟩
  else ⟨c 0,c 1,frac 144,frac 288,J.const (c 0)⟩

def chart (b : Bool) : Model :=
  let X : J := ⟨Spin.jn,sc 2 (mul (x 19) (x 18)),c 0,mul Spin.jn (x 9)⟩
  let V : J := ⟨sc (-1) Spin.jn,mul (frac (-280)) (mul (x 19) (x 18)),
    mul Spin.jn (x 13),mul Spin.jn (subF (x 10) (x 9))⟩
  let U : J := ⟨x 18,mul (frac 200) (mul (sqF (x 18)) (x 3)),mul (x 18) (x 14),mul (x 18) (x 11)⟩
  ⟨setup b,X,V,U,0,profiles b⟩

def ric (b : Bool) := (chart b).ric.d
def q (b : Bool) := (chart b).row 2 rowQ
def cRow (b : Bool) := (chart b).row 3 rowC
def mRow (b : Bool) := (chart b).row 2 cleanM
def nRow := (chart true).row 4 Spin.exactN

def incoming (b : Bool) :=
  Spin.side ⟨c 0,c 0,(setup b).L,J.const (c 0)⟩ Spin.Case.full.r (c 0) (x 13) (x 14) (profiles b)

def firstQ := (incoming false).row 2 rowQ
def firstM := (incoming true).row 2 cleanM

end
end QS.PressurePlace.LiftJet.Cross
