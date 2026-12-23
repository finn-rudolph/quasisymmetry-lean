module

public import QS.Proofs.AlgFastRowsEuler

/-! The two weights of the fast table. We use R = 2310 r to write the displayed fractions with
integer coefficients. The checked inputs are the full packed rows, including the cubic and
angular corrections. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open Cert ActiveClock Packed RowLift Symbols

noncomputable section

/-- Slots 0,1,2,4,5 are z,r,H,A,t. Slots 3,6 are n⁻¹,n. -/
def entry (i r h a t : ℕ) (k : ℤ) : ℤ × ℕ :=
  (k * 2310^r, i + 256*r + 256^2*h + 256^4*a + 256^5*t)

def xTable := raw [entry 1 0 0 1 0 1]

def vTable := raw (sumAll [
  [entry 0 0 0 0 0 1],
  [entry 4 1 0 0 1 (-1)],
  [(-(2310^2/2),6+256*2)],
  [(2*2310^2/5,7+256*2+256^4)],
  [entry 7 1 1 0 0 (-1)],
  [(-(2310^3/2),10+256*3+256^5)],
  [(-(2310^4/8),12+256*4)],
  [(226*2310^4/1155,13+256*4+256^4)],
  [(-(11*2310^3/21),13+256*3+256^2)]])

def uTable := raw (sumAll [
  [entry 1 0 0 0 1 1],
  [entry 3 1 0 0 0 1],
  [entry 4 0 1 0 0 1],
  [(2*2310^3/21,10+256*3+256^4)],
  [(2310^2/42,10+256*2+256^2)]])

def inputs : ℕ → Packed
  | 0 | 1 => raw []
  | 2 => v 6
  | 4 => xTable
  | 5 => plus xTable vTable
  | 6 => jets vTable (plus xTable vTable) 1
  | 7 => jets vTable (plus xTable vTable) 2
  | 8 => jets vTable (plus xTable vTable) 3
  | 9 => jets vTable (plus xTable vTable) 4
  | 10 => jets vTable (plus xTable vTable) 5
  | 12 => uTable
  | 13 => jets vTable uTable 1
  | 14 => jets vTable uTable 2
  | 15 => jets vTable uTable 3
  | 16 => jets vTable uTable 4
  | 17 => jets vTable uTable 5
  | 19 | 20 | 21 | 22 | 23 | 24 => raw []
  | j => v j

def atOrder (k : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ q => bif Nat.beq (digit t.2 0) k then t :: q else q) p

def mTest := compile high inputs 5 ParticularAlg.Rows.Mrow

/-- Mrow = 12 M and the compiler multiplies by 4096. -/
def m8 := raw (sumAll [[entry 8 2 0 1 0 (4096*12*36)],
    [entry 8 1 1 0 0 (-4096*12*12)]])
def m14 := raw (sumAll [[entry 14 4 0 1 0 (-4096*12*34)],
    [entry 14 3 1 0 0 (4096*12*14)]])

def atCheck (k : ℕ) (p : Packed) := check (raw (atOrder k mTest.terms)) p

theorem checkQ : good high 2 (compile high inputs 4 jet_Q2_0) = true := by decide +kernel

theorem checkC : good high 2 (compile high inputs 5 angularRow) = true := by decide +kernel

theorem checkM : (mTest.ok && atCheck 8 m8 && atCheck 14 m14) = true := by decide +kernel

end

end QS.ParticularAlg.Fast.Rows.Code
