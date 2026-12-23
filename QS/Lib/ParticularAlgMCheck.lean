module

public import QS.Lib.ParticularAlgCubic
public import QS.Lib.ParticularAlgSymbols
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Carry the shear corrections through the reduction of Q₃. At a tilt pole with finite components
this leaves the weight-four part unchanged. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureRowModel Cert RowLift Symbols Filter Topology

noncomputable section

def dCorr : CPoly := derivD 0 0 RowLift.rates correction

def Mrow := addP jet_M_0 (addP qCorr
  (addP (mulP mult_M_1 correction) (mulP mult_M_2 dCorr)))

theorem M_slots : suppOk slots 39 (orAll Mrow) = true := by decide +kernel
theorem M_fits : Weight.fits weight 4 Mrow = true := by decide +kernel

open Symbols.Form

def topPart (p : ℕ) : Form :=
  let x := v 4
  let z := v p
  let a := v (p+1)
  let b := v (p+2)
  let c := v (p+3)
  add (add (add (scale (-180) (mul (mul x.sq x) (mul z a)))
    (scale (-144) (mul x.sq a.sq))) (scale (-180) (mul x.sq (mul z b))))
    (add (scale 72 (mul x (mul a b))) (scale 48 (add b.sq (mul a c))))

def Mtop : Form := mul (v 1).sq (add (topPart 5) (topPart 12))

theorem M_check : Mtop.checks (Weight.top weight 4 Mrow) = true := by decide +kernel

end

end QS.ParticularAlg.Rows
