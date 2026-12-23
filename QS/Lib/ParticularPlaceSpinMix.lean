module

public import QS.Lib.ParticularPlaceSpinLow

/-! The same combination as at bounded speed, now retaining spin
terms of degree four and two as well. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows Cert

noncomputable section

def spMix := top (spinW 1) flat 4 0 rowN ++
  mulP mixMult.poly (top (spinW 1) flat 2 0 rowM)

def spQuot :=
  let jb := mul (x 19) (x 26)
  let ni := mul (x 2) (x 35)
  let z := power (x 12) 2
  let linear := add (add (mul (c (-60)) (x 5)) (mul (c 12) evenTerm))
    (add (mul (c (-60)) jb) (add (mul (c 52) ni) (add (mul (c (-208)) z) (c (-26)))))
  let fixed := add (add (mul (c (-6)) (x 5)) (mul (c 9) evenTerm))
    (add (mul (c (-33)) jb) (add (mul (c 60) ni) (add (mul (c 176) z) (c 14))))
  add (mul (x 4) linear) fixed

def spMain :=
  let r := x 4
  let z := power (x 12) 2
  let a := add (mul (c (-14)) r) (c (-6))
  let b := add (mul (c 95) (power r 2)) (add (mul (c 109) r) (c 34))
  let u := add (mul (c (-4)) (power r 2)) (add (mul (c (-6)) r) (c (-2)))
  mul (mul (c (-4)) (add r (c 1))) (add (add (mul a (power z 2)) (mul b z)) u)

def spAnswer :=
  mul (mul (c (-12)) (mul (x 19) (power (x 2) 3))) (add spMain (mul spinDiff spQuot))

theorem spinN_bound : good (spinW 1) flat 4 0 rowN = true := by decide +kernel

theorem spinN_carry :
    noCarry (orAll mixMult.poly) (orAll (top (spinW 1) flat 2 0 rowM)) = true := by decide +kernel

theorem spinN_check : checked linearSpin spMix spAnswer = true := by decide +kernel

end

end QS.PressurePlace.Face
