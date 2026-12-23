module

public import QS.Lib.ParticularPlaceSpinEdge

/-! Coefficients at the linear and intermediate spin scales. The
parameters of args in slots 4, 5, 12 are r, E and Z respectively.
For a strictly intermediate exponent use the last slot for that
exponent instead. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

def spinLow (Z d : Formula) (i : ℕ) : Formula :=
  let a := mul (x 19) (x 2)
  match i with
  | 19 => zeroF
  | 27 => add (add (x 25) (x 5)) (mul (x 19) (x 26))
  | _ => unitK (nominal a (mul a (add (x 4) (c 1))) Z zeroF (mul (mul a (x 4)) d)) i

def linearSpin := spinLow (x 12) (c 1)

def speedDiff :=
  add (add (mul (c 2) (x 5)) (mul (c (-2)) (x 4))) (c (-1))

def spinDiff :=
  add speedDiff (mul (add (c (-2)) (mul (c (-8)) (x 4))) (power (x 12) 2))

def spinQ := mul (mul (c (-3)) (power (x 2) 2)) spinDiff

def spinC :=
  let z := add (mul (c 2) (power (x 12) 2)) (add (mul (c (-9)) (x 4)) (c (-4)))
  mul (mul (c 6) (mul (x 12) (power (x 2) 2)))
    (add (mul (add (x 4) (c 1)) z) (mul (c (-9)) spinDiff))

def spinCOpen :=
  let d := mul (x 12) (x 4)
  let r := add (mul (c (-8)) (power (x 4) 2)) (add (mul (c (-12)) (x 4)) (c (-4)))
  let f := add (power d 2) (add (mul (c (-2)) (mul (x 4) d)) (mul (c (-1)) d))
  mul (mul (c 6) (power (x 2) 2)) (add (add f r) (mul (c (-9)) speedDiff))

theorem spinQ_bound : good (spinW 1) flat 2 0 rowQ = true := by decide +kernel
theorem spinC_bound : good (spinW 1) flat 3 0 rowC = true := by decide +kernel
theorem spinM_bound : good (spinW 1) flat 2 0 rowM = true := by decide +kernel
theorem spinCO_bound : ends fixedW spinZ 2 1 1 rowC = true := by decide +kernel

theorem spinQ_check : checked linearSpin (top (spinW 1) flat 2 0 rowQ) spinQ = true := by
  decide +kernel

theorem spinC_check : checked linearSpin (top (spinW 1) flat 3 0 rowC) spinC = true := by
  decide +kernel

theorem spinCO_check : checked (spinLow (c 1) (x 12)) (top fixedW spinZ 2 1 rowC)
    spinCOpen = true := by decide +kernel

end QS.PressurePlace.Face
