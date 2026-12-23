module

public import QS.Lib.ParticularPlaceLinearValue
public import QS.Lib.ParticularPlaceShifts

/-! The constant M coefficient at a linear pole with bounded spin.
Keep the b₁₁ term until the first correction has been used. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

def lineE := add (x 27) (mul (c (-1)) (x 25))

def linePart :=
  let y := power (x 4) 2
  let j := mul (c 2) (mul (x 32) (x 3))
  let k := add (mul (c (-6)) (x 28)) (mul (c 6) (x 30))
  let b := add (mul (c (-240)) (mul y lineE)) (mul (c (-6)) (power (x 26) 2))
  let e := add (tri 3144 476 17 y) (add (mul (c 12) (power lineE 2)) (mul (c (-18)) lineE))
  add (add e b) (add j k)

def lineErr :=
  let y := power (x 4) 2
  let u := add (mul (c 9) sideD) (mul (c 520) y)
  let v := add (mul (c (-54)) lineE) (c 15)
  add u v

def lineConst :=
  let q := add sideD (add (c (-8)) (mul (c (-80)) (power (x 4) 2)))
  mul (power (x 4) 2) (add (mul lineErr q) (mul (c 18) linePart))

theorem line_const_check : checked (lineModel zeroF (x 4)) lineM lineConst = true := by
  decide +kernel

end QS.PressurePlace.Face
