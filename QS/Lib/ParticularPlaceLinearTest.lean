module

public import QS.Lib.ParticularPlaceLinear
public import QS.Lib.ParticularPlaceSublineTest

/-! Both alternatives for linearly growing tilt, followed by the
intermediate spin exponent test. The factors 24, 12, 360 have already
been absorbed in the polynomials. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

def lineModel (T b : Formula) (i : ℕ) :=
  if i = 19 then zeroF else unitK (nominal (x 4) (mul (c 2) (x 4)) T (x 4) b) i

def lineVal := lineModel (x 12) (x 4)
def lineG := add (mul (c 4) (power (x 4) 2)) (power (x 12) 2)
def lineQ := add sideD (add (c (-8)) (mul (c (-20)) lineG))
def lineC :=
  let t := add (mul (c 3) sideD) (add (mul (c (-76)) lineG) (c 5))
  mul (mul (mul (c 6) (x 12)) (power (x 4) 2)) t

def lineMult :=
  let d := add (mul (c 54) sideD) (mul (c (-16)) (power (x 12) 2))
  let e := add (mul (c 3565) (power (x 4) 2)) (mul (c (-208)) (mul (x 35) (x 2)))
  let f := add (mul (c (-168)) (x 25)) (add (mul (c 168) (x 27)) (c 60))
  add (add d e) f

def lineLast :=
  let a := power (x 4) 2
  let t := power (x 12) 2
  let u := add (mul (c (-101)) (power t 2)) (mul (add (mul (c 4843) a) (c 554)) t)
  add u (tri 20988 2152 (-20) a)

def lineResult :=
  let b := add (mul lineMult lineQ) (mul (c 24) lineLast)
  mul (mul (c (-2)) (power (x 4) 3)) b

def midVal := lineModel (c 1) (mul (x 4) (x 5))

def midC :=
  let a := power (x 4) 2
  let b := x 5
  let e := add (mul (c 8) (power b 3)) (tri 84 168 44 b)
  let f := add (mul (c (-3)) sideD) (tri 1 (-2) (-4) b)
  mul (mul (c (-6)) a) (add (mul e a) f)

theorem line_Q_test : checked lineVal (top jumpW flat 4 0 rowQ)
    (mul (power (x 4) 2) lineQ) = true := by decide +kernel
theorem line_C_test : checked lineVal (top jumpW flat 5 0 rowC) lineC = true := by decide +kernel
theorem line_test : checked lineVal lineSum lineResult = true := by decide +kernel
theorem mid_test : checked midVal (top jumpW middleW 5 4 rowC) midC = true := by decide +kernel

end QS.PressurePlace.Face
