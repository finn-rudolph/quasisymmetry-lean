module

public import QS.Lib.ParticularPlaceSubline

/-! A combination of the two leading coefficients eliminating every
profile after using Q. The remaining cubic and quartic admit a direct
sign test at all positive rational exponents. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Cert Formula

def sideModel (i : ℕ) :=
  if i = 19 then zeroF else unitK (nominal (x 4) (add (x 4) (c 1)) (x 12) (x 4) (c 1)) i

def sideD := add (c 2) (mul (c (-1)) highParam)

def sideQ :=
  let a := x 4
  add (mul sideD a)
    (add (mul (add (mul (c (-4)) a) (c (-16))) (power (x 12) 2))
      (add (mul (c (-4)) a) (c (-4))))

def sideC :=
  let a := x 4
  let b := add (mul (mul (c 3) sideD) (power a 2)) (tri (-6) 2 9 a)
  let d := mul (mul a (add (mul (c (-18)) a) (c (-58)))) (power (x 12) 2)
  mul (mul (c 6) (x 12)) (add b d)

def sideMult :=
  let a := x 4
  let e := add (mul (c (-15)) sideD) (mul (c 216) (power (x 12) 2))
  let f := add (mul (c (-12)) sideD) (mul (c (-208)) (power (x 12) 2))
  let g := mul (x 2) (x 35)
  let h := add (x 25) (mul (c (-1)) (x 27))
  let u := add (add e (c (-28))) (add (mul (c 48) h) (mul (c 52) g))
  let v := add (add f (c (-2))) (add (mul (c 36) h) (mul (c 52) g))
  mul a (add (mul u a) v)

def sideLast :=
  let a := x 4
  let e := mul (power (x 12) 4) (mul a (tri 5 (-36) (-70) a))
  let f := mul (power (x 12) 2) (add (mul (c 52) (power a 3)) (tri 186 221 95 a))
  let g := add (mul (c (-1)) (power a 3)) (tri (-6) (-9) (-4) a)
  add e (add f g)

def sideResult := add (mul (mul (c 4) sideMult) sideQ) (mul (c (-48)) sideLast)

theorem side_Q_test : checked sideModel (top jumpW sideW 4 2 rowQ) (mul (x 4) sideQ) = true := by
  decide +kernel
theorem side_C_test : checked sideModel (top jumpW sideW 5 3 rowC) sideC = true := by
  decide +kernel
theorem side_test : checked sideModel sideSum sideResult = true := by decide +kernel

end QS.PressurePlace.Face
