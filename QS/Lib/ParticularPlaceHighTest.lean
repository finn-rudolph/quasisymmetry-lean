module

public import QS.Lib.ParticularPlaceHighSign

/-! Signed leading forms for x of exponent a < −2. The first
test excludes G of order 2a+2. The next pair of tests force
the constant residue of G and the profile combination to vanish. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

def highVal (q : Formula) :=
  unitK (nominal (x 4) (add (x 4) (c 1)) (x 12) (x 4) q)

def highA := weight (-1) 2 0

def highC :=
  let a := x 4
  let u := add (mul (c 3) a) (c 2)
  let v := add (mul (c 3) (power a 2)) (add (mul (c (-8)) a) (c (-4)))
  mul (mul (mul (c 48) (x 19)) (x 12)) (mul (add a (c 1)) (mul u v))

theorem high_c_good : good highA crossD 8 5 (signPoly rowC) = true := by decide +kernel

theorem high_c_check : check (highVal (add (x 4) (c 2))) 39
    (top highA crossD 8 5 (signPoly rowC)) highC = true := by decide +kernel

def highW (y : ℤ) := wt (-1) 2 2 2 y

def highOffset (d : ℤ) := add (c d) (mul (c (-1)) (x 4))

def highQ0 :=
  let a := x 4
  let P := add a (c 1)
  mul (mul (c (-4)) (mul a P)) (add (mul (c 2) (mul (x 12) P)) (mul (c (-1)) stepK))

def highC0 :=
  let a := x 4
  let P := add a (c 1)
  let U := add (mul (c 19) (power a 2)) (add (mul (c 14) a) (c 2))
  mul (mul (mul (c 48) (x 19)) (mul a P))
    (add (mul (x 12) U) (mul (add a (c (-1))) stepK))

theorem high_q0_good : good (highW (-2)) (wt 0 1 1 1 (-1)) 4 2 (signPoly rowQ) = true := by decide +kernel
theorem high_c0_good : good (highW (-2)) (wt 0 1 1 1 (-1)) 6 3 (signPoly rowC) = true := by decide +kernel

theorem high_q0_check : checked (highVal (mul (c (-1)) (x 4)))
    (top (highW (-2)) (wt 0 1 1 1 (-1)) 4 2 (signPoly rowQ)) highQ0 = true := by decide +kernel
theorem high_c0_check : checked (highVal (mul (c (-1)) (x 4)))
    (top (highW (-2)) (wt 0 1 1 1 (-1)) 6 3 (signPoly rowC)) highC0 = true := by decide +kernel

def highMidQ :=
  let a := x 4
  let e := x 5
  mul (mul (mul (c 4) (x 12)) (add a (c 1)))
    (mul (add a (mul (c 2) e)) (add (add e (mul (c (-2)) a)) (c (-2))))

def highMidC :=
  let a := x 4
  let e := x 5
  let r := add (mul (c 76) (power a 3)) (mul (c 26) (mul (power a 2) e))
  let s := add (mul (c 56) (power a 2)) (mul (c (-19)) (mul a (power e 2)))
  let t := add (mul (c 34) (mul a e)) (mul (c 8) a)
  let u := add (mul (c (-2)) (power e 3)) (mul (c (-12)) (power e 2))
  mul (mul (mul (c 12) (x 19)) (mul (x 12) (add a (c 1))))
    (add (add r s) (add (add t u) (mul (c 16) e)))

theorem high_q_mid : ends (highW (-2)) normW 4 (-1) 2 (cut (signPoly rowQ)) = true := by
  decide +kernel
theorem high_q_midl : good (highW (-2)) (wt 0 1 1 1 (-1)) 4 2 (cut (signPoly rowQ)) = true := by
  decide +kernel
theorem high_c_mid : ends (highW (-2)) normW 6 (-1) 2 (cut (signPoly rowC)) = true := by
  decide +kernel
theorem high_c_midl : good (highW (-2)) (wt 0 1 1 1 (-1)) 6 3 (cut (signPoly rowC)) = true := by
  decide +kernel

theorem high_mid_q_check : check
    (highVal (add (x 5) (mul (c (-1)) (x 4)))) 39
    (top3 (highW (-2)) normW (wt 0 1 1 1 (-1)) 4 (-1) 2 (cut (signPoly rowQ))) highMidQ = true := by
  decide +kernel

theorem high_mid_c_check : check
    (highVal (add (x 5) (mul (c (-1)) (x 4)))) 39
    (top3 (highW (-2)) normW (wt 0 1 1 1 (-1)) 6 (-1) 3 (cut (signPoly rowC))) highMidC = true := by
  decide +kernel

end QS.PressurePlace.Face
