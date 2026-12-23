module

public import QS.Lib.ParticularPlaceHighValue

/-! The same augmented determinant at both ends, using the amplitude
of the smaller signed component as the first unknown. At a zero, the
previous calculation forces I₂ and b₁₁ to vanish. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

def highD := wt 0 1 1 1 (-1)
def highL := highW (-4)
def highR := wt 1 2 2 2 0

def tri (a b d : ℤ) (z : Formula) :=
  add (mul (c a) (power z 2)) (add (mul (c b) z) (c d))

def highParam := add (add (mul (c 4) (x 25)) (x 37)) (mul (c (-2)) (x 27))

def highEndQ :=
  let a := x 4
  let b := mul (tri 8 40 32 a) (x 12)
  let d := add (mul a highParam) (add (mul (c 2) a) (c 4))
  mul (mul (c (-1)) a) (add b d)

def highEndC :=
  let a := x 4
  let b := mul (add (mul (c 152) (power a 3)) (tri 216 0 (-64) a)) (x 12)
  let d := add (mul (mul (c 3) (power a 2)) highParam) (tri 1 (-4) (-8) a)
  mul (mul (mul (c 6) (x 19)) (add a (c 1))) (add b d)

def highEndM :=
  let a := x 4
  let p := add (mul (c 1754) (power a 4)) (mul (c 4864) (power a 3))
  let b := mul (add p (tri 3728 (-96) (-768) a)) (x 12)
  let r := mul (add (mul (c 40) (power a 3)) (mul (c 45) (power a 2))) highParam
  let d := add r (add (mul (c 50) (power a 3)) (tri 85 (-60) (-96) a))
  mul (mul (c 4) (add a (c 1))) (add b d)

theorem high_ql : good highL highD 2 2 (cut (signPoly rowQ)) = true := by decide +kernel
theorem high_cl : good highL highD 4 3 (cut (signPoly rowC)) = true := by decide +kernel
theorem high_ml : good highL highD 8 4 (cut (signPoly rowM)) = true := by decide +kernel
theorem high_qr : good highR highD 6 2 (signPoly rowQ) = true := by decide +kernel
theorem high_cr : good highR highD 8 3 (signPoly rowC) = true := by decide +kernel
theorem high_mr : good highR highD 8 4 (signPoly rowM) = true := by decide +kernel

theorem high_eqQ : top highL highD 2 2 (cut (signPoly rowQ)) =
    top highR highD 6 2 (signPoly rowQ) := by decide +kernel
theorem high_eqC : top highL highD 4 3 (cut (signPoly rowC)) =
    top highR highD 8 3 (signPoly rowC) := by decide +kernel
theorem high_eqM : top highL highD 8 4 (cut (signPoly rowM)) =
    top highR highD 8 4 (signPoly rowM) := by decide +kernel

theorem high_checkQ : checked (highVal (highOffset 2)) (top highR highD 6 2 (signPoly rowQ))
    highEndQ = true := by decide +kernel
theorem high_checkC : checked (highVal (highOffset 2)) (top highR highD 8 3 (signPoly rowC))
    highEndC = true := by decide +kernel
theorem high_checkM : checked (highVal (highOffset 2)) (top highR highD 8 4 (signPoly rowM))
    highEndM = true := by decide +kernel

end QS.PressurePlace.Face
