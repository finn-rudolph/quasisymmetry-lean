module

public import QS.Lib.ParticularPlaceMove
public import QS.Lib.ParticularPlaceThree

/-! Three tests for L bigger than k⁻² at a curvature zero. The
nominal jet has P = 1 and hence P₁ equals the exponent b of L. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

def dropModel (a : Formula) :=
  unitK (nominal (x 4) (c 1) (x 12) (x 6) a)

def offset (d : ℤ) := add (c d) (mul (c (-1)) (x 6))

def zeroSpeedC :=
  mul (mul (c 96) (mul (x 19) (x 12))) (mul (power (x 6) 2) (add (x 6) (c 2)))

def endSpeedQ :=
  mul (mul (c 2) (x 6)) (add (mul (c 8) (x 12)) (c 1))

def endSpeedC :=
  let b := x 6
  let u := add (add (mul (c 8) (power b 3)) (mul (c 32) (power b 2)))
    (add (mul (c (-24)) b) (c (-32)))
  let w := add (power b 2) (add (mul (c (-5)) b) (c (-4)))
  mul (mul (c 12) (x 19)) (add (mul (x 12) u) w)

def dropQ :=
  let b := x 6
  let z := mul (c 2) (x 13)
  mul (mul (c 8) (x 12)) (mul (add b z) (add (add (mul (c 2) b) z) (c (-2))))

theorem drop_q : good (smallW (-2)) fallW 4 2 moveQ = true := by decide +kernel

theorem drop_edge : ends (smallW (-2)) normW 4 (-1) 2 moveQ = true := by decide +kernel

theorem drop_q_check : check (dropModel (mul (c 2) (x 13))) 39
    (top3 (smallW (-2)) normW fallW 4 (-1) 2 moveQ) dropQ = true := by decide +kernel

theorem drop_q_end : good (smallW (-4)) fallW 2 2 moveQ = true := by decide +kernel

theorem drop_q_end_check : check (dropModel (offset 2)) 39
    (top (smallW (-4)) fallW 2 2 moveQ) endSpeedQ = true := by decide +kernel

end QS.PressurePlace.Face
