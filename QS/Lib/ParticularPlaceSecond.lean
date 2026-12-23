module

public import QS.Lib.ParticularPlaceFirstTest

/-! Second root of Riccati. Q₂ and C₃₂ still suffice for d < 4 and at
weight loss four. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

def secondQ :=
  let m := x 4
  let d := x 5
  let a := mul (add d (c (-2))) (add d (c (-5)))
  scaled 8 1 (mul (x 12) (add (mul a m) (add (mul (c 3) d) (c (-10)))))

def coeff3 (a b h j : ℤ) :=
  let d := x 5
  add (mul (add (mul (add (mul (c a) d) (c b)) d) (c h)) d) (c j)

def secondC :=
  let m := x 4
  let a := mul (power m 2) (add (power (x 5) 4) (coeff3 (-27) 226 (-732) 760))
  let b := mul m (coeff3 5 (-150) 880 (-784))
  let t := add (mul (add (mul (c (-48)) (x 5)) (c 412)) (x 5)) (c (-840))
  scaled (-8) 2 (mul (x 12) (add a (add b t)))

def lossFour := weight (-1) 2 (-2)

theorem q_four_bound : good lossFour flat 4 0 (signPoly rowQ) = true := by
  decide +kernel

theorem c_four_bound : good lossFour flat 6 0 (signPoly rowC32) = true := by
  decide +kernel

theorem q_second :
    checked (atZero (-1)) (top mainW signLoss 8 (-1) (signPoly rowQ)) secondQ = true := by
  decide +kernel

theorem c_second :
    checked (atZero (-1)) (top mainW signLoss 10 (-1) (signPoly rowC32)) secondC = true := by
  decide +kernel

end QS.PressurePlace.Face
