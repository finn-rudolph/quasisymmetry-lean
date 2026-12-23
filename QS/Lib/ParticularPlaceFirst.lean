module

public import QS.Lib.ParticularPlaceNominal

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

def scaled (c₀ : ℤ) (j : ℕ) (a : Formula) :=
  mul (mul (mul (c c₀) (power (x 2) (j + 3))) (mul (power (x 4) j) (add (x 4) (c 1)))) a

def firstQ :=
  let m := x 4
  let d := x 5
  scaled 8 1 (mul (x 12) (mul (add d (c (-4))) (add (mul m (add d (c (-8)))) (c (-3)))))

def firstC :=
  let m := x 4
  let d := x 5
  let D := add d (c (-8))
  let a := mul (power m 2) (mul D (add d (c (-10))))
  let b := mul m (add (mul (c (-5)) d) (c 10))
  scaled (-8) 2 (mul (x 12) (mul D (mul (add d (c (-4))) (add a (add b (c (-48)))))))

theorem q_first :
    checked (atZero 1) (top mainW signLoss 8 (-1) (signPoly rowQ)) firstQ = true := by
  decide +kernel

theorem c_first :
    checked (atZero 1) (top mainW signLoss 10 (-1) (signPoly rowC32)) firstC = true := by
  decide +kernel

end QS.PressurePlace.Face
