module

public import QS.Lib.ParticularPlaceN

/-! The signed finite face. Only the part of acceleration degree
at least five needs the change of variables. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

theorem sign_N : checkSign nHigh = true := by decide +kernel

theorem n_sign_bound : good (weight 0 1 (-1)) flat 5 0 (signPoly nHigh) = true := by
  decide +kernel

def nSign :=
  let A := add (power (x 35) 2) (mul (c (-3)) (mul (x 19) (x 26)))
  let b := add (mul (c 1340) (x 25)) (add (mul (c 335) (x 37))
    (add (mul (c (-670)) (x 27)) (c 550)))
  mul (c 8) (add (mul (power (x 0) 2) b)
    (add (mul (c (-716)) A) (mul (c (-17864)) (x 12))))

theorem n_sign_check :
    check (nominal (c 1) (c 1) (x 12) (c 1) (c (-1))) 39
      (top (weight 0 1 (-1)) flat 5 0 (signPoly nHigh)) nSign = true := by
  decide +kernel

end QS.PressurePlace.Face
