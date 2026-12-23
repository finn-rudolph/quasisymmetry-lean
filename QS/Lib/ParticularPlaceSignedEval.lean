module

public import QS.Lib.ParticularPlaceSignedBound

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Formula

def signedC :=
  let k := power (x 0) 2
  let b := add (mul (c 72) (x 25)) (add (mul (c 18) (x 37))
    (add (mul (c (-36)) (x 27)) (c 6)))
  add (mul (c 144) (x 26)) (mul (x 19) (add (mul k b)
    (add (mul (c 48) (power (x 35) 2)) (mul (c 912) (x 12)))))

def signedM :=
  let b := add (mul (c 640) (x 25)) (add (mul (c 160) (x 37))
    (add (mul (c (-320)) (x 27)) (c 200)))
  add b (mul (power (x 1) 2) (add (mul (c (-384)) (mul (x 19) (x 26)))
    (add (mul (c 128) (power (x 35) 2)) (mul (c 7016) (x 12)))))

theorem signed_c_check :
    check signModel 39 (top (weight 0 1 (-1)) flat 3 0 (signPoly rowC)) signedC = true := by
  decide +kernel

theorem signed_m_check :
    check signModel 39 (top (weight 0 1 (-1)) flat 4 0 (signPoly rowM)) signedM = true := by
  decide +kernel

end QS.PressurePlace.Face
