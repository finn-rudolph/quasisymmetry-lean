module

public import QS.Lib.ParticularPlacePolarBounds

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

def detC := mul (c 24) (mul (x 19)
    (add (mul (c (-1)) (add (mul (x 5) (x 15)) (mul (x 6) (x 14))))
      (add (mul (x 7) (x 13)) (mul (x 8) (x 12)))))

def edgeC := add detC (mul (c 6) (mul (x 19) (mul (power (x 0) 2) (x 7))))

theorem c_polar_shift :
    (top wr wu 3 3 (signPoly rowC)).all (fun e => decide (deg wg e.2 = 2)) = true := by
  decide +kernel

theorem c_polar_lead : check x 20 (top wr wu 3 3 (signPoly rowC)) detC = true := by
  decide +kernel

theorem c_polar_tie : check x 20 (top wr wg 3 2 (signPoly rowC)) edgeC = true := by
  decide +kernel

end QS.PressurePlace.Face
