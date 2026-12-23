module

public import QS.Lib.ParticularPlacePolarC

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

theorem m_polar_bound : good wr wg 4 3 (signPoly rowM) = true := by decide +kernel

def edgeM := mul (mul (c 48) (power (x 1) 2))
    (add (add (mul (x 6) (x 15)) (mul (c 2) (mul (x 7) (x 14)))) (mul (x 8) (x 13)))

theorem m_polar_tie : check x 20 (top wr wg 4 3 (signPoly rowM)) edgeM = true := by
  decide +kernel

end QS.PressurePlace.Face
