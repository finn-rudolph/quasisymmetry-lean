module

public import QS.Lib.ParticularPlacePolar

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Formula

def signModel := model (c 1) (c 1) (x 12) (c 1) (c (-1))

theorem signed_c_good : good (weight 0 1 (-1)) flat 3 0 (signPoly rowC) = true := by
  decide +kernel

theorem signed_m_good : good (weight 0 1 (-1)) flat 4 0 (signPoly rowM) = true := by
  decide +kernel

end QS.PressurePlace.Face
