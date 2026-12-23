module

public import QS.Lib.ParticularPlaceRaw
public import QS.Lib.ParticularPlaceInterval

/-! Open interval 0 < d < 4 in the first indicial test at zero. -/

@[expose] public section

namespace QS.PressurePlace.Face

def mainW := weight (-1) 2 2
def signLoss := weight 0 0 (-1)

theorem q_zero_ends : ends mainW signLoss 8 (-1) 4 (signPoly rowQ) = true := by
  decide +kernel

theorem c_zero_ends : ends mainW signLoss 10 (-1) 4 (signPoly rowC32) = true := by
  decide +kernel

end QS.PressurePlace.Face
