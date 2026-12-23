module

public import QS.Lib.ParticularPlaceSix

public section

namespace QS.PressurePlace.Face

theorem h_six_bound : good lossSix flat 8 0 (cut (signPoly rowQ3)) = true := by
  decide +kernel

theorem h_six :
    checked (atIndex 6 (atZero (-1))) (top lossSix flat 8 0 (cut (signPoly rowQ3))) sixH =
      true := by decide +kernel

end QS.PressurePlace.Face
