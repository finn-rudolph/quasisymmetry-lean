module

public import QS.Lib.ParticularPlaceSignC
public import QS.Lib.ParticularPlaceM

public section

namespace QS.PressurePlace.Face

theorem sign_M : checkSign Rows.rowM = true := by decide +kernel

end QS.PressurePlace.Face
