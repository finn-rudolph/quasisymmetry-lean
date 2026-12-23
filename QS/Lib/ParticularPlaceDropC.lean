module

public import QS.Lib.ParticularPlaceDrop

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

theorem drop_c : good (smallW (-2)) fallW 6 3 moveC = true := by decide +kernel

theorem drop_c_check : check (dropModel (mul (c (-1)) (x 6))) 39
    (top (smallW (-2)) fallW 6 3 moveC) zeroSpeedC = true := by decide +kernel

theorem drop_c_end : good (smallW (-4)) fallW 4 3 moveC = true := by decide +kernel

theorem drop_c_end_check : check (dropModel (offset 2)) 39
    (top (smallW (-4)) fallW 4 3 moveC) endSpeedC = true := by decide +kernel

end QS.PressurePlace.Face
