module

public import QS.Lib.ParticularPlaceCubicW

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

def fullPuX := addO (coeffO 2 1 puxL) (coeffO 2 1 (cubicChange XuO afterShift))

theorem fullPuX_check :
    eqvO (PuAtOf 2 1 (fullIns 3) fullWx fullShape3) fullPuX = true := by decide +kernel

end

end QS.PressurePlace.Rows
