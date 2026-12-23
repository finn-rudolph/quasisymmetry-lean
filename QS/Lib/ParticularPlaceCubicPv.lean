module

public import QS.Lib.ParticularPlaceCubicPu

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

def fullPvX := addO (coeffO 3 0 pvxL) (coeffO 3 0 (cubicChange XvO afterShift))

theorem fullPvX_check :
    eqvO (PvAtOf 3 0 (fullIns 3) fullWx fullShape3) fullPvX = true := by decide +kernel

end

end QS.PressurePlace.Rows
