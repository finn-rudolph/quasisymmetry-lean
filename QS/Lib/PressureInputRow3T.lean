module

public import QS.Lib.PressureInputRow3PUX

/-! The `Pu` table for the shape of degree three, using `wxL`. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

def puxL : OTab := some (pux_N, pux_T)

theorem pux_check : eqvO (PuOf 3 (pilotIns 3) wxL x3T) puxL = true := by decide +kernel

end

end QS.PressureInput
