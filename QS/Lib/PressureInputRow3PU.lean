module

public import QS.Lib.PressureInputRow3BF

/-! The `Pu` table for `beforeFree d 3`. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

def pu3L : OTab := some (pu3_N, pu3_T)

theorem pu3_check : eqvO (PuO 3 (pilotIns 3) bf3T) pu3L = true := by decide +kernel

end

end QS.PressureInput
