module

public import QS.Lib.PressureInputRow3PU
public import QS.Data.PressureInputRow3DataX

/-! The `Pv` table for `beforeFree d 3` and the shape of degree three (`x3T`, the result of `advance`
with the free term). -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

def pv3L : OTab := some (pv3_N, pv3_T)

theorem pv3_check : eqvO (PvO 3 (pilotIns 3) bf3T) pv3L = true := by decide +kernel

/-- The shape of degree 3. -/
def x3T : TTab := advTOf (pilotIns 3) 3 bf3T (termOf 3 pu3L pv3L 3)

end

end QS.PressureInput
