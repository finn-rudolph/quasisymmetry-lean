module

public import QS.Lib.PressureInputRow3T

/-! The `Pv` table for the shape of degree three, using `wxL`, and the terminal polynomial `term3T`
of row three. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

def pvxL : OTab := some (pvx_N, pvx_T)

theorem pvx_check : eqvO (PvOf 3 (pilotIns 3) wxL x3T) pvxL = true := by decide +kernel

/-- The terminal polynomial of row 3. -/
def term3T : OTab := termOf 3 puxL pvxL 3

end

end QS.PressureInput
