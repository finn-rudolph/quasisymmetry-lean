module

public import QS.Lib.PressureInputRow3X3
public import QS.Data.PressureInputRow3DataW

/-! The `W` table for the shape of degree three. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

/-- The literal `W` of the shape of degree 3. -/
def wxL : TTab := ⟨some (wxN_N, wxN_T), some (wxL_N, wxL_T), some (wxT_N, wxT_T)⟩

theorem wx_check : eqvT (WO 3 (pilotIns 3) x3T) wxL = true := by decide +kernel

end

end QS.PressureInput
