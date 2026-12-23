module

public import QS.Lib.PressureInputPilot
public import QS.Lib.PressureInputEqv
public import QS.Data.PressureInputRow3Data

/-! The first check for `PressureInputRow3` recomputes the degree-two shape and compares it with
`x2L`. The checks occupy successive modules to limit concurrent memory use. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

/-- The literal shape of degree 2. -/
def x2L : TTab := ⟨some (x2N_N, x2N_T), some (x2L_N, x2L_T), some (x2T_N, x2T_T)⟩

theorem x2_check : eqvT (shapeO 3 (pilotIns 3) 2) x2L = true := by decide +kernel

end

end QS.PressureInput
