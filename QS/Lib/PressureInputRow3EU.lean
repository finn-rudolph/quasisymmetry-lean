module

public import QS.Lib.PressureInputRow3X2

/-! The Euler correction `t` of `beforeFree d 3` is `scalar (1/3) * degreePart (euler d X₂) 3`. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

def ttL : OTab := some (tt_N, tt_T)

theorem tt_check : eqvO (mulO B (cstO 3 [(1, 0)]) (hcO 3 (eulerO 3 (pilotIns 3) x2L))) ttL = true := by
  decide +kernel

end

end QS.PressureInput
