module

public import QS.Lib.PressureInputRow3EU

/-! The longitudinal correction `a` of `beforeFree d 3`. -/

@[expose] public section

namespace QS.PressureInput

open QS QS.Cert QS.PressureRowModel QS.PressureInput.Data

noncomputable section

def aL : OTab := some (a3_N, a3_T)

theorem a_check :
    eqvO (mulR B (pilotIns 3).k2i (hcO 3 (longO 3 (pilotIns 3) ⟨x2L.N, x2L.L, subO x2L.T ttL⟩))) aL = true := by
  decide +kernel

end

end QS.PressureInput
