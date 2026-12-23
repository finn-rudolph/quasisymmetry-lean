module

public import QS.Lib.ParticularPlaceCEuler

/-! Finite check for the unrestricted profiles. The stages are separate
modules to bound the number of large kernel reductions running at once. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

theorem check_long :
    eqvO (mulR B (fullIns 3).k2i
      (hcO 3 (longO 3 (fullIns 3) ⟨x2L.N, x2L.L, subO x2L.T ttL⟩))) fullA = true := by
  decide +kernel

end

end QS.PressurePlace.Rows
