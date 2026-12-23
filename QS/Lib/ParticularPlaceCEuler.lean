module

public import QS.Lib.ParticularPlaceCShape

/-! Finite check for the unrestricted profiles. The stages are separate
modules to bound the number of large kernel reductions running at once. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

theorem check_euler :
    eqvO (mulO B (cstO 3 [(1, 0)]) (hcO 3 (eulerO 3 (fullIns 3) x2L))) ttL = true := by
  decide +kernel

end

end QS.PressurePlace.Rows
