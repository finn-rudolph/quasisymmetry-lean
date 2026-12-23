module

public import QS.Lib.ParticularPlaceCLong

/-! Finite check for the unrestricted profiles. The stages are separate
modules to bound the number of large kernel reductions running at once. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

theorem check_jac :
    eqvO (mulR B (fullIns 3).k (intVO (Nat.factorial 3)
      (hcO (3 - 1) (jacO (3 - 1) (fullIns 3)
        ⟨addO x2L.N fullA, x2L.L, subO x2L.T ttL⟩)))) fullB = true := by
  decide +kernel

end

end QS.PressurePlace.Rows
