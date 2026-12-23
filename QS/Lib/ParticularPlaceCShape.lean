module

public import QS.Lib.ParticularPlaceCInputs

/-! Finite check for the unrestricted profiles. The stages are separate
modules to bound the number of large kernel reductions running at once. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

theorem check_shape : eqvT (shapeO 3 (fullIns 3) 2) x2L = true := by
  decide +kernel

end

end QS.PressurePlace.Rows
