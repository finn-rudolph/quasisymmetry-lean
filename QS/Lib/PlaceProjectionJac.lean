module

public import QS.Lib.PlaceProjectionMinors

/-! The Jacobian correction, modulo u³. Use the coefficient keys of `PressureQuarticKeyChecks`
with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem jac_0 : eqvO (jacKey4 0) (coeffO 0 (4 - 0) jac4) = true := by
  decide +kernel

theorem jac_1 : eqvO (jacKey4 1) (coeffO 1 (4 - 1) jac4) = true := by
  decide +kernel

theorem jac_2 : eqvO (jacKey4 2) (coeffO 2 (4 - 2) jac4) = true := by
  decide +kernel

theorem jac_hom : hom 2 jac4 = true := by
  decide +kernel

end QS.PressurePlace.Quartic
