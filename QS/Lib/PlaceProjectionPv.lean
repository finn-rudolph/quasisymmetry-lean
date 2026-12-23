module

public import QS.Lib.PlaceProjectionPu

/-! The uv³ entry of Pv before solving for the free term. Use the coefficient keys of
`PressureQuarticKeyChecks` with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem pv_0 : eqvO (pvPart 0) pvN = true := by
  decide +kernel

theorem pv_1 : eqvO (pvPart 1) pvL = true := by
  decide +kernel

theorem pv_2 : eqvO (pvPart 2) pvT = true := by
  decide +kernel

theorem pv_D : eqvO pvDensity pvD = true := by
  decide +kernel

theorem pv_sum : eqvO (pieceSum pvN pvL pvT pvD) pv = true := by
  decide +kernel

end QS.PressurePlace.Quartic
