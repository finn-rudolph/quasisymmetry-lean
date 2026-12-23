module

public import QS.Lib.PlaceProjectionWL

/-! The v⁴ entry of Pu before solving for the free term. Use the coefficient keys of
`PressureQuarticKeyChecks` with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem pu_0 : eqvO (puPart 0) puN = true := by
  decide +kernel

theorem pu_1 : eqvO (puPart 1) puL = true := by
  decide +kernel

theorem pu_2 : eqvO (puPart 2) puT = true := by
  decide +kernel

theorem pu_D : eqvO puDensity puD = true := by
  decide +kernel

theorem pu_sum : eqvO (pieceSum puN puL puT puD) pu = true := by
  decide +kernel

end QS.PressurePlace.Quartic
