module

public import QS.Lib.PlaceProjectionPv

/-! The final comparison with the unrestricted jet. Use the coefficient keys of
`PressureQuarticKeyChecks` with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem check_row : finalCheck 64 64 row 72 0 0 0 (c43O pu pv) = true := by
  decide +kernel

end QS.PressurePlace.Quartic
