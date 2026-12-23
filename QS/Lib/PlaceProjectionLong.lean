module

public import QS.Lib.PlaceProjectionProducts

/-! The longitudinal correction, modulo u⁴. Use the coefficient keys of `PressureQuarticKeyChecks`
with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem long_0 : eqvO (longKey 0) (coeffO 0 (4 - 0) long4) = true := by
  decide +kernel

theorem long_1 : eqvO (longKey 1) (coeffO 1 (4 - 1) long4) = true := by
  decide +kernel

theorem long_2 : eqvO (longKey 2) (coeffO 2 (4 - 2) long4) = true := by
  decide +kernel

theorem long_3 : eqvO (longKey 3) (coeffO 3 (4 - 3) long4) = true := by
  decide +kernel

theorem long_hom : hom 3 long4 = true := by
  decide +kernel

end QS.PressurePlace.Quartic
