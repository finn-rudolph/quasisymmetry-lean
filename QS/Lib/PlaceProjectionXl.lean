module

public import QS.Lib.PlaceProjectionEuler

/-! Arclength derivatives after the Euler correction, modulo u⁴. Use the coefficient keys of
`PressureQuarticKeyChecks` with unrestricted tables and inputs. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput PressureQuartic

-- Kernel recursion through the sparse coefficient lists exceeds the default depth.
set_option maxRecDepth 1000000

theorem xl_0 : keyChk (comp (XlL 4 inputs Y) 0) (comp xl 0) (keysU 3 4) = true := by
  decide +kernel

theorem xl_1 : keyChk (comp (XlL 4 inputs Y) 1) (comp xl 1) (keysU 3 4) = true := by
  decide +kernel

theorem xl_2 : keyChk (comp (XlL 4 inputs Y) 2) (comp xl 2) (keysU 3 4) = true := by
  decide +kernel

end QS.PressurePlace.Quartic
