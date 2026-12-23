module

public import QS.Lib.ActiveClockFieldCorrection

/-! The final first-order identity for the rates, using the full extended row. -/

public section

namespace QS.ActiveClock.Polar

open Packed

theorem correction_V :
    certified (times (const 4) (trim5 (shifted prolonged 3))) vTarget shortRules = true := by
  decide +kernel

end QS.ActiveClock.Polar
