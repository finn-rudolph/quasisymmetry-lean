module

public import QS.Lib.ClockDiskInputCurve
import QS.Lib.ClockDiskInputLong
import QS.Lib.ClockDiskInputJac
import QS.Lib.ClockDiskInputCompare

/-! The shared C₄₂ input for bounded and divergent spin.
Use `diskVars` before imposing any speed or absence of modes. -/

public section

namespace QS.ClockCurve.Curve

open PressurePlace.Quartic Cert

/-- All orders of the raw quartic column at the curve's center. -/
theorem c42_input (u : Curve) : eval u.diskVars row42 = 0 :=
  u.c42_input_of_checks checked_long checked_jac checked_curl

end QS.ClockCurve.Curve
