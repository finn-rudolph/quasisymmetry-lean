module

public import QS.Lib.ActiveClockFieldCorrections

/-! Second-order compatibility calculation for F. -/

public section

namespace QS.ActiveClock.Torsion

theorem f_check : agree dF fTarget = true := by decide +kernel

end QS.ActiveClock.Torsion
