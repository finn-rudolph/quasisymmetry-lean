module

public import QS.Lib.ActiveClockFieldCorrections

/-! Second-order compatibility calculation for C. -/

public section

namespace QS.ActiveClock.Torsion

theorem c_check : agree Frame.col cTarget = true := by decide +kernel

end QS.ActiveClock.Torsion
