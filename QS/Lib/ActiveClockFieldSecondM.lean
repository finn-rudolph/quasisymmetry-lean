module

public import QS.Lib.ActiveClockFieldTruncateM

/-! Second-order compatibility calculation for M. -/

public section

namespace QS.ActiveClock.Torsion

theorem m_support : legal partly = true := by decide +kernel

theorem m_check : agree reducedM mTarget = true := by decide +kernel

end QS.ActiveClock.Torsion
