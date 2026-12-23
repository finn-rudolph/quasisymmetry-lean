module

public import QS.Lib.IndependentClockExclusionTripleChecks

/-! Carry checks on the weight-seven coefficients. -/

public section

namespace QS.ClockExclusion.Triple

theorem n_ok : N₂.ok = true := by decide +kernel

end QS.ClockExclusion.Triple
