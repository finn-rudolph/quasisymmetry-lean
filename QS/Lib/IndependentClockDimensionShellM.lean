module

public import QS.Lib.IndependentClockDimensionShellChecks

/-! The largest compact comparison. Keeping the terms involving
L,B,DL separate avoids a high-degree substitution into M. -/

public section

namespace QS.IndependentClock.Shell

open ActiveClock.Polar

-- Three rounds of replacing p² Z in the 1061 terms of M Z.
set_option maxHeartbeats 1800000 in
theorem scalar_ok : Verified scalar 3 4 quadState reduced :=
  verified (by decide +kernel)

end QS.IndependentClock.Shell
