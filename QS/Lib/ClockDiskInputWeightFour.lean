module

public import QS.Lib.ClockDiskInputWeight
public import QS.Lib.PlaceProjectionTables
public import QS.Data.ClockDiskInputRow42
public import QS.Data.ClockDiskInputRowQ4

/-! Joint weight and parity guards on the raw quartic rows. -/

public section

namespace QS.PressurePlace.DiskWeight

open Quartic

-- Kernel reduction checks the weight and parity of every term in the full rows.
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

theorem check42 : check 4 row42 = true := by decide +kernel
theorem check43 : check 4 row = true := by decide +kernel
theorem checkQ4 : check 4 rowQ4 = true := by decide +kernel

end QS.PressurePlace.DiskWeight
