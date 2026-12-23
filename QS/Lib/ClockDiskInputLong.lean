module

public import QS.Lib.ClockDiskInput

/-! The complete longitudinal correction, including [u⁴]. See
PlaceProjectionTables.long4 and gen/place_projection.py. -/

public section

namespace QS.PressurePlace.Quartic

-- The full degree-four product reduces the large sparse coefficient lists at all five keys.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 1000000 in
theorem checked_long : checkLong = true := by decide +kernel

end QS.PressurePlace.Quartic
