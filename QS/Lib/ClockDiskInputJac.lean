module

public import QS.Lib.ClockDiskInput

/-! The complete Jacobian correction, including [u³v]. See
PlaceProjectionTables.jac4 and gen/place_projection.py. -/

public section

namespace QS.PressurePlace.Quartic

-- The full determinant uses all six products and long sparse coefficient lists.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 1000000 in
theorem checked_jac : checkJac = true := by decide +kernel

end QS.PressurePlace.Quartic
