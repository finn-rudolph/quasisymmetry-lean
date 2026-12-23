module

public import QS.Proofs.PlaceSpinLiftDropBase

/-! The band and the residual are checked directly against the
particular quartic polynomial and the actual lower rows. -/

public section

namespace QS.PressurePlace.LiftJet.Spin.Drop

open Cert Face Rows

-- Long coefficient lists are traversed by kernel reduction.
set_option maxRecDepth 1000000

-- The kernel traverses all three derivative chains through Q⁽⁵⁾, C⁽³⁾ and M⁽²⁾.
set_option maxHeartbeats 2000000 in
theorem admissible :
    (ready qs (trim rowQ) && ready cc (trim rowC) && ready ms (trim cleanM)) = true := by
  decide +kernel

-- The kernel reduces 120 C₄₂ against thirteen multiples of the lower rows
-- and their derivatives and the 986-term band before checking support and weight.
set_option maxHeartbeats 24000000 in
theorem checked :
    (RowLift.suppOk (List.range 40 ++ [44,45,46,47]) 48 (orAll residual) &&
      good (weight 1 0 1) flat 2 0 residual) = true := by
  decide +kernel

end QS.PressurePlace.LiftJet.Spin.Drop
