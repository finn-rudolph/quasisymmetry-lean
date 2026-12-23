module

public import QS.Lib.ClockQuadraticExample

/-! Verify the full matched quadratic recurrence and all terminal
coefficients from the inputs in `QS.Data.ClockQuadraticExample`.
No precomputed shape coefficients or terminal rows are needed. -/

public section

namespace QS.ClockQuadraticExample

theorem inverse : zeroRow [(-1, 0), (1, 256^2 + 256^3)] = true := by decide +kernel

-- One direct kernel reduction through degree four, including the two
-- reciprocal guards, conic relation and specialization of every profile.
set_option maxHeartbeats 96000000 in
theorem rows : check = true := by decide +kernel

end QS.ClockQuadraticExample
