module

public import QS.Lib.HorizonSectionProjection

/-! Direct kernel check of residual jets 0 through 6 at H1. The input
is the reduced polar flow, including all phase and profile terms.
No external tables or generated data are used. -/

public section

namespace QS.IndependentClock.Horizon.Fiber.Test

-- Seven Leibniz jets of the full 904-term lowered scalar row, with the
-- three pivot rows, normal reduction and five elimination steps.
set_option maxHeartbeats 320000000 in
theorem verified : verify = true := by decide +kernel

end QS.IndependentClock.Horizon.Fiber.Test
