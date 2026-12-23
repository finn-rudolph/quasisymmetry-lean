module

public import QS.Lib.ClockLinearExample

/-! Direct reconstruction of the two first-pair examples from the input profiles.
The last test includes the two failed columns at k = 2n. -/

public section

namespace QS.ClockLinearExample

-- Degree three with the first oscillator and both sets of constants.
set_option maxHeartbeats 24000000 in
theorem lower_rows : (lower false && lower true) = true := by decide +kernel

-- One degree-four shape reconstruction, conic reduction and evaluation
-- of the three post-solve columns, including the two nonvanishing tests.
set_option maxHeartbeats 160000000 in
theorem upper_rows : upper = true := by decide +kernel

end QS.ClockLinearExample
