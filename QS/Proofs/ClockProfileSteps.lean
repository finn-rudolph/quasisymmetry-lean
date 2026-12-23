module

public import QS.Data.ClockProfileSteps

/-! Check each pair of corrections in `QS.Data.ClockProfileSteps` on the
state determined by the previous pairs. The current is checked after the
second-order solve. Steps.Valid.full identifies the resulting state with
the one used to define all the residuals in ClockProfileEight. -/

public section
namespace QS.ClockProfile.Kind

-- The packed input contains long nested sums and products of series.
set_option maxRecDepth 1000000 in
-- Check the five successive two-row solves and the order-two current.
set_option maxHeartbeats 1000000000 in
theorem fast_steps : fast.steps.Valid :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

-- The linear profile uses the same packed inputs.
set_option maxRecDepth 1000000 in
-- Check each solve again in the second quadratic field.
set_option maxHeartbeats 1000000000 in
theorem linear_steps : linear.steps.Valid :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

end QS.ClockProfile.Kind
