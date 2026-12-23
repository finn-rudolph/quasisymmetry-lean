module

public import QS.Proofs.ClockProfileSteps

/-! Identify the seven witnesses in `QS.Data.ClockProfileShared` with
the original recurrence and check the Q₃ and M₃ pivots. After rewriting
via the verified steps only the residuals and projection remain. Both
applications share this comparison. -/

public section
namespace QS.ClockProfile.Kind

-- The nested reads of the packed terms exceed the default depth.
set_option maxRecDepth 1000000 in
-- Compute all eight residuals from the verified state and compare every term.
set_option maxHeartbeats 1000000000 in
theorem fast_agrees : fast.Agrees := by
  simp only [Agrees,pivotTest,rcTest,rows,project,lower,energy,solution,rest,
    pivotR,pivotRc,H4,fast_steps.quad,fast_steps.mixed,fast_steps.full]
  decide +kernel

-- The linear case has the same nested reads.
set_option maxRecDepth 1000000 in
-- Compute the residuals and projections in the second quadratic field.
set_option maxHeartbeats 1000000000 in
theorem linear_agrees : linear.Agrees := by
  simp only [Agrees,pivotTest,rcTest,rows,project,lower,energy,solution,rest,
    pivotR,pivotRc,H4,linear_steps.quad,linear_steps.mixed,linear_steps.full]
  decide +kernel

end QS.ClockProfile.Kind
