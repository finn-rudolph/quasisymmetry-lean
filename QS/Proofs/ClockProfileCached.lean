module

public import QS.Lib.ClockProfileReuse

/-! Check all row expansions, degree bounds and exceptional factors
on the seven polynomials in `QS.Data.ClockProfileShared`. `Agrees.checked` transports this result
to the original recurrence. -/

public section
namespace QS.ClockProfile.Kind

-- The nested column replacements create long lists of unsummed terms.
set_option maxRecDepth 1000000 in
-- Check 22 recombinations and all 12 plans for this profile.
set_option maxHeartbeats 100000000 in
theorem fast_cached : fast.Cached :=
  @of_decide_eq_true _ fast.cachedTest (by decide +kernel)

-- The linear case uses the same nested column operations.
set_option maxRecDepth 1000000 in
-- Check the second profile's 22 recombinations and 12 plans.
set_option maxHeartbeats 100000000 in
theorem linear_cached : linear.Cached :=
  @of_decide_eq_true _ linear.cachedTest (by decide +kernel)

end QS.ClockProfile.Kind
