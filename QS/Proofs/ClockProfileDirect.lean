module

public import QS.Proofs.ClockProfileCached
public import QS.Proofs.ClockProfileIdentity

/-! The original degree bounds, recombinations and leading factors.
The profile and Sylvester checks now share the same seven polynomials.
Agrees.checked transports all the checks to the original recurrence. -/

public section
namespace QS.ClockProfile.Kind

theorem fast_checked : fast.Checked := fast_agrees.checked fast_cached

theorem linear_checked : linear.Checked := linear_agrees.checked linear_cached

end QS.ClockProfile.Kind
