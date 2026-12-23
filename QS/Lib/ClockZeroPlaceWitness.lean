module

public import QS.Lib.ClockZeroPlaceConclusion
import QS.Lib.ClockZeroPlaceInitialChecks
import QS.Lib.ClockZeroPlaceSteepChecks
import QS.Lib.ClockZeroPlaceSmallChecks
import QS.Lib.ClockZeroPlaceSlowChecks
import QS.Lib.ClockDiskInputLong
import QS.Lib.ClockDiskInputJac
import QS.Lib.ClockDiskInputCompare

public section

namespace QS.ClockCurve.Curve.ZeroPlace

open Code PressurePlace.Quartic

theorem ordinary {u : Curve} {v : Place} (hv : v.o u.z = 0) (hk : 0 < v.o u.k) :
    Outcome u v := by
  obtain ⟨w⟩ := local_of hv hk
  exact classify w initial losses Fast.checks Fast.second Small.verified Small.quartic
    Code.Slow.verified (u.c42_input_of_checks checked_long checked_jac checked_curl)

end QS.ClockCurve.Curve.ZeroPlace
