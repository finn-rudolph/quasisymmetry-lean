module

public import QS.Lib.PlaceProjectionLift
public import QS.Lib.ParticularPlaceLinear
public import QS.Data.PlaceProjection
import QS.Lib.CertSum

/-! Exact remainder of the unrestricted subtraction for the N row.
The correction to the raw quartic row is Change.row. Lift.changes
contains all differential consequences of the lower profiles. The
two explicit quartic-in-k terms in Face.rowN are already included
in the projected polynomial, so the sign of nLeading below is positive.
Only k·ki and n·ni are reduced. -/

@[expose] public section

namespace QS.PressurePlace.Lift

open PressureInput PressureQuartic Cert Face Quartic

noncomputable section

def remainder : CPoly :=
  redP (nLeading.poly ++ negP changes ++ negP Change.row)

/-- The only slots above the original input range are constant
strengths. In particular there are no seventh derivatives to transfer. -/
theorem rem_support :
    RowLift.suppOk (List.range 39 ++ [44, 45, 46, 47]) 48 (orAll remainder) = true := by
  decide +kernel

theorem finite_degree : good finiteW flat 4 0 remainder = true := by decide +kernel
theorem speed_degrees : good (weight 1 0 0) (weight 1 0 1) 3 3 remainder = true := by decide +kernel
theorem total_degree : good jumpW flat 6 0 remainder = true := by decide +kernel

/-- The fast branch in `ParticularAlgebraicity` has bounded tilt and spin,
linear speed, and each differentiation raises the weight by one. -/
theorem fast_degree :
    good (fun i => if i = 4 then 0 else weight 1 1 0 i) flat 4 0 remainder = true := by
  decide +kernel

end

end QS.PressurePlace.Lift
