module

public import QS.Lib.PlaceProjectionTables

/-! The cubic columns that supply the fourth Euler correction. -/

public section

namespace QS.PressurePlace.Quartic

open PressureInput Rows

theorem pu3_check_full : eqvO (PuOf 3 (fullIns 3) fullWx fullShape3) pu3 = true := by
  decide +kernel

theorem pv3_check_full : eqvO (PvOf 3 (fullIns 3) fullWx fullShape3) pv3 = true := by
  decide +kernel

end QS.PressurePlace.Quartic
