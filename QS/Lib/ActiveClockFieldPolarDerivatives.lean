module

public import QS.Lib.ActiveClockFieldSupports

/-! Exact derivatives for the last two slots of the normalized frame. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open RowLift Packed

noncomputable section

def DB := B.diff frame consts
def DDL := DL.diff frame consts

theorem DB_check : DB.ok = true ∧ limit DB 3 = true ∧ uses DB quadState = true := by
  decide +kernel

theorem DDL_check : DDL.ok = true ∧ limit DDL 3 = true ∧ uses DDL quadState = true := by
  decide +kernel

end

end QS.ActiveClock.Polar
