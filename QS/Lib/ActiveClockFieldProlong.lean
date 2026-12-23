module

public import QS.Lib.ActiveClockFieldPolarDerivatives

/-! The complete first differential consequence of the polar M row. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open RowLift Packed

noncomputable section

def prolonged := plus (M.diff frame consts) (prod [const 6, A, M])

theorem prolonged_check :
    prolonged.ok = true ∧ limit prolonged 4 = true ∧
    check (above prolonged 3) (above V 3) = true := by
  decide +kernel

end

end QS.ActiveClock.Polar
