module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four check the four pieces `[u^i v^(4-i)] (W(Y)_L · Xl(Y)_L)`, `i ≤ 3`, of `a4` against
the literals `paL 1 i`, one declaration each (at most about 25,000 monomial products). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem paL0_check : eqvO (paExpr 1 0) (paL 1 0) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paL1_check : eqvO (paExpr 1 1) (paL 1 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paL2_check : eqvO (paExpr 1 2) (paL 1 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paL3_check : eqvO (paExpr 1 3) (paL 1 3) = true := by decide +kernel

end

end QS.PressureQuartic
