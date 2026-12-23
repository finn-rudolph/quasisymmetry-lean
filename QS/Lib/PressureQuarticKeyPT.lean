module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four check the four pieces `[u^i v^(4-i)] (W(Y)_T · Xl(Y)_T)`, `i ≤ 3`, of `a4` against
the literals `paL 2 i`, one declaration each (at most about 9k monomial products). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem paT0_check : eqvO (paExpr 2 0) (paL 2 0) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paT1_check : eqvO (paExpr 2 1) (paL 2 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paT2_check : eqvO (paExpr 2 2) (paL 2 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paT3_check : eqvO (paExpr 2 3) (paL 2 3) = true := by decide +kernel

end

end QS.PressureQuartic
