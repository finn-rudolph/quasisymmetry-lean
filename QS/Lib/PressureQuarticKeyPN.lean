module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four check the four pieces `[u^i v^(4-i)] (W(Y)_N · Xl(Y)_N)`, `i ≤ 3`, of `a4` against
the literals `paL 0 i`, one declaration each (at most about 23k monomial products). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem paN0_check : eqvO (paExpr 0 0) (paL 0 0) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paN1_check : eqvO (paExpr 0 1) (paL 0 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paN2_check : eqvO (paExpr 0 2) (paL 0 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem paN3_check : eqvO (paExpr 0 3) (paL 0 3) = true := by decide +kernel

end

end QS.PressureQuartic
