module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four compare the literal `a4L` at the four keys `(i, 4 - i)`, `i ≤ 3`, against
`aKey i` (the three literal pieces `paL c i` minus `[u^i v^(4-i)] (density · longitudinal)`,
times `1/(2k)`), and `a4L` empty at every other key `(i, j)` with `i ≤ 3`, `i + j ≤ 5` (`a4`
is homogeneous of degree 4). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem aKey0_check : eqvO (aKey 0) (coeffO 0 (4 - 0) a4L) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem aKey1_check : eqvO (aKey 1) (coeffO 1 (4 - 1) a4L) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem aKey2_check : eqvO (aKey 2) (coeffO 2 (4 - 2) a4L) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem aKey3_check : eqvO (aKey 3) (coeffO 3 (4 - 3) a4L) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem aEmpty_check : (keysU 3 5).all (fun k => Nat.beq (k.1 + k.2) 4 ||
    isNil (lookT (QS.PressureQuartic.Data.a4p1_T ++ QS.PressureQuartic.Data.a4p2_T) k.1 k.2)) = true := by
  decide +kernel

end

end QS.PressureQuartic
