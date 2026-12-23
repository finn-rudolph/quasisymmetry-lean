module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four compare the literal `b4L` at the three keys `(i, 4 - i)`, `i ≤ 2`, against
`bKey i` (`k [u^i v^(3-i)] jacResidual d Z / (4 - i)` from the literal minors `mnL` and the
literal `xlYT`), and `b4L` empty at every other key `(i, j)` with `i ≤ 2`, `i + j ≤ 5` (`b4`
is homogeneous of degree 4). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem bKey0_check : eqvO (bKey 0) (coeffO 0 (4 - 0) b4L) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem bKey1_check : eqvO (bKey 1) (coeffO 1 (4 - 1) b4L) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem bKey2_check : eqvO (bKey 2) (coeffO 2 (4 - 2) b4L) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem bEmpty_check : (keysU 2 5).all (fun k => Nat.beq (k.1 + k.2) 4 ||
    isNil (lookT (QS.PressureQuartic.Data.b4p1_T ++ QS.PressureQuartic.Data.b4p2_T) k.1 k.2)) = true := by
  decide +kernel

end

end QS.PressureQuartic
