module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four check the component `N` of `Xl d Y` modulo `u⁴` (`Y` of
`beforeFree d 4 (shape d 3)`) against the literal `xlYT.N`, every coefficient `u^i v^j` with
`i ≤ 3`, `i + j ≤ 4` (`keysU 3 4`). One declaration (about 25,000 derivative steps). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluation recurses deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem xlN_check : keyChk (comp (XlL 4 quarticIns Yt) 0) (comp xlYT 0) (keysU 3 4) = true := by decide +kernel

end

end QS.PressureQuartic
