module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four check the component `L` of `Xl d Y` modulo `u⁴` against the literal `xlYT.L`,
every coefficient of `keysU 3 4`. One declaration (about 36k derivative steps). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluation recurses deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem xlL_check : keyChk (comp (XlL 4 quarticIns Yt) 1) (comp xlYT 1) (keysU 3 4) = true := by decide +kernel

end

end QS.PressureQuartic
