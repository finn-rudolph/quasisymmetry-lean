module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four check the component `T` of `Xl d Y` modulo `u⁴` against the literal `xlYT.T`,
in three declarations of at most about 45k derivative steps each (the keys `(3, 1)`, then
`(1, 3)` and `(2, 2)`, then the rest), assembled into `xlT_check` over `keysU 3 4`. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem xlT_check1 : keyChk (comp (XlL 4 quarticIns Yt) 2) (comp xlYT 2)
    [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem xlT_check2 : keyChk (comp (XlL 4 quarticIns Yt) 2) (comp xlYT 2) [(1, 3), (2, 2)] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem xlT_check3 : keyChk (comp (XlL 4 quarticIns Yt) 2) (comp xlYT 2) [(3, 1)] = true := by
  decide +kernel

theorem xlT_check : keyChk (comp (XlL 4 quarticIns Yt) 2) (comp xlYT 2) (keysU 3 4) = true :=
  keyChk_of_subset (K' := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)] ++
    ([(1, 3), (2, 2)] ++ [(3, 1)])) (by decide) (by
      rw [keyChk_append, keyChk_append, xlT_check1, xlT_check2, xlT_check3]; rfl)

end

end QS.PressureQuartic
