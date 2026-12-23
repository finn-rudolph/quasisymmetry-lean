module

public import QS.Lib.PressureQuarticKeyDefs

/-! At degree four check the component `N` of `W d F` modulo `u²` (`wFK 0`, `F` from the literals
`a4L`, `b4L`) against the literal `wvNL`, every key of `keysU 1 4`, in three declarations (the
keys `(0, 4)` and `(1, 3)` alone, then the rest). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem wN_check1 : keyChk (wFK 0) wvNL [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem wN_check2 : keyChk (wFK 0) wvNL [(0, 4)] = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem wN_check3 : keyChk (wFK 0) wvNL [(1, 3)] = true := by decide +kernel

theorem wN_check : keyChk (wFK 0) wvNL (keysU 1 4) = true :=
  keyChk_of_subset (K' := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] ++ ([(0, 4)] ++ [(1, 3)]))
    (by decide) (by rw [keyChk_append, keyChk_append, wN_check1, wN_check2, wN_check3]; rfl)

end

end QS.PressureQuartic
