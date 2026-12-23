module

public import QS.Lib.PressureQuarticKeyDefs

/-! Check the three minors of `(∂u Z, ∂v Z)` modulo `u³` through degree three (`minorK c`,
`Z = Zt a4L`) against `mnL c` at every key of `keysU 2 3`. The minors `N L - L N` (`c = 2`) are
split into three declarations because the key `(2, 1)` alone has about 38,000 monomial products. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluations recurse deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
theorem mn0_check : keyChk (minorK 0) (mnL 0) (keysU 2 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem mn1_check : keyChk (minorK 1) (mnL 1) (keysU 2 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem mn2_check1 : keyChk (minorK 2) (mnL 2) [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem mn2_check2 : keyChk (minorK 2) (mnL 2) [(1, 2)] = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem mn2_check3 : keyChk (minorK 2) (mnL 2) [(2, 1)] = true := by decide +kernel

theorem mn2_check : keyChk (minorK 2) (mnL 2) (keysU 2 3) = true :=
  keyChk_of_subset (K' := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] ++ ([(1, 2)] ++ [(2, 1)]))
    (by decide) (by rw [keyChk_append, keyChk_append, mn2_check1, mn2_check2, mn2_check3]; rfl)

end

end QS.PressureQuartic
