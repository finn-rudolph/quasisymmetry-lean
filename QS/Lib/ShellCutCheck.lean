module

public import QS.Lib.ShellCutMatrix

/-! One finite calculation for the eight-point section. The inputs are
computed from the original formulas by `sectionJet`. See `ShellCutMatrix`
for the row list and its implication for rational spanning. -/

namespace QS.IndependentClock.Shell.CutTest

-- Ten integer jets, followed by 2160 exact elimination steps on 2579 rows.
set_option maxHeartbeats 32000000 in
public theorem verified : check = true := by decide +kernel

end QS.IndependentClock.Shell.CutTest
