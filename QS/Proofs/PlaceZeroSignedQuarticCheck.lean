module

public import QS.Proofs.PlaceZeroSignedQuarticFace
public import QS.Data.ClockDiskInputRow42

/-! Signed leading term of the unrestricted integer polynomial for 120 C₄₂.
The polynomial and its derivation are shared with the disk argument
(gen/clock_disk_input.py and QS.Proofs.ClockDiskInput). -/

public section

namespace QS.PressurePlace.SignedZero.Quartic

set_option maxRecDepth 1000000 in
-- The substitution uses all 7811 terms of the unrestricted row.
set_option maxHeartbeats 8000000 in
theorem exceptional_check : checkE QS.PressurePlace.Quartic.row42 = true := by decide +kernel

end QS.PressurePlace.SignedZero.Quartic
