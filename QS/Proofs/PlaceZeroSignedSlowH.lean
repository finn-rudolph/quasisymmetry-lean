module

public import QS.Proofs.PlaceZeroSignedSlowForms
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The final face of Q₃ after imposing the two zero profile conditions. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

set_option maxRecDepth 1000000
-- The expanded signed Q₃ substitution traverses thousands of terms.
-- Allow the kernel to normalize it and the complete sparse products.
set_option maxHeartbeats 4000000

theorem check_raw_h : subOk changeVar (signPoly rowQ3) = true := by decide +kernel
theorem carry_h : elimOk (fun j => cut (piv j)) (cut (raw rowQ3)) qSteps = true := by decide +kernel
theorem h_small : edgeCheck (-1) 2 3 H Hsmall = true := by decide +kernel

end QS.PressurePlace.SignedZero.Slow
