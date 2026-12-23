module

public import QS.Proofs.PlaceZeroSignedFaces
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both sign choices are checked before the limits. The lower sign uses the cut
only after the first two boundary equations are imposed. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

theorem ok_plus_q : subOk (move 1) (signPoly rowQ) = true := by decide +kernel
theorem ok_plus_c : subOk (move 1) (signPoly rowC32) = true := by decide +kernel
theorem ok_minus_q : subOk (move (-1)) (signPoly rowQ) = true := by decide +kernel
theorem ok_minus_c : subOk (move (-1)) (signPoly rowC32) = true := by decide +kernel

theorem first_q : checkTwo rowQ 2 twoQ = true := by decide +kernel
theorem first_c : checkTwo rowC32 4 twoC = true := by decide +kernel

theorem open_plus_q : checkOpen rowQ 1 0 (insideQ 1) = true := by decide +kernel
theorem open_plus_c : checkOpen rowC32 1 2 (insideC 1) = true := by decide +kernel
theorem open_minus_q : checkOpen rowQ (-1) 0 (insideQ (-1)) = true := by decide +kernel
theorem open_minus_c : checkOpen rowC32 (-1) 2 (insideC (-1)) = true := by decide +kernel

theorem plus_q : checkFour rowQ 1 0 plusQ = true := by decide +kernel
theorem plus_c : checkFour rowC32 1 2 plusC = true := by decide +kernel
theorem minus_q : checkFour rowQ (-1) 0 minusQ = true := by decide +kernel
theorem minus_c : checkFour rowC32 (-1) 2 minusC = true := by decide +kernel

end QS.PressurePlace.SignedZero
