module

public import QS.Proofs.PlaceZeroSignedSlowForms
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All faces of the reduced C₃₂ polynomial. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

theorem check_raw_c : subOk changeVar (signPoly rowC32) = true := by decide +kernel
theorem carry_c : elimOk piv (raw rowC32) cSteps = true := by decide +kernel
theorem c_pos : wedgeCheck 2 0 0 3 C Cpos = true := by decide +kernel
theorem c_big : edgeCheck 2 0 5 C Cbig = true := by decide +kernel
theorem c_reg : edgeCheck 0 0 3 C Creg = true := by decide +kernel
theorem c_small : edgeCheck (-1) 0 2 (cut C) Csmall = true := by decide +kernel

end QS.PressurePlace.SignedZero.Slow
