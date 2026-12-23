module

public import QS.Proofs.PlaceZeroSignedTriangular
public import QS.Proofs.PlaceZeroSignedJets
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three weights measure the pole in k, the common scale of s, L, D,
and an independent scale for W. The term V₁ = 2Jn W₁ uses the same
normalization as V. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

open Formula

noncomputable section

def invK := power (x 1) 2
def V₁ := mul (c 2) (mul jn (x 13))
def Qpart (u : Formula) :=
  mul (mul (c 4) (mul jn invK)) (add (mul (x 4) u) (mul (c (-3)) V₁))

def Qpos := Qpart V
def Qreg := Qpart (add V stepK)
def Qsmall := add Qpos (mul (mul (power (x 2) 2) invK)
  (add (mul (c (-4)) stepA) (c (-6))))

def Cpart (u : Formula) :=
  mul (mul (c (24^6 / 3)) (mul (x 19) (power (x 4) 3))) u

def Cpos := Cpart (mul (c 46) V)
def Cbig := add Cpos (mul (mul (c (31*24^6 / 2)) (mul (x 19) (x 4))) (power V 2))
def Creg := Cpart (add (mul (c 46) V) (mul (c 4) stepK))
def Csmall := mul (mul (c (24^6 / 12)) (power (x 4) 2))
  (add (mul (c 184) (mul (mul (x 19) (x 4)) V))
    (mul (x 2) (add (mul (c (-16)) stepA) (c (-45)))))

def Hsmall := mul (mul (c (12*24^8 / 9)) (mul invK (power (x 4) 3)))
  (add (mul jn (add (mul (c (-62)) stepA) (c (-129)))) (mul (c (-572)) (mul (x 4) V)))

def wK := wt (-1) 0 0 0 0
def wS (b : ℤ) := wt 0 1 1 1 b
def wW := wt 0 0 0 0 1

def edgeCheck (b A B : ℤ) (P : CPoly) (f : Formula) :=
  ends wK (wS b) A B 2 P && checked Formula.x (top wK (wS b) A B P) f

def wedgeCheck (l b A B : ℤ) (P : CPoly) (f : Formula) :=
  region 0 l wK (wS b) wW A B 1 P && checked Formula.x (top3 wK (wS b) wW A B 1 P) f

theorem check_raw_q : subOk changeVar (signPoly rowQ) = true := by decide +kernel
theorem carry_pivot : noCarry (orAll multiplier.poly) (orAll (raw rowQ)) = true := by decide +kernel
theorem derivatives_pivot : jetsOk pivot 3 = true := by decide +kernel
theorem q_pos : wedgeCheck 2 0 2 1 (raw rowQ) Qpos = true := by decide +kernel
theorem q_big : edgeCheck 2 2 3 (raw rowQ) Qpos = true := by decide +kernel
theorem q_reg : edgeCheck 0 2 1 (raw rowQ) Qreg = true := by decide +kernel
theorem q_below : wedgeCheck 1 (-1) 2 0 (cut (raw rowQ)) Qpos = true := by decide +kernel
theorem q_small : edgeCheck (-1) 2 0 (cut (raw rowQ)) Qsmall = true := by decide +kernel

end
end QS.PressurePlace.SignedZero.Slow
