module

public import QS.Proofs.PlaceMixtureLineFit

/-! Second-order M and N at either linear pole. Clear denominators in both rows. The multipliers
use Riccati, the tilt from Q, and the spin from C. Adding 12 A M to N removes I₄. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Mix

open Formula Cert Face Rows Bounded

noncomputable section

def W := mul (x 2) (x 35)
def Z := mul (x 2) (x 12)
def N := power (x 2) 4
def C := add (sc 3 (x 25)) (sc 4 (x 30))
def H := mul (x 32) (x 3)
def F₄ := mul (x 2) (x 36)

def ric := subF (mul (sqF (x 2)) (mul alpha (subF (x 11) (sc 3 (x 10))))) N

def tiltEq :=
  let y := sqF alpha
  let h := mul (sqF (x 2)) (mul alpha (x 10))
  let p := mul (subF (subF (c 1) (sc 40 y)) (sc 6 I.gap)) N
  subF (mul (sc 16 (add (sc 24 y) (c 1))) h)
    (add p (sc 8 (mul y (subF (sqF W) (sqF Z)))))

def lin (a b d : ℤ) := add (add (sc a I.gap) (sc b W)) (c d)
def pair (a b : ℤ) := add (sc a W) (sc b Z)

def cEq (a b d i j m : ℤ) :=
  add (add (sc a C) (tri b (-d) m I.gap)) (add (sc d H) (pair i j))

def cL := cEq 81 648 243 585 504 (-689)
def cR := cEq 339889 2719112 1019667 (-2752343) 10088232 (-4188401)

def nEq (a b d i j : ℤ) := add (mul (add (sc a I.gap) (c b)) N)
  (add (mul (pair d i) W) (sc j (sqF Z)))

def nL := nEq 5346 3069 (-758) (-1020) (-262)
def nR := nEq 119200180 (-168973014) (-4869865) (-54587950) (-49718085)

def mL :=
  let k := add (tri (-12636) (-67068) (-52683) I.gap) (add (sc 3888 C) (pair 28080 24192))
  let b := add (lin 3888 (-1296) 1800) (sc 2592 Z)
  let p := add (tri (-3888) (-7416) (-2600) I.gap) (mul I.gap (pair 1296 (-2592)))
  let q := add (mul (pair (-468) (-3240)) W) (add (sc (-4500) (sqF Z)) (pair 1872 (-3744)))
  add (add (mul k N) (mul b (x 25))) (add (add p q) (sc 2592 F₄))

def mR :=
  let k := add (tri 7243764671572 (-85968018724632) 111860437774019 I.gap)
    (add (sc (-2228850668176) C) (pair 18048720419312 (-66154428751488)))
  let b := add (lin 172038216240 (-57346072080) (-469441044600)) (sc 114692144160 Z)
  let p := add (tri (-172038216240) 1044573949320 (-1569366373800) I.gap)
    (mul I.gap (pair 57346072080 (-114692144160)))
  let q := add (mul (pair (-279584820900) 412586791320) W)
    (add (sc (-537375387780) (sqF Z)) (pair (-191710968240) 383421936480))
  add (add (mul k N) (mul b (x 25))) (add (add p q) (sc 114692144160 F₄))

def correct (u v w h : Formula) :=
  add (mul u ric) (add (mul v tiltEq) (mul w h))

def mCheck (d : ℤ) (u v w h B : Formula) (b : ℤ) :=
  subF (sc d (mul (sqF (x 2)) (atTwo.row 4 leanM)))
    (add (correct u v w h) (sc b B))

def nCheck (d : ℤ) (u v w h B : Formula) (b : ℤ) :=
  let p := add (atTwo.row 7 fullN) (sc 12 (mul alpha (atTwo.row 4 leanM)))
  subF (sc d (mul (sqF (x 2)) p))
    (mul alpha (add (correct u v w h) (sc b B)))

theorem mL_ok : Rule.check (spinChecks (-1) 9)
    (mCheck 243 (c (-18780)) (c 2538) (sc 4 (subF (sc 12 N) (pair 1 6))) cL mL (-1))
    = true := by decide +kernel

theorem mR_ok : Rule.check (spinChecks 5 583)
    (mCheck 139303166761 (c (409849*9725708)) (c (339889*1518736))
      (sc (4*703) (add (sc 2332 N) (pair 15 90))) cR mR 1)
    = true := by decide +kernel

theorem nL_ok : Rule.check (spinChecks (-1) 9)
    (nCheck 1215 (sc (-540) (lin 4488 (-10000) (-15171)))
      (sc 54 (lin 2160 (-10080) (-4103))) (sc 80 (pair 9 4)) cL nL (-288))
    = true := by decide +kernel

theorem nR_ok : Rule.check (spinChecks 5 583)
    (nCheck 139303166761 (sc (409849*4) (lin 92165304 (-187315568) 349115543))
      (sc (339889*2) (lin 19672752 (-91806176) 118260569))
      (sc (-240*703) (pair 9 4)) cR nR (72*583*8))
    = true := by decide +kernel

end
end QS.PressurePlace.LiftJet.Line.Mix
