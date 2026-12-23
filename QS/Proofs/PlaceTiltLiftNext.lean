module

public import QS.Proofs.PlaceTiltLiftPencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Common coefficients at fixed y = A². The first C coefficient fixes
the spin limit, and at order two Q fixes A X₂, where X₂ refers to
the normalization z = 1/k. Neither formula chooses a sign of A. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def c30Zero :=
  let y := sqF alpha
  let s := add (tri 3144 476 17 y) (mul (subF (sc 12 I.gap)
    (add (c 18) (sc 240 y))) I.gap)
  add (x 30) (mul (x 1) (add (mul (x 32) (x 3)) (mul (x 0) s)))

def parZero (i : ℕ) :=
  if i = 26 then c 0 else if i = 31 then x 29 else if i = 28 then c30Zero else par i

def spinCol (T : Formula) : Triple Formula := ⟨c 0,c 0,T⟩
def atOne := shape first alpha (c 0) prev₁ prev₂ (spinCol (x 13)) parZero
def atTwo := shape second alpha (c 0) (spinCol (x 12)) prev₂ last parZero

def spinExpr (a b d l j m : ℤ) :=
  let p := mul (sqF (x 2)) (add (sc a (x 35)) (sc b (x 13)))
  let q := add (tri d (-l) m I.gap) (add (sc l (x 25)) (sc j (x 30)))
  add p (add (mul (x 2) q) (sc l (x 32)))

def spinLeft := spinExpr 585 504 648 243 324 (-689)
def spinRight := spinExpr (-2752343) 10088232 2719112 1019667 1359556 (-4188401)

def spinChecks (a b : ℤ) := [Rule.mk 0 1 1 2 3,Rule.mk 1 1 1 3 2,Rule.mk 19 2 a b 6]

theorem spin_left : Rule.check (spinChecks (-1) 9)
    (add (sc 3 (mul (sqF (x 2)) (atOne.row 5 rowC)))
      (sc 2 (mul (power alpha 4) spinLeft))) = true := by decide +kernel
theorem spin_right : Rule.check (spinChecks 5 583)
    (subF (sc 2915 (mul (sqF (x 2)) (atOne.row 5 rowC)))
      (sc 6 (mul (power alpha 4) spinRight))) = true := by decide +kernel

def q₂ :=
  let y := sqF alpha
  let s := add (sc 4 (x 10)) (mul (add (sc 128 y) (c 4)) (x 11))
  let p := mul (sqF (x 2)) (subF (add (c 5) (sc 88 y)) (sc 6 I.gap))
  subF (add p (sc 8 (mul y (subF (sqF (x 35)) (sqF (x 12)))))) (mul alpha s)

def c₂ :=
  let y := sqF alpha
  sc 6 (mul y (mul (add (sc 288 y) (c 25)) (x 13)))

theorem q_two : Rule.check [] (subF (atTwo.row 4 rowQ) q₂) = true := by decide +kernel
theorem c_two : Rule.check [] (subF (atTwo.row 5 rowC) c₂) = true := by decide +kernel

def spinValue (e : ℕ → ℂ) (a b d l j m : ℂ) :=
  let E := e 27 - e 25
  (-(a*e 35*e 2^2 + e 2*(d*E^2 - l*E + m + l*e 25 + j*e 30) + l*e 32)) / (b*e 2^2)

def spin (e : ℕ → ℂ) (y : ℂ) :=
  if y = -1/9 then spinValue e 585 504 648 243 324 (-689)
  else spinValue e (-2752343) 10088232 2719112 1019667 1359556 (-4188401)

def tilt (e : ℕ → ℂ) (y t : ℂ) :=
  ((1 - 40*y - 6*(e 27-e 25))*e 2^2 + 8*y*(e 35^2 - t^2)) / (16*(24*y+1))

def diff (e : ℕ → ℂ) (y t : ℂ) := (-2*tilt e y t - e 2^2)/y

end
end QS.PressurePlace.LiftJet.Line.Bounded
