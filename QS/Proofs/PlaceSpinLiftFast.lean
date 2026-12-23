module

public import QS.Proofs.PlaceSpinLiftCheck
public import QS.Proofs.PlaceSpinLiftStep
import Mathlib.Tactic.Ring

/-! The three steps at a fast pole in z = 1/k. The leading speed in this coordinate is y, with 4y²
= −1. Slots 4,5,12 hold A, V₂, t. Slots 10,11,13 hold the new tilt, speed and spin amplitudes.
At order two Riccati already gives X₂ = 4y(A²+n²). At order three we use A = n·α and 2α² = −1. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.I

open Formula Cert Face Rows

noncomputable section

def param (i : ℕ) := if i = 34 then mul (x 32) (sqF (x 3)) else x i

def gap := subF (x 27) (x 25)
def D := subF (add (subF (c 2) (sc 4 (x 25))) (sc 2 (x 27))) (x 37)

def thirdParam (i : ℕ) :=
  if i = 26 then c 0 else
  if i = 37 then subF (add (subF (c 2) (sc 4 (x 25))) (sc 2 (x 27))) (add (sc 12 gap) (c 7))
  else param i

def shape (R d₁ d₂ d₃ A X : Formula) (q : ℕ → Formula) : Model :=
  let Z : J := ⟨c 0,c 1,c 0,d₁⟩
  let S : Spec := ⟨d₂,d₃,R,Z⟩
  let tilt : J := ⟨c 0,A,sc 2 (mul (x 19) (sqF (x 2))),X⟩
  let speed : J := ⟨x 19,c 0,x 5,x 11⟩
  let spin : J := ⟨c 0,x 12,c 0,x 13⟩
  ⟨S,tilt,speed,spin,1,q⟩

def hom := shape (x 8) (c 0) (c 0) (c 0) (x 4) (x 10) param
def first := shape (c 1) (c 1) (c 0) (c 0) (x 4) (x 10) param
def second := shape (c 2) (c 0) (c 1) (c 0) (x 4)
  (sc 4 (mul (x 19) (add (sqF (x 4)) (sqF (x 2))))) param
def third := shape (c 3) (c 0) (c 0) (c 1) (mul (x 18) (x 2)) (x 10) thirdParam

theorem q_bound : Spec.goodRow (weight 1 1 1) 4 rowQ = true := by decide +kernel
theorem c_bound : Spec.goodRow (weight 1 1 1) 5 rowC = true := by decide +kernel
theorem m_bound : Spec.goodRow (weight 1 1 1) 5 cleanM = true := by decide +kernel
theorem n_bound : Spec.goodRow (weight 1 1 1) 7 rowN = true := by decide +kernel

/-- Linear coefficients at a first noninteger order R. -/
def qLin :=
  let R := x 8
  sc (-2) (mul (x 19) (mul (subF R (c 1))
    (add (mul (subF R (c 2)) (x 11)) (mul (subF R (c 1)) (x 10)))))

def cLin :=
  let R := x 8
  sc 3 (mul (x 13) (mul (subF R (c 4)) (mul (subF R (c 3)) (subF R (c 1)))))

theorem q_lin : test 4 false (subF (hom.row 4 rowQ) qLin) = true := by decide +kernel
theorem c_lin : test 4 false (subF (sc 2 (hom.row 5 rowC)) cLin) = true := by decide +kernel

/-- Q at order two, doubled. -/
def q₂ :=
  let n := x 2
  let A := x 4
  add (add (sc 2 (mul (sqF A) (add D (c 4)))) (sc 12 (mul A (mul (x 26) n))))
    (mul (sqF n) (subF (subF (sc 2 D) (sc 12 gap)) (c 3)))

theorem q_two : test 4 false (subF (sc 2 (second.row 4 rowQ)) q₂) = true := by decide +kernel
theorem c_two : test 4 false (subF (second.row 5 rowC) (sc 3 (x 13))) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.I
