module

public import QS.Proofs.PlaceSpinLiftSpinCoeff

/-! Order-one combinations at a spin pole. All terms have the common
factor n²t after normalization. A multiple of M at order zero
eliminates the cubic shift. N here includes the whole remainder of `PlaceProjection`. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows

noncomputable section

def exactN := rowN ++ negP Lift.remainder

theorem n_bound : Spec.goodRow (weight 1 0 1) 4 exactN = true := by decide +kernel
theorem m_zero_bound : Spec.goodRow (weight 1 0 1) 3 cleanM = true := by decide +kernel

def scale (A : Formula) := mul (mul (x 18) (x 3)) A

def full := side Proj.first Case.full.r (scale (c 2)) (scale (x 10)) (scale (x 10))
  (params Case.full.r)

def slow := side Proj.first Case.slow.r (scale (sc 72 (x 17))) (scale (x 10)) (scale (x 11))
  (params Case.slow.r)

def Q₁ (B : Model) := mul (x 2) (B.row 2 rowQ)
def C₁ (B : Model) := mul (mul (x 2) (x 18)) (B.row 3 rowC)
def M₁ (B : Model) := mul (x 2) (B.row 2 cleanM)
def N₁ (B : Model) := sc (-1) (mul (x 19) (B.row 4 exactN))
def M₀ (B : Model) := mul (x 18) (B.row 3 cleanM)
def H := mul (mul (x 18) (x 2)) (x 32)
def W := mul (x 35) (x 2)
def JB := mul (x 19) (x 26)
def G := sqF (x 18)

def d (r : Formula) :=
  subF (add (subF (c 2) (sc 2 (x 25))) (sc 2 (gap r))) (x 37)

def target :=
  add (mul (add (subF (d Case.full.r) (sc 3 JB)) (sc 9 G)) (subF (sc 2 G) (c 1))) G

def fullQ := add (add (sc 36 JB) (sc (-16) W)) (add (sc (-788) G) (c 20))
def slowQ := add (add (sc (-132) JB) (sc 272 W)) (add (sc (-36) (d Case.slow.r)) (c (-2912)))

/-- The order-one Q and C equations give the cleared speed condition
once H vanishes. No division by 2g+1 or 2g−1. -/
theorem full_d : check 0
    (subF (subF (subF (sc 4 (C₁ full)) (mul (sc 96 G) (Q₁ full))) (M₀ full))
      (subF (sc 24 (mul (mul (sqF (x 2)) (x 18)) target)) (sc 48 H))) = true := by
  decide +kernel

theorem full_h : check 0
    (add (add (add (N₁ full) (sc 8 (M₁ full))) (add (sc (-36) (C₁ full)) (mul fullQ (Q₁ full))))
      (add (sc 21 (M₀ full)) (sc 144 H))) = true := by
  decide +kernel

theorem slow_h : check 1
    (add (add (add (mul slowQ (Q₁ slow)) (sc 32 (C₁ slow)))
      (add (sc (-28) (M₁ slow)) (sc (-3) (N₁ slow))))
      (add (sc (-42) (M₀ slow)) (sc (-576) H))) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.Spin
